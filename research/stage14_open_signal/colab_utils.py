"""Shared Resilient Colab Pro+ BF16 Launcher & Hygiene Utilities for EM-FloatFormer Stages 14-16.

Design & Guarantees:
  - Zero Windows drive-path literals and zero user identifiers (HYGIENE_HITS == 0).
  - Sets ``COLAB_CLI_ASSIGN_RETRIES="0"``, ``COLAB_CLI_RETRIES="0"``,
    ``COLAB_CLI_RETRY_BACKOFF="0"``, and ``PYTHONUNBUFFERED="1"`` so ``colab_cli``
    does not collide with per-pool subprocess timeouts.
  - Strictly probes qualifying BF16 pools (A100, L4, A100-HM, H100, G4) and NEVER
    downgrades to T4 FP16 (returns ``EXIT_BF16_UNAVAILABLE = 75`` when unavailable).
  - Enforces pre-start and post-stop ``Active assignments: 0`` + ``0.00/hr`` billing guards.
  - Retries transient 503 provisioning waves, remote prep, file/tar uploads, and result downloads,
    and inspects ``remote_exit_code.txt`` so ``colab exec`` exit code 0 never masks a crash.
  - Supports optional ``colab drivemount`` persistence with graceful ``/content`` fallback.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Mapping, Sequence

EXIT_BF16_UNAVAILABLE = 75

DEFAULT_BF16_POOLS: tuple[tuple[str, tuple[str, ...], int], ...] = (
    ("A100", ("--gpu", "A100"), 75),
    ("L4", ("--gpu", "L4"), 75),
    ("A100-HM", ("--gpu", "A100", "--high-mem"), 75),
    ("H100", ("--gpu", "H100"), 75),
    ("G4", ("--gpu", "G4"), 75),
)

ALLOWED_BF16_ACCELERATORS: frozenset[str] = frozenset({"A100", "L4", "H100", "G4"})

DEFAULT_DRIVE_MOUNT_PATH = "/content/drive"
DEFAULT_DRIVE_CACHE_SUBDIR = "em_floatformer_stage14_cache"

_GENERIC_SYSTEM_USERS: frozenset[str] = frozenset(
    {
        "runner",
        "root",
        "ubuntu",
        "github",
        "actions",
        "vscode",
        "codespace",
        "admin",
        "administrator",
        "user",
        "docker",
        "circleci",
        "jenkins",
        "build",
        "ci",
    }
)

# Plain / decoded text patterns: match a trailing backslash immediately before a closing quote as well.
# Anchored with (?<![/\\]) and (?:^|(?<=[\s'"])) + disjoint classes for strict O(N) non-backtracking matching.
_PLAIN_DRIVE_OR_PRIV_RE = re.compile(
    r"(?i)(?:(?<![A-Za-z0-9])[A-Z]:[/\\]|(?<![/\\])[/\\]+(?:users|home|private[/\\]+var|mnt[/\\]+data|windows[/\\]+temp)[/\\])[^\s\"']*"
)
_PLAIN_NET_SHARE_RE = re.compile(
    r"(?m)(?:^|(?<=[\s'\"]))(?:[/\\]{2,})[a-zA-Z0-9._-]+[/\\]+[^\s\"']*"
)

# JSON-escape-safe patterns: preserve '\"' escapes when explicitly requested on unparsed raw JSON text.
_SEP_UNIT = r"(?:[/]|\\\\|\\(?![\"\\]))"
_PATH_TAIL = r"(?:[^\s\"'\\]|\\\\|\\(?![\"\\]))*"
_DRIVE_OR_PRIV_RE = re.compile(
    rf"(?i)(?:(?<![A-Za-z0-9])[A-Z]:{_SEP_UNIT}|(?<![/\\]){_SEP_UNIT}+(?:users|home|private{_SEP_UNIT}+var|mnt{_SEP_UNIT}+data|windows{_SEP_UNIT}+temp){_SEP_UNIT}){_PATH_TAIL}"
)
_NET_SHARE_RE = re.compile(
    rf"(?m)(?:^|(?<=[\s'\"]))(?:[/\\]{{2,}})[a-zA-Z0-9._-]+{_SEP_UNIT}+{_PATH_TAIL}"
)


@dataclass(frozen=True)
class RemoteCacheConfig:
    """Resolved remote cache directory layout (Drive or local /content fallback)."""

    cache_root: str
    hf_home: str
    public_cache_dir: str
    checkpoints_dir: str
    drive_mounted: bool


def resolve_colab_exe() -> str:
    """Dynamically locate the ``colab`` CLI executable without hardcoded drive paths."""
    found = shutil.which("colab")
    if found:
        return found
    env_bin = os.environ.get("COLAB_CLI_BIN", "").strip()
    if env_bin:
        return env_bin
    exe_dir = Path(sys.executable).resolve().parent
    cand = exe_dir / ("colab.exe" if os.name == "nt" else "colab")
    if cand.is_file():
        return str(cand)
    cand_scripts = exe_dir / "Scripts" / "colab.exe"
    if cand_scripts.is_file():
        return str(cand_scripts)
    return "colab"


def colab_subprocess_env() -> dict[str, str]:
    """Return environment disabling colab_cli internal retry sleep loops."""
    env = dict(os.environ)
    env["COLAB_CLI_ASSIGN_RETRIES"] = "0"
    env["COLAB_CLI_RETRIES"] = "0"
    env["COLAB_CLI_RETRY_BACKOFF"] = "0"
    env["PYTHONUNBUFFERED"] = "1"
    return env


def _strip_local_users(text: str) -> str:
    cleaned = text
    for env_key in ("USERNAME", "USER"):
        u = os.environ.get(env_key, "").strip()
        if not u or u.lower() in _GENERIC_SYSTEM_USERS:
            continue
        if not u.isascii():
            cleaned = cleaned.replace(u, "<LOCAL_USER>")
        elif len(u) >= 4:
            cleaned = re.sub(
                rf"(?i)(?<!\w){re.escape(u)}(?!\w)",
                "<LOCAL_USER>",
                cleaned,
            )
    return cleaned


def sanitize_for_hygiene(
    text: str,
    *,
    preserve_json_escapes: bool | None = None,
) -> str:
    """Strip Windows drive paths, private directories, network shares, and local usernames.

    When ``preserve_json_escapes`` is ``None`` (default), serialized JSON objects/arrays
    (leading ``{`` or ``[``) are parsed structurally and re-serialized only if modified,
    while plain strings and parse fallbacks use plain-text patterns. Pass
    ``preserve_json_escapes=False`` for already-decoded strings / plain logs, or ``True``
    to force JSON-escape-preserving regexes on unparsed JSON text.
    """
    s = str(text)
    if preserve_json_escapes is None:
        if s.lstrip().startswith(("{", "[")):
            try:
                parsed = json.loads(
                    s,
                    object_pairs_hook=_unique_json_object_hook,
                    parse_constant=_reject_non_finite_json_constant,
                )
            except (json.JSONDecodeError, ValueError, TypeError):
                pass
            else:
                cleaned_obj, changed = _sanitize_json_tree(parsed)
                if not changed:
                    return s
                return json.dumps(cleaned_obj, allow_nan=False)
        use_json_safe = False
    else:
        use_json_safe = bool(preserve_json_escapes)

    net_re = _NET_SHARE_RE if use_json_safe else _PLAIN_NET_SHARE_RE
    drv_re = _DRIVE_OR_PRIV_RE if use_json_safe else _PLAIN_DRIVE_OR_PRIV_RE
    cleaned = net_re.sub("<NET_SHARE>", s)
    cleaned = drv_re.sub("<LOCAL_PATH>", cleaned)
    return _strip_local_users(cleaned)


def _unique_json_object_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Duplicate JSON key detected")
    return obj


def _reject_non_finite_json_constant(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def _sanitize_json_tree(obj: Any) -> tuple[Any, bool]:
    if isinstance(obj, str):
        cleaned = sanitize_for_hygiene(obj, preserve_json_escapes=False)
        return cleaned, cleaned != obj
    if isinstance(obj, list):
        changed = False
        out_list: list[Any] = []
        for item in obj:
            c_item, item_changed = _sanitize_json_tree(item)
            changed = changed or item_changed
            out_list.append(c_item)
        return out_list, changed
    if isinstance(obj, tuple):
        changed = False
        out_items: list[Any] = []
        for item in obj:
            c_item, item_changed = _sanitize_json_tree(item)
            changed = changed or item_changed
            out_items.append(c_item)
        return tuple(out_items), changed
    if isinstance(obj, Mapping):
        changed = False
        out_dict: dict[str, Any] = {}
        for k, v in obj.items():
            k_str = k if isinstance(k, str) else str(k)
            c_k = sanitize_for_hygiene(k_str, preserve_json_escapes=False)
            if c_k != k_str:
                changed = True
            if c_k in out_dict:
                idx = 2
                while f"{c_k}#{idx}" in out_dict:
                    idx += 1
                c_k = f"{c_k}#{idx}"
                changed = True
            c_v, v_changed = _sanitize_json_tree(v)
            if v_changed:
                changed = True
            out_dict[c_k] = c_v
        return out_dict, changed
    return obj, False


def sanitize_probe_log(probe_log: Sequence[Mapping[str, Any]]) -> list[dict[str, Any]]:
    """Sanitize all keys and string fields recursively inside a probe_log list."""
    out: list[dict[str, Any]] = []
    for entry in probe_log:
        cleaned, _ = _sanitize_json_tree(dict(entry))
        out.append(cleaned)
    return out


def sanitize_log_file(path: Path) -> None:
    """Sanitize a downloaded log file in-place for repository hygiene compliance."""
    p = Path(path)
    if not p.is_file():
        return
    raw = p.read_text(encoding="utf-8", errors="replace")
    sfx = p.suffix.lower()

    if sfx == ".json":
        try:
            parsed = json.loads(
                raw,
                object_pairs_hook=_unique_json_object_hook,
                parse_constant=_reject_non_finite_json_constant,
            )
            cleaned_obj, changed = _sanitize_json_tree(parsed)
            if not changed:
                return
            cleaned = json.dumps(cleaned_obj, indent=2, allow_nan=False)
            if raw.endswith("\n") and not cleaned.endswith("\n"):
                cleaned += "\n"
        except (json.JSONDecodeError, ValueError, TypeError):
            cleaned = sanitize_for_hygiene(raw, preserve_json_escapes=False)
    elif sfx == ".jsonl":
        out_parts: list[str] = []
        for seg in raw.splitlines(keepends=True):
            parts = seg.splitlines()
            line = parts[0] if parts else ""
            eol = seg[len(line):]
            if not line.strip():
                out_parts.append(seg)
                continue
            try:
                parsed = json.loads(
                    line,
                    object_pairs_hook=_unique_json_object_hook,
                    parse_constant=_reject_non_finite_json_constant,
                )
                cleaned_obj, changed = _sanitize_json_tree(parsed)
                if not changed:
                    out_parts.append(seg)
                else:
                    out_parts.append(json.dumps(cleaned_obj, allow_nan=False) + eol)
            except (json.JSONDecodeError, ValueError, TypeError):
                out_parts.append(sanitize_for_hygiene(line, preserve_json_escapes=False) + eol)
        cleaned = "".join(out_parts)
    else:
        out_parts = []
        for seg in raw.splitlines(keepends=True):
            parts = seg.splitlines()
            line = parts[0] if parts else ""
            eol = seg[len(line):]
            if not line.strip():
                out_parts.append(seg)
                continue
            if line.lstrip().startswith(("{", "[")):
                try:
                    parsed = json.loads(
                        line,
                        object_pairs_hook=_unique_json_object_hook,
                        parse_constant=_reject_non_finite_json_constant,
                    )
                    cleaned_obj, changed = _sanitize_json_tree(parsed)
                    if not changed:
                        out_parts.append(seg)
                    else:
                        out_parts.append(json.dumps(cleaned_obj, allow_nan=False) + eol)
                    continue
                except (json.JSONDecodeError, ValueError, TypeError):
                    pass
            out_parts.append(sanitize_for_hygiene(line, preserve_json_escapes=False) + eol)
        cleaned = "".join(out_parts)

    if cleaned != raw:
        p.write_text(cleaned, encoding="utf-8")


def repo_rel_posix(path: Path, repo_root: Path) -> str:
    """Return repo-relative POSIX path, or sanitized external marker if outside repo."""
    try:
        return Path(path).resolve().relative_to(Path(repo_root).resolve()).as_posix()
    except ValueError:
        return sanitize_for_hygiene(f"<EXTERNAL>/{Path(path).name}")


def run_cmd(
    cmd: Sequence[str],
    *,
    check: bool = True,
    stream: bool = False,
    timeout: int | None = None,
    allow_stdin: bool = False,
) -> subprocess.CompletedProcess[str]:
    """Run a subprocess with colab_subprocess_env() and TTY-aware stdin handling."""
    cmd_list = [str(c) for c in cmd]
    print(f"[CLI] $ {' '.join(cmd_list)}", flush=True)
    env = colab_subprocess_env()
    use_tty_stdin = bool(allow_stdin and sys.stdin is not None and sys.stdin.isatty())
    stdin_arg = None if use_tty_stdin else subprocess.DEVNULL

    if stream:
        proc = subprocess.Popen(
            cmd_list,
            stdin=stdin_arg,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=env,
        )
        timed_out = [False]
        timer = None
        if timeout is not None:
            def _kill() -> None:
                timed_out[0] = True
                try:
                    proc.kill()
                except Exception:
                    pass

            timer = threading.Timer(float(timeout), _kill)
            timer.daemon = True
            timer.start()
        out_lines: list[str] = []
        try:
            assert proc.stdout is not None
            for line in proc.stdout:
                sys.stdout.write(line)
                sys.stdout.flush()
                out_lines.append(line)
            rc = proc.wait()
        finally:
            if timer is not None:
                timer.cancel()
        if timed_out[0]:
            raise subprocess.TimeoutExpired(cmd_list, timeout or 0, output="".join(out_lines))
        cp = subprocess.CompletedProcess(cmd_list, rc, stdout="".join(out_lines), stderr="")
        if check and rc != 0:
            raise subprocess.CalledProcessError(rc, cmd_list, output=cp.stdout)
        return cp

    return subprocess.run(
        cmd_list,
        stdin=stdin_arg,
        check=check,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        env=env,
    )


def _usage_is_zero_billing(usage_stdout: str) -> bool:
    txt = usage_stdout or ""
    return ("Active assignments: 0" in txt) and ("0.00/hr" in txt)


def assert_zero_active_before_start(colab_exe: str, *, timeout: int = 45) -> str:
    """Verify zero active Colab assignments and 0.00/hr usage rate before launching."""
    u0 = run_cmd([colab_exe, "usage"], check=False, timeout=timeout)
    out_txt = (u0.stdout or "").strip()
    if out_txt:
        print(out_txt, flush=True)
    if not _usage_is_zero_billing(u0.stdout or ""):
        run_cmd([colab_exe, "sessions"], check=False, timeout=timeout)
        raise RuntimeError(
            f"Refusing to start: active Colab assignment or non-zero usage rate detected ({sanitize_for_hygiene(out_txt)})"
        )
    return u0.stdout or ""


def ensure_zero_active_after_stop(
    colab_exe: str,
    session: str,
    *,
    max_stop_retries: int = 2,
    timeout: int = 60,
) -> None:
    """Stop session if needed and strictly verify both Active assignments: 0 and 0.00/hr."""
    out_txt = ""
    try:
        run_cmd([colab_exe, "stop", "-s", session], check=False, timeout=timeout)
        run_cmd([colab_exe, "status"], check=False, timeout=timeout)
        u_fin = run_cmd([colab_exe, "usage"], check=False, timeout=timeout)
        out_txt = u_fin.stdout or ""
        if out_txt.strip():
            print(out_txt.strip(), flush=True)
        if _usage_is_zero_billing(out_txt):
            return
    except subprocess.TimeoutExpired as exc:
        out_txt = f"TimeoutExpired during initial stop/usage: {exc}"
        print(f"[CLI] WARNING: {sanitize_for_hygiene(out_txt)}", flush=True)

    for retry_i in range(1, max_stop_retries + 1):
        print(
            f"[CLI] WARNING: Colab usage did not report zero active billing; retry stop {retry_i}/{max_stop_retries}...",
            flush=True,
        )
        try:
            run_cmd([colab_exe, "stop", "-s", session], check=False, timeout=max(timeout, 120))
            u_re = run_cmd([colab_exe, "usage"], check=False, timeout=timeout)
        except subprocess.TimeoutExpired as exc:
            out_txt = f"TimeoutExpired during stop retry {retry_i}/{max_stop_retries}: {exc}"
            print(f"[CLI] WARNING: {sanitize_for_hygiene(out_txt)}", flush=True)
            continue
        re_txt = u_re.stdout or ""
        if re_txt.strip():
            print(re_txt.strip(), flush=True)
        if _usage_is_zero_billing(re_txt):
            return
        out_txt = re_txt

    raise RuntimeError(f"Colab cleanup failed: Active assignments != 0 or non-zero billing ({sanitize_for_hygiene(out_txt.strip())})")


def _validate_bf16_pools(pools: Sequence[tuple[str, Sequence[str], int]]) -> None:
    for label, flags, _wait_s in pools:
        upper_label = str(label).upper()
        upper_flags = [str(f).upper() for f in flags]
        if "T4" in upper_label or "T4" in upper_flags:
            raise ValueError(f"Forbidden FP16 T4 pool in BF16-only launcher: {label}")
        base_accel = upper_label.split("-")[0]
        if base_accel not in ALLOWED_BF16_ACCELERATORS:
            raise ValueError(f"Pool {label!r} is not in ALLOWED_BF16_ACCELERATORS={sorted(ALLOWED_BF16_ACCELERATORS)}")


def try_provision_bf16_pools(
    colab_exe: str,
    session: str,
    *,
    pools: Sequence[tuple[str, Sequence[str], int]] = DEFAULT_BF16_POOLS,
    max_rounds: int = 3,
    sleep_between_pools_s: float = 5.0,
    sleep_between_rounds_s: float = 45.0,
) -> tuple[str | None, list[dict[str, str]]]:
    """Probe qualifying BF16 pools across rounds, handling transient HTTP 503 and timeouts."""
    _validate_bf16_pools(pools)
    probe_log: list[dict[str, str]] = []
    n_rounds = max(1, int(max_rounds))

    for rnd in range(1, n_rounds + 1):
        for label, extra_flags, wait_s in pools:
            print(
                f"[CLI] [Round {rnd}/{n_rounds}] Probing BF16 Colab GPU pool: {label} (timeout={wait_s}s)...",
                flush=True,
            )
            t0 = time.perf_counter()
            status = "failed"
            note = ""
            try:
                cp = run_cmd(
                    [colab_exe, "new", "-s", session, *[str(x) for x in extra_flags]],
                    check=False,
                    stream=True,
                    timeout=int(wait_s),
                )
                if cp.returncode == 0:
                    probe_log.append(
                        {
                            "round": str(rnd),
                            "pool": label,
                            "status": "PROVISIONED",
                            "elapsed_s": f"{time.perf_counter()-t0:.1f}",
                        }
                    )
                    return label, probe_log
                lines = (cp.stdout or "").strip().splitlines()
                note = lines[-1] if lines else f"rc={cp.returncode}"
            except subprocess.TimeoutExpired:
                status = "timeout"
                note = f"timeout after {wait_s}s"
                print(f"[CLI] Timed out after {wait_s}s waiting for {label}; checking usage...", flush=True)

            u = run_cmd([colab_exe, "usage"], check=False, timeout=45)
            if "Active assignments: 0" not in (u.stdout or ""):
                sess = run_cmd([colab_exe, "sessions"], check=False, timeout=45)
                if session in (sess.stdout or ""):
                    print(f"[CLI] Reusing newly active session '{session}' ({label})!", flush=True)
                    probe_log.append(
                        {
                            "round": str(rnd),
                            "pool": label,
                            "status": "PROVISIONED_ON_RECHECK",
                            "elapsed_s": f"{time.perf_counter()-t0:.1f}",
                        }
                    )
                    return label, probe_log

            run_cmd([colab_exe, "stop", "-s", session], check=False, timeout=45)
            probe_log.append(
                {
                    "round": str(rnd),
                    "pool": label,
                    "status": status,
                    "elapsed_s": f"{time.perf_counter()-t0:.1f}",
                    "note": sanitize_for_hygiene(note[:180]),
                }
            )
            if sleep_between_pools_s > 0:
                time.sleep(float(sleep_between_pools_s))

        if rnd < n_rounds and sleep_between_rounds_s > 0:
            print(
                f"[CLI] Round {rnd}/{n_rounds} unavailable across BF16 pools; sleeping {sleep_between_rounds_s:.0f}s...",
                flush=True,
            )
            time.sleep(float(sleep_between_rounds_s))

    return None, probe_log


class ColabBF16Session:
    """Context manager managing BF16 provisioning and guaranteed zero-billing cleanup."""

    def __init__(
        self,
        colab_exe: str,
        session: str,
        *,
        reuse_session: str = "",
        pools: Sequence[tuple[str, Sequence[str], int]] = DEFAULT_BF16_POOLS,
        max_rounds: int = 3,
        sleep_between_pools_s: float = 5.0,
        sleep_between_rounds_s: float = 45.0,
    ) -> None:
        self.colab_exe = colab_exe
        self.reuse_session = reuse_session.strip()
        self.session = self.reuse_session or session
        self.pools = pools
        self.max_rounds = max_rounds
        self.sleep_between_pools_s = sleep_between_pools_s
        self.sleep_between_rounds_s = sleep_between_rounds_s
        self.gpu_tier: str | None = None
        self.probe_log: list[dict[str, str]] = []
        self._active = False

    def __enter__(self) -> ColabBF16Session:
        if self.reuse_session:
            self.gpu_tier = "REUSED_BF16"
            self.probe_log = [{"pool": "REUSED", "status": "REUSED_EXISTING_SESSION"}]
            self._active = True
            print(f"[CLI] Reusing live BF16 Colab session '{self.session}' (will stop & verify zero billing on exit).", flush=True)
            return self

        assert_zero_active_before_start(self.colab_exe)
        tier, log = try_provision_bf16_pools(
            self.colab_exe,
            self.session,
            pools=self.pools,
            max_rounds=self.max_rounds,
            sleep_between_pools_s=self.sleep_between_pools_s,
            sleep_between_rounds_s=self.sleep_between_rounds_s,
        )
        self.gpu_tier = tier
        self.probe_log = log
        self._active = tier is not None
        return self

    def __exit__(self, exc_type: Any, exc_val: Any, exc_tb: Any) -> None:
        if self._active:
            print(f"[CLI] Stopping Colab session '{self.session}' and verifying zero active billing...", flush=True)
            ensure_zero_active_after_stop(self.colab_exe, self.session)


def run_remote_prep(
    colab_exe: str,
    session: str,
    prep_script: str,
    *,
    max_attempts: int = 3,
    backoff_s: float = 5.0,
    timeout_s: int = 600,
) -> subprocess.CompletedProcess[str]:
    """Execute a remote Python preparation script with transient failure retries."""
    compile(prep_script, "<remote_prep>", "exec")
    attempts = max(1, int(max_attempts))
    with tempfile.TemporaryDirectory() as td:
        prep_f = Path(td) / "_remote_prep.py"
        prep_f.write_text(prep_script, encoding="utf-8")
        last_exc: Exception | None = None
        for attempt in range(1, attempts + 1):
            try:
                cp = run_cmd(
                    [colab_exe, "exec", "-s", session, "--timeout", str(int(timeout_s)), "-f", str(prep_f)],
                    check=False,
                    stream=True,
                    timeout=int(timeout_s) + 60,
                )
                if cp.returncode == 0:
                    return cp
                last_exc = subprocess.CalledProcessError(cp.returncode, cp.args, output=cp.stdout)
            except subprocess.TimeoutExpired as exc:
                last_exc = exc
            if attempt < attempts:
                print(f"[CLI] Retrying remote prep ({attempt}/{attempts}) after transient issue...", flush=True)
                time.sleep(float(backoff_s))
        assert last_exc is not None
        raise last_exc


def upload_files_with_retries(
    colab_exe: str,
    session: str,
    uploads: Sequence[tuple[Path, str]],
    *,
    max_attempts: int = 3,
    backoff_s: float = 3.0,
    timeout_s: int = 180,
) -> None:
    """Upload local files to remote Colab paths with per-file retry logic."""
    attempts = max(1, int(max_attempts))
    for local_p, remote_p in uploads:
        lp = Path(local_p)
        if not lp.is_file():
            raise FileNotFoundError(f"Missing local upload artifact: {lp}")
        last_exc: Exception | None = None
        for attempt in range(1, attempts + 1):
            try:
                cp = run_cmd(
                    [colab_exe, "upload", "-s", session, str(lp), str(remote_p)],
                    check=False,
                    stream=False,
                    timeout=int(timeout_s),
                )
                if cp.returncode == 0:
                    break
                last_exc = subprocess.CalledProcessError(cp.returncode, cp.args, output=cp.stdout)
            except subprocess.TimeoutExpired as exc:
                last_exc = exc
            if attempt == attempts:
                assert last_exc is not None
                raise last_exc
            print(f"[CLI] Retrying upload for {lp.name} ({attempt}/{attempts})...", flush=True)
            time.sleep(float(backoff_s))


def upload_tar_bundle_with_retries(
    colab_exe: str,
    session: str,
    files: Sequence[tuple[Path, str]],
    remote_extract_dir: str,
    *,
    max_attempts: int = 3,
    backoff_s: float = 3.0,
    timeout_s: int = 240,
) -> None:
    """Bundle multiple files into a .tar.gz, upload with retries, and extract safely remotely."""
    with tempfile.TemporaryDirectory() as td:
        bundle_path = Path(td) / "_stage14_bundle.tar.gz"
        with tarfile.open(bundle_path, "w:gz") as tf:
            for local_p, arc_rel in files:
                lp = Path(local_p)
                if not lp.is_file():
                    raise FileNotFoundError(f"Missing local bundle file: {lp}")
                arc = str(arc_rel).lstrip("/").replace("\\", "/")
                if ".." in Path(arc).parts:
                    raise ValueError(f"Unsafe archive relative path: {arc_rel!r}")
                tf.add(lp, arcname=arc)

        remote_tar = "/content/_stage14_bundle.tar.gz"
        upload_files_with_retries(
            colab_exe,
            session,
            [(bundle_path, remote_tar)],
            max_attempts=max_attempts,
            backoff_s=backoff_s,
            timeout_s=timeout_s,
        )
        extract_script = (
            "import tarfile\n"
            "from pathlib import Path\n"
            f"dest = Path({remote_extract_dir!r})\n"
            "dest.mkdir(parents=True, exist_ok=True)\n"
            f"with tarfile.open({remote_tar!r}, 'r:gz') as tf:\n"
            "    try:\n"
            "        tf.extractall(dest, filter='data')\n"
            "    except TypeError:\n"
            "        tf.extractall(dest)\n"
            f"Path({remote_tar!r}).unlink(missing_ok=True)\n"
        )
        run_remote_prep(
            colab_exe,
            session,
            extract_script,
            max_attempts=max_attempts,
            backoff_s=backoff_s,
            timeout_s=min(timeout_s, 180),
        )


def _safe_extract_tar_to_dir(tar_path: Path, out_dir: Path) -> None:
    out_resolved = out_dir.resolve()
    with tarfile.open(tar_path, "r:*") as tf:
        for member in tf.getmembers():
            m_name = member.name.replace("\\", "/")
            if m_name.startswith("/") or ".." in Path(m_name).parts or re.match(r"^[A-Za-z]:", m_name):
                raise ValueError(f"Unsafe tar member path rejected: {member.name!r}")
            if member.issym() or member.islnk():
                raise ValueError(f"Unsafe symlink/hardlink tar member rejected: {member.name!r}")
            dest = (out_resolved / m_name).resolve()
            dest.relative_to(out_resolved)
        try:
            tf.extractall(out_resolved, filter="data")
        except TypeError:
            tf.extractall(out_resolved)


def download_tar_and_extract(
    colab_exe: str,
    session: str,
    remote_tar: str,
    out_dir: Path,
    *,
    max_attempts: int = 3,
    backoff_s: float = 5.0,
    timeout_s: int = 300,
) -> tuple[bool, int | None]:
    """Download remote tarball with retries, extract safely, and inspect remote_exit_code.txt.

    Returns ``(downloaded_ok, remote_exit_code)`` where ``remote_exit_code`` is ``None`` if the
    tarball could not be downloaded or ``remote_exit_code.txt`` is missing/unparseable so a
    ``colab exec`` return code of 0 never masks a remote Python crash.
    """
    out_path = Path(out_dir)
    out_path.mkdir(parents=True, exist_ok=True)
    local_tar = out_path / Path(remote_tar).name
    attempts = max(1, int(max_attempts))

    downloaded = False
    for attempt in range(1, attempts + 1):
        if local_tar.exists():
            local_tar.unlink()
        try:
            cp = run_cmd(
                [colab_exe, "download", "-s", session, remote_tar, str(local_tar)],
                check=False,
                timeout=int(timeout_s),
            )
            if cp.returncode == 0 and local_tar.is_file() and local_tar.stat().st_size > 0:
                downloaded = True
                break
        except subprocess.TimeoutExpired:
            pass
        if attempt < attempts:
            print(f"[CLI] Retrying download of {remote_tar} ({attempt}/{attempts})...", flush=True)
            time.sleep(float(backoff_s))

    if not downloaded:
        return False, None

    _safe_extract_tar_to_dir(local_tar, out_path)
    local_tar.unlink(missing_ok=True)

    rc_file = out_path / "remote_exit_code.txt"
    if not rc_file.is_file():
        return True, None
    try:
        return True, int(rc_file.read_text(encoding="utf-8").strip())
    except ValueError:
        return True, None


def probe_optional_fast_wheels_snippet(
    out_json_path: str = "/content/stage14a_out/kernel_wheel_probe.json",
) -> str:
    """Return a remote Python snippet that probes prebuilt wheels for fast DeltaNet/conv1d kernels."""
    snippet = f"""
import importlib.metadata, json, subprocess, sys
from pathlib import Path

probe = {{}}
for pkg in ("flash-linear-attention", "causal-conv1d"):
    status = {{"installed": False, "version": None, "install_rc": None, "note": ""}}
    try:
        status["version"] = importlib.metadata.version(pkg)
        status["installed"] = True
        status["note"] = "already_installed"
    except Exception:
        cmd = [sys.executable, "-m", "pip", "install", "--only-binary", ":all:", "-q", pkg]
        try:
            cp = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
            status["install_rc"] = int(cp.returncode)
            if cp.returncode == 0:
                status["version"] = importlib.metadata.version(pkg)
                status["installed"] = True
                status["note"] = "installed_prebuilt_wheel"
            else:
                tail = (cp.stderr or cp.stdout or "").strip().splitlines()
                status["note"] = (tail[-1] if tail else "no_prebuilt_wheel")[:200]
        except Exception as exc:
            status["note"] = repr(exc)[:200]
    probe[pkg] = status
    print(f"[PREP-WHEEL] {{pkg}}: installed={{status['installed']}} version={{status['version']}} note={{status['note']}}", flush=True)

out_p = Path({out_json_path!r})
out_p.parent.mkdir(parents=True, exist_ok=True)
out_p.write_text(json.dumps(probe, indent=2), encoding="utf-8")
"""
    compile(snippet, "<probe_optional_fast_wheels>", "exec")
    return snippet


def setup_remote_cache(
    colab_exe: str,
    session: str,
    *,
    use_drive: bool = False,
    require_drive: bool = False,
    mount_path: str = DEFAULT_DRIVE_MOUNT_PATH,
    cache_subdir: str = DEFAULT_DRIVE_CACHE_SUBDIR,
    timeout_s: int = 120,
) -> RemoteCacheConfig:
    """Configure remote cache dirs, optionally mounting Google Drive with graceful fallback."""
    fallback_cfg = RemoteCacheConfig(
        cache_root="/content",
        hf_home="/content/hf_cache",
        public_cache_dir="/content/public_datasets",
        checkpoints_dir="/content/checkpoints",
        drive_mounted=False,
    )
    if not use_drive:
        return fallback_cfg

    mount_ok = False
    try:
        cp_mount = run_cmd(
            [colab_exe, "drivemount", "-s", session, mount_path],
            check=False,
            stream=True,
            timeout=int(timeout_s),
            allow_stdin=True,
        )
        mount_ok = cp_mount.returncode == 0
    except subprocess.TimeoutExpired:
        mount_ok = False

    if mount_ok:
        drive_root = f"{mount_path.rstrip('/')}/MyDrive/{cache_subdir}"
        verify_script = (
            "from pathlib import Path\n"
            f"mydrive = Path({mount_path.rstrip('/') + '/MyDrive'!r})\n"
            "if not mydrive.is_dir():\n"
            "    raise RuntimeError('Drive MyDrive directory not available')\n"
            f"root = Path({drive_root!r})\n"
            "for sub in ('hf_cache', 'public_datasets', 'checkpoints'):\n"
            "    (root / sub).mkdir(parents=True, exist_ok=True)\n"
            "print('[DRIVE_CACHE_READY]', str(root), flush=True)\n"
        )
        try:
            cp_chk = run_remote_prep(
                colab_exe,
                session,
                verify_script,
                max_attempts=1,
                timeout_s=60,
            )
            if "[DRIVE_CACHE_READY]" in (cp_chk.stdout or ""):
                return RemoteCacheConfig(
                    cache_root=drive_root,
                    hf_home=f"{drive_root}/hf_cache",
                    public_cache_dir=f"{drive_root}/public_datasets",
                    checkpoints_dir=f"{drive_root}/checkpoints",
                    drive_mounted=True,
                )
        except Exception as exc:
            print(f"[CLI] Drive verification failed ({sanitize_for_hygiene(repr(exc))}); falling back to /content.", flush=True)

    if require_drive:
        raise RuntimeError("Google Drive mount failed while require_drive=True")

    print("[CLI] Drive mount unavailable or declined; using non-persistent /content cache.", flush=True)
    return fallback_cfg
