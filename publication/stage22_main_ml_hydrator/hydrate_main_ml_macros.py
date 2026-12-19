#!/usr/bin/env python3
"""Zero-hallucination LaTeX macro & table hydrator for stage22_main_ml_v2.

Stdlib-only, fail-closed, pure LF, UTF-8 without BOM, strictly finite JSON.
Never fabricates missing receipts, never hydrates from `is_mock == True`
receipts unless `--allow-synthetic-preview` is explicitly set (which stamps a
prominent `SYNTHETIC_MOCK_PREVIEW_DO_NOT_SUBMIT` watermark across outputs),
enforces Dot #59 Clauses #1-#6, preserves Row-0 `solve_sealed_table_rule_host`
across every required table, and emits a clean diffable `waveb_results_macros.tex`.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys
from typing import Any, Callable, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple

BS = chr(92)
HYDRATOR_SPEC_ID = "EMFF-STAGE22-MAIN-ML-HYDRATOR-V1"
SYNTHETIC_WATERMARK = "SYNTHETIC_MOCK_PREVIEW_DO_NOT_SUBMIT"
RULE_HOST_SYMBOL = "solve_sealed_table_rule_host"

ROW_ZERO_REQUIRED_TABLES: Tuple[str, ...] = (
    "tab:1a",
    "tab:1bt",
    "tab:1c_fixed",
    "tab:1c_herm16",
    "tab:1c_adapt",
    "tab:1d",
)
ALL_REQUIRED_TABLES: Tuple[str, ...] = ROW_ZERO_REQUIRED_TABLES + ("tab:roofline",)

BANNED_CODECS: frozenset[str] = frozenset(
    {"space_alpha_bijective_63", "alpha63", "piped_signed_decimal_186"}
)
ALLOWED_Q1_EXEC_MODES: frozenset[str] = frozenset({"BATCHED_CACHED", "SERIAL_B1_UNCACHED"})
Q0_Q5_CORE_STAGES: frozenset[str] = frozenset({"meta", "formal", "q1", "q2", "q3", "q4", "q5"})

# Internal/retired tokens prohibited from submission LaTeX (aligned with check_main_ml_v2.py).
FORBIDDEN_MAIN_TEX_TOKENS: Tuple[str, ...] = (
    "Dot2API",
    "Astra",
    "Fleet-",
    "Helium-16",
    "Colab",
    "CAMERA_READY_PASS",
    "Stage-1 Proto-Grokking",
    "7x PHASE",
    "29,991",
    "STATIC_ONLY",
    "59.2%",
    "92.3%",
    "98.6%",
    "4e043906",
    "d0978363",
    "ea054e42",
    "dad4d52c",
    "50314913121",
    "50237236911",
    "47431585826",
    "50266044723",
    "46439135970",
    "1155372a",
    "a603b948",
    "CU/hr",
    "2,430.99",
    "2430.99",
)

# Hygiene patterns mirroring scripts/ci/verify_manifests_and_hygiene.py (zero literal double-backslash).
HYGIENE_PATTERNS: Dict[str, re.Pattern[str]] = {
    "drive path": re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:/"),
    "private directory": re.compile(r"(?i)/(?:users|home|private/var|mnt/data|windows/temp)/"),
    "network share": re.compile(r"(?m)(?:^|[\s'\"])//[a-zA-Z0-9._-]+/"),
    "email": re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}"),
    "credential": re.compile(r"(?:gh[pousr]_|github_pat_|sk-proj-)[A-Za-z0-9_]{16,}"),
    "chat archive": re.compile(r"<(?:USER_REQUEST|conversation_history)>"),
}

# D10: prohibit raw commit SHAs / full hex digests inside submission LaTeX values & text.
RAW_HEX_DIGEST_RE = re.compile(r"\b[0-9a-f]{40,64}\b")
MIXED_COMMIT_SHA_RE = re.compile(r"\b(?=[0-9a-f]*[0-9])(?=[0-9a-f]*[a-f])[0-9a-f]{7,40}\b")
PENDING_CALL_RE = re.compile(re.escape(BS + "PENDING{") + r"([^}]+)\}")
HEX_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
BAD_VALUE_TOKEN_RE = re.compile(r"(?<![A-Za-z])(?:NaN|Infinity|-Infinity|None|undefined)(?![A-Za-z])")

STAGE_RECEIPT_CANDIDATES: Dict[str, Tuple[str, ...]] = {
    "formal": (
        "FORMAL_THEOREM_MAP_V2.json",
        "formal/FORMAL_THEOREM_MAP_V2.json",
        "stage22_formal_sync/FORMAL_THEOREM_MAP_V2.json",
    ),
    "q0": ("q0/q0_receipt.json", "q0_receipt.json"),
    "q1": ("q1/q1_receipt.json", "q1_receipt.json"),
    "q2": ("q2/q2_receipt.json", "q2_receipt.json"),
    "q3": ("q3/q3_receipt.json", "q3_receipt.json"),
    "q4": ("q4/q4_receipt.json", "q4_receipt.json"),
    "q5": ("q5/q5_receipt.json", "q5_receipt.json"),
    "q6": ("q6/waveb_q6_1c_receipt.json", "q6/q6_receipt.json", "waveb_q6_1c_receipt.json"),
    "q7_s5": ("q7/s5_receipt.json", "s5/s5_receipt.json", "s5_receipt.json"),
    "q7_1d": ("q7/track1d_receipt.json", "track1d/track1d_receipt.json", "track1d_receipt.json"),
    "q8": ("q8/q8_receipt.json", "q8_receipt.json"),
    "e1": ("e1/blind64_receipt.json", "blind64/blind64_receipt.json", "blind64_receipt.json"),
}


class HydrationRefusalError(RuntimeError):
    """Raised when fail-closed hydration rejects missing, mock, corrupt, or unsafe inputs."""


@dataclass(frozen=True)
class PendingOccurrence:
    """One concrete occurrence of a Pending macro call inside LaTeX source."""

    lineno: int
    raw_arg: str
    macro_id: str
    start: int
    end: int


@dataclass(frozen=True)
class PendingMacroSpec:
    """Schema entry mapping one normalized Pending macro ID to exact receipt JSON paths."""

    macro_id: str
    stage: str
    receipt_file: Optional[str]
    json_paths: Tuple[str, ...]
    category: str
    is_metric_slot: bool
    required_for_q0_q5: bool
    formatter_name: str
    description: str
    extra_stages: Tuple[str, ...] = ()

    def all_stages(self) -> Tuple[str, ...]:
        return (self.stage,) + self.extra_stages

    def to_dict(self) -> Dict[str, Any]:
        return {
            "macro_id": self.macro_id,
            "stage": self.stage,
            "extra_stages": list(self.extra_stages),
            "receipt_file": self.receipt_file,
            "json_paths": list(self.json_paths),
            "category": self.category,
            "is_metric_slot": self.is_metric_slot,
            "required_for_q0_q5": self.required_for_q0_q5,
            "formatter_name": self.formatter_name,
            "description": self.description,
        }


# ---------------------------------------------------------------------------
# Low-level JSON, formatting, and LaTeX safety helpers
# ---------------------------------------------------------------------------


def _normalize_macro_arg(raw_arg: str) -> str:
    return raw_arg.replace(BS + "_", "_").strip()


def _macro_tex_key(macro_id: str) -> str:
    """Return a pure-ASCII hyphenated key safe inside TeX csname lookup."""
    return macro_id.replace("_", "-").replace(".", "DOT")


def _safe_rel_label(path: Optional[Path], base: Optional[Path] = None) -> Optional[str]:
    """Never leak absolute host paths into JSON reports or LaTeX watermarks."""
    if path is None:
        return None
    if base is not None:
        try:
            return path.resolve().relative_to(base.resolve()).as_posix()
        except ValueError:
            pass
    return path.name


def _reject_nonfinite_constant(token: str) -> Any:
    raise HydrationRefusalError(f"Non-finite JSON constant rejected: {token}")


def _unique_object_hook(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise HydrationRefusalError(f"Duplicate JSON key detected: {k!r}")
        out[k] = v
    return out


def check_finite_json(obj: Any, ctx: str = "$") -> None:
    if isinstance(obj, bool) or obj is None or isinstance(obj, (int, str)):
        return
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise HydrationRefusalError(f"Non-finite JSON float at {ctx}: {obj!r}")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_finite_json(v, f"{ctx}.{k}")
        return
    if isinstance(obj, list):
        for i, v in enumerate(obj):
            check_finite_json(v, f"{ctx}[{i}]")
        return
    raise HydrationRefusalError(f"Unsupported JSON value type at {ctx}: {type(obj).__name__}")


def load_json_strict(path: Path, label: Optional[str] = None) -> Dict[str, Any]:
    lbl = label or path.name
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise HydrationRefusalError(f"{lbl}: UTF-8 BOM forbidden")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise HydrationRefusalError(f"{lbl}: invalid UTF-8: {exc}") from exc
    try:
        data = json.loads(
            text,
            parse_constant=_reject_nonfinite_constant,
            object_pairs_hook=_unique_object_hook,
        )
    except json.JSONDecodeError as exc:
        raise HydrationRefusalError(f"{lbl}: invalid JSON: {exc}") from exc
    if not isinstance(data, dict):
        raise HydrationRefusalError(f"{lbl}: expected JSON object at root")
    check_finite_json(data, lbl)
    return data


def write_bytes_lf_atomic(path: Path, data: bytes) -> str:
    if b"\r" in data:
        raise HydrationRefusalError(f"Refusing to write CR/CRLF bytes to {path.name}")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(data)
    os.replace(tmp, path)
    return hashlib.sha256(data).hexdigest()


def write_json_lf(path: Path, payload: Mapping[str, Any]) -> str:
    check_finite_json(dict(payload), path.name)
    text = json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n"
    return write_bytes_lf_atomic(path, text.encode("utf-8"))


def _require_mapping(obj: Any, path_desc: str) -> Mapping[str, Any]:
    if not isinstance(obj, Mapping):
        raise HydrationRefusalError(f"Missing or non-object field at {path_desc}")
    return obj


def _get_nested(data: Mapping[str, Any], dotted: str) -> Any:
    cur: Any = data
    for part in dotted.split("."):
        if not isinstance(cur, Mapping) or part not in cur:
            raise HydrationRefusalError(f"Missing required JSON key path: {dotted}")
        cur = cur[part]
    return cur


def _has_nested(data: Mapping[str, Any], dotted: str) -> bool:
    cur: Any = data
    for part in dotted.split("."):
        if not isinstance(cur, Mapping) or part not in cur:
            return False
        cur = cur[part]
    return True


def _require_int(val: Any, path_desc: str, *, min_value: Optional[int] = None) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise HydrationRefusalError(f"Expected integer at {path_desc}, got {val!r}")
    if min_value is not None and val < min_value:
        raise HydrationRefusalError(f"Integer at {path_desc} below minimum {min_value}: {val}")
    return val


def _require_float(val: Any, path_desc: str) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise HydrationRefusalError(f"Expected finite number at {path_desc}, got {val!r}")
    out = float(val)
    if not math.isfinite(out):
        raise HydrationRefusalError(f"Non-finite number at {path_desc}: {val!r}")
    return out


def _require_str(val: Any, path_desc: str, *, nonempty: bool = True) -> str:
    if not isinstance(val, str):
        raise HydrationRefusalError(f"Expected string at {path_desc}, got {val!r}")
    s = val.strip()
    if nonempty and not s:
        raise HydrationRefusalError(f"Empty string at {path_desc}")
    return s


def fmt_float(val: Any, path_desc: str, decimals: int = 4) -> str:
    num = _require_float(val, path_desc)
    return f"{num:.{decimals}f}"


def fmt_signed(val: Any, path_desc: str, decimals: int = 4) -> str:
    num = _require_float(val, path_desc)
    return f"{num:+.{decimals}f}"


def fmt_ratio(k_val: Any, n_val: Any, path_desc: str) -> str:
    k = _require_int(k_val, f"{path_desc}.k", min_value=0)
    n = _require_int(n_val, f"{path_desc}.n", min_value=1)
    if k > n:
        raise HydrationRefusalError(f"Invalid ratio {k}/{n} at {path_desc}: k > n")
    return f"{k}/{n}"


def fmt_pct_from_frac(val: Any, path_desc: str, decimals: int = 2) -> str:
    num = _require_float(val, path_desc)
    return f"{100.0 * num:.{decimals}f}{BS}%"


def sanitize_latex_text(raw: str, path_desc: str) -> str:
    """Escape plain text for safe LaTeX output without introducing double backslashes or leaks."""
    if "\r" in raw or "\n" in raw:
        raise HydrationRefusalError(f"Control newline not allowed in LaTeX value for {path_desc}")
    if (BS + BS) in raw:
        raise HydrationRefusalError(f"Literal double backslash forbidden in LaTeX value for {path_desc}")
    if BAD_VALUE_TOKEN_RE.search(raw):
        raise HydrationRefusalError(f"Invalid sentinel token in value for {path_desc}: {raw!r}")
    if RAW_HEX_DIGEST_RE.search(raw) or MIXED_COMMIT_SHA_RE.search(raw):
        raise HydrationRefusalError(f"Raw commit SHA / hex digest forbidden (D10) in {path_desc}: {raw!r}")
    out_chars: List[str] = []
    escapes = {
        "_": BS + "_",
        "%": BS + "%",
        "&": BS + "&",
        "#": BS + "#",
        "$": BS + "$",
        "{": BS + "{",
        "}": BS + "}",
        "~": BS + "textasciitilde{}",
        "^": BS + "textasciicircum{}",
    }
    for ch in raw:
        if ch == BS:
            raise HydrationRefusalError(f"Backslash forbidden in plain-text receipt field {path_desc}")
        out_chars.append(escapes.get(ch, ch))
    return "".join(out_chars)


def _tex_code(raw: str, path_desc: str) -> str:
    return f"{BS}texttt{{{sanitize_latex_text(raw, path_desc)}}}"


def _validate_hydrated_fragment(macro_id: str, tex_fragment: str) -> str:
    if "\r" in tex_fragment or "\n" in tex_fragment:
        raise HydrationRefusalError(f"Multiline hydrated fragment disallowed for {macro_id}")
    if (BS + BS) in tex_fragment:
        raise HydrationRefusalError(f"Double backslash disallowed in hydrated fragment for {macro_id}")
    if BAD_VALUE_TOKEN_RE.search(tex_fragment):
        raise HydrationRefusalError(f"Forbidden sentinel token in hydrated fragment for {macro_id}: {tex_fragment!r}")
    if RAW_HEX_DIGEST_RE.search(tex_fragment) or MIXED_COMMIT_SHA_RE.search(tex_fragment):
        raise HydrationRefusalError(f"Raw hex SHA detected (D10) in hydrated fragment for {macro_id}: {tex_fragment!r}")
    for tok in FORBIDDEN_MAIN_TEX_TOKENS:
        if tok in tex_fragment:
            raise HydrationRefusalError(f"Forbidden submission token {tok!r} in hydrated fragment for {macro_id}")
    normalized = tex_fragment.replace(BS, "/")
    for label, pat in HYGIENE_PATTERNS.items():
        if pat.search(normalized):
            raise HydrationRefusalError(f"Hygiene violation ({label}) in hydrated fragment for {macro_id}")
    if re.search(r"(?<!" + re.escape(BS) + r")&", tex_fragment):
        raise HydrationRefusalError(f"Unescaped '&' in hydrated fragment for {macro_id}")
    return tex_fragment


# ---------------------------------------------------------------------------
# Dynamic extraction of Pending macro calls
# ---------------------------------------------------------------------------


def _strip_latex_comment_line(line: str) -> str:
    out: List[str] = []
    i = 0
    while i < len(line):
        if line[i] == "%" and (i == 0 or line[i - 1] != BS):
            break
        out.append(line[i])
        i += 1
    return "".join(out)


def extract_pending_macros(tex: str) -> List[PendingOccurrence]:
    """Dynamically extract every Pending macro call outside LaTeX comments."""
    occurrences: List[PendingOccurrence] = []
    offset = 0
    for lineno, raw_line in enumerate(tex.splitlines(keepends=True), start=1):
        code = _strip_latex_comment_line(raw_line.rstrip("\r\n"))
        for m in PENDING_CALL_RE.finditer(code):
            raw_arg = m.group(1)
            occurrences.append(
                PendingOccurrence(
                    lineno=lineno,
                    raw_arg=raw_arg,
                    macro_id=_normalize_macro_arg(raw_arg),
                    start=offset + m.start(),
                    end=offset + m.end(),
                )
            )
        offset += len(raw_line)
    return occurrences


# ---------------------------------------------------------------------------
# Complete auditable PENDING_MACRO_REGISTRY (72 unique / 77 occurrences)
# ---------------------------------------------------------------------------


def _build_registry() -> Dict[str, PendingMacroSpec]:
    specs: List[PendingMacroSpec] = [
        # --- Meta prose pattern marker (3 occurrences: lines 69, 111, 170) ---
        PendingMacroSpec(
            macro_id="WAVE_B_...",
            stage="meta",
            receipt_file=None,
            json_paths=(),
            category="prose_pattern_reference",
            is_metric_slot=False,
            required_for_q0_q5=True,
            formatter_name="fmt_prose_pattern_ref",
            description="Literal prose documentation marker naming the Wave-B placeholder prefix.",
        ),
        # --- Formal Lean Cloud-CI receipt (FORMAL_THEOREM_MAP_V2.json; Dot #59 Clause #6) ---
        PendingMacroSpec(
            macro_id="WAVE_B_LEAN_CI_CFO_UNWRAP_COUNT",
            stage="formal",
            receipt_file="FORMAL_THEOREM_MAP_V2.json",
            json_paths=(
                "ci_gate_status",
                "accounting.baseline_verified_public_count",
                "accounting.verified_public_declarations_delta",
                "accounting.verified_public_declarations_count",
                "accounting.verified_public_by_kind.theorem",
                "accounting.verified_public_by_kind.lemma",
                "accounting.verified_public_by_kind.proposition",
                "accounting.verified_public_by_kind.hardware_assumption",
                "accounting.hardware_assumptions_count_excluded_from_lean_total",
                "accounting.pending_public_declarations_count",
                "accounting.stage22_unwrap_paper_a_flagship_theorem_count",
                "accounting.stage22_unwrap_hardware_appendix_count",
                "accounting.stage22_unwrap_demoted_proposition_count",
            ),
            category="formal_ci",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_lean_cfo_unwrap",
            description="Cloud-CI Lean 4 count 177+16=193 with role split 190/1/2 (14+1+1 additive; 6 HW assumptions excluded; never 193 new theorems).",
        ),
        # --- Stage Q1 (7 macros, tab:roofline) ---
        PendingMacroSpec(
            macro_id="WAVE_B_Q1_COLON209_SSYS",
            stage="q1",
            receipt_file="q1/q1_receipt.json",
            json_paths=(
                "optimization_telemetry.prefix_cache_bench.colon209_ssys.wall_ms",
                "optimization_telemetry.prefix_cache_bench.colon209_ssys.speedup_vs_alpha63",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q1_colon209_ssys",
            description="Measured arrow_colon_209 + S_sys prefix-cached latency and speedup vs uncached alpha63.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q1_DENSE155_SSYS",
            stage="q1",
            receipt_file="q1/q1_receipt.json",
            json_paths=(
                "optimization_telemetry.prefix_cache_bench.dense155_ssys.wall_ms",
                "optimization_telemetry.prefix_cache_bench.dense155_ssys.speedup_vs_base352",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q1_dense155_ssys",
            description="Measured dense_signed_no_delim_155 + S_sys prefix-cached latency and speedup vs base352.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q1_BATCH_PARITY",
            stage="q1",
            receipt_file="q1/q1_receipt.json",
            json_paths=(
                "execution_mode_locked",
                "m14_phase0_parity.fp32_parity.max_abs_dlogit",
                "m14_phase0_parity.fp32_parity.cosine_sim",
                "m14_phase0_parity.bf16_parity.max_abs_diff",
                "m14_phase0_parity.bf16_parity.argmax_flips",
                "m14_phase0_parity.bf16_parity.n_probes",
                "m14_phase0_parity.train_grad_parity.passed",
                "q14_strict_6criterion_cert.passed",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q1_batch_parity",
            description="Q1 live-host 6-criterion parity cert and locked execution mode (Dot #59 Clause #1).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q1_1C_STEP_S",
            stage="q1",
            receipt_file="q1/q1_receipt.json",
            json_paths=(
                "m14_phase0_parity.stage22c_step_bench.serial_step_s",
                "m14_phase0_parity.stage22c_step_bench.pair_bwd_step_s",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q1_1c_step_s",
            description="Measured Track 1C serial vs pair-bwd step time (s/step).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q1_P0ACT_VRAM",
            stage="q1",
            receipt_file="q1/q1_receipt.json",
            json_paths=(
                "m14_phase0_parity.vram_budget.device_peak_gib",
                "m14_phase0_parity.vram_budget.projected_l4_lru32_fork4_gib",
                "m14_phase0_parity.vram_budget.limit_gib",
                "m14_phase0_parity.active_qproj_info.saved_weight_plus_adam_mib",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q1_p0act_vram",
            description="P0_act measured peak VRAM, projected L4 GiB, and AdamW savings.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q1_CONV1D_STATUS",
            stage="q1",
            receipt_file="q1/q1_receipt.json",
            json_paths=(
                "m14_phase0_parity.causal_conv1d_probe.status",
                "m14_phase0_parity.causal_conv1d_probe.backend_choice",
                "m14_phase0_parity.causal_conv1d_probe.build_elapsed_s",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q1_conv1d_status",
            description="SM 8.9 causal-conv1d probe/build status and locked backend choice.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q1_CHECKSUM_MS",
            stage="q1",
            receipt_file="q1/q1_receipt.json",
            json_paths=(
                "m14_phase0_parity.checksum_benchmark.cpu_sha256_ms_per_sample",
                "m14_phase0_parity.checksum_benchmark.splitmix128_ms_per_sample",
                "m14_phase0_parity.checksum_benchmark.projected_cpu_sha256_1bt_s",
                "m14_phase0_parity.checksum_benchmark.selected_inner_loop_digest",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q1_checksum_ms",
            description="CPU SHA-256 vs keyed 128-bit SplitMix latency and auto-selected inner-loop digest.",
        ),
        # --- Stage Q2 (3 macros) ---
        PendingMacroSpec(
            macro_id="WAVE_B_Q2_TIME",
            stage="q2",
            receipt_file="q2/q2_receipt.json",
            json_paths=("wall_seconds",),
            category="timing",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q2_time",
            description="Q2 base352 anchor wall time (s).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q2_B4_BASE352_S",
            stage="q2",
            receipt_file="q2/q2_receipt.json",
            json_paths=("wall_seconds", "micro_batch_size_used", "steps_run"),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q2_b4_base352_s",
            description="Q2 base352 B=4/locked-mode anchor time and step count.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q2_BASE352_B4_ANCHOR",
            stage="q2",
            receipt_file="q2/q2_receipt.json",
            json_paths=(
                "codec_name",
                "steps_run",
                "micro_batch_size_used",
                "loss_first",
                "loss_last",
                "nonfinite_grad_count",
                "deceptive_text_bypass.max_abs_diff",
                "verdict",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q2_anchor",
            description="Q2 base352 anchor loss, bypass, and finite-gradient verification.",
        ),
        # --- Stage Q3 (9 macros: 6 table + 3 abstract summaries) ---
        PendingMacroSpec(
            macro_id="WAVE_B_Q3_AS1_TIME",
            stage="q3",
            receipt_file="q3/q3_receipt.json",
            json_paths=("a_s1_v2_receipt_summary.wall_seconds",),
            category="timing",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q3_as1_time",
            description="Q3 A-S1 v2 wall time (s).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q3_AS1_V2_METRICS",
            stage="q3",
            receipt_file="q3/q3_receipt.json",
            json_paths=(
                "a_s1_v2_receipt_summary.strict_6_intersection.verdict",
                "a_s1_v2_receipt_summary.strict_6_intersection.metrics.strict_k",
                "a_s1_v2_receipt_summary.strict_6_intersection.metrics.strict_n",
                "a_s1_v2_receipt_summary.strict_6_intersection.metrics.signal_causal_drop",
                "a_s1_v2_receipt_summary.strict_6_intersection.metrics.gold_logit_delta",
                "a_s1_v2_receipt_summary.strict_6_intersection.metrics.same_pred",
                "a_s1_v2_receipt_summary.strict_6_intersection.metrics.phase_k",
                "a_s1_v2_receipt_summary.strict_6_intersection.metrics.phase_n",
                "a_s1_v2_receipt_summary.strict_6_intersection.metrics.tail16_single_ans",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q3_as1_metrics",
            description="Q3 A-S1 v2 6-condition intersection metrics.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q3_D0R_TIME",
            stage="q3",
            receipt_file="q3/q3_receipt.json",
            json_paths=("a_d0r_3seed.wall_seconds",),
            category="timing",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q3_d0r_time",
            description="Q3 3-seed A-D0R total wall time (s).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q3_AD0R_3SEED_SUM_MIN_B",
            stage="q3",
            receipt_file="q3/q3_receipt.json",
            json_paths=(
                "a_d0r_3seed.seed_records",
                "a_d0r_3seed.gate.pooled_b2_comp",
                "a_d0r_3seed.gate.min_seed_b2_comp",
                "a_d0r_3seed.gate.per_view_b_ok",
                "a_d0r_3seed.q12_b_condition_audit.passed",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q3_ad0r_3seed",
            description="Q3 3-seed A-D0R pooled/min B2_comp_strict and per-intervention B|gold_A (Dot #59 Clause #2).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q3_AS2_TIME",
            stage="q3",
            receipt_file="q3/q3_receipt.json",
            json_paths=("a_s2_wsd512.wall_seconds",),
            category="timing",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q3_as2_time",
            description="Q3 WSD-512 A-S2 wall time (s).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q3_AS2_DEV64_CF64_ND64_T12",
            stage="q3",
            receipt_file="q3/q3_receipt.json",
            json_paths=(
                "a_s2_wsd512.a_s2_gate.counts.b2_comp_strict",
                "a_s2_wsd512.a_s2_gate.denominators.b2_n",
                "a_s2_wsd512.a_s2_gate.counts.cf64_strict",
                "a_s2_wsd512.a_s2_gate.counts.nondeg64_strict",
                "a_s2_wsd512.a_s2_gate.denominators.nondeg64_n",
                "a_s2_wsd512.a_s2_gate.counts.t12_strict",
                "a_s2_wsd512.a_s2_gate.denominators.t12_n",
                "a_s2_wsd512.a_s2_gate.counts.power_68_count",
                "a_s2_wsd512.a_s2_gate.counts.null_68_count",
                "a_s2_wsd512.a_s2_gate.passed",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q3_as2_table",
            description="Q3 A-S2 B2/CF64/ND64/independent T12/POWER/NULL counts (Dot #59 Clause #2).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q3_ALPHA_AS2_SUMMARY",
            stage="q3",
            receipt_file="q3/q3_receipt.json",
            json_paths=("a_s2_wsd512.a_s2_gate.counts", "a_s2_wsd512.a_s2_gate.denominators"),
            category="abstract_summary",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q3_as2_summary",
            description="Outcome Alpha abstract Track 1A A-S2 summary.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q3_BETA_AS2_SUMMARY",
            stage="q3",
            receipt_file="q3/q3_receipt.json",
            json_paths=("a_s2_wsd512.a_s2_gate.counts", "a_s2_wsd512.a_s2_gate.denominators"),
            category="abstract_summary",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q3_as2_summary",
            description="Outcome Beta abstract Track 1A A-S2 summary.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q3_GAMMA_AS2_SUMMARY",
            stage="q3",
            receipt_file="q3/q3_receipt.json",
            json_paths=("a_s2_wsd512.a_s2_gate.counts", "a_s2_wsd512.a_s2_gate.denominators"),
            category="abstract_summary",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q3_as2_summary",
            description="Outcome Gamma abstract Track 1A A-S2 summary.",
        ),
        # --- Stage Q4 (5 macros) ---
        PendingMacroSpec(
            macro_id="WAVE_B_Q4_CODEC_T",
            stage="q4",
            receipt_file="q4/q4_receipt.json",
            json_paths=("wall_seconds",),
            category="timing",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q4_codec_t",
            description="Q4 3-arm codec matrix wall time (s).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q4_CODEC_MATRIX_SNR",
            stage="q4",
            receipt_file="q4/q4_receipt.json",
            json_paths=(
                "winning_codec",
                "arm_metrics.base352.t_oracle_hits_by_snr",
                "arm_metrics.dense_signed_no_delim_155.t_oracle_hits_by_snr",
                "arm_metrics.arrow_colon_209.t_oracle_hits_by_snr",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q4_codec_matrix",
            description="Q4 3-arm signed-decimal T_ORACLE 0/5/10/20 dB matrix and winning codec (no alpha63).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q4_SUF_T",
            stage="q4",
            receipt_file="q4/q4_receipt.json",
            json_paths=("alias_bpe_audit_canon_v1.wall_seconds",),
            category="timing",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q4_suf_t",
            description="Q4 SUFFIX-CANON-v1 audit wall time (s).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q4_SUFFIX_CANON_V1",
            stage="q4",
            receipt_file="q4/q4_receipt.json",
            json_paths=(
                "alias_bpe_audit_canon_v1.mismatch_count",
                "alias_bpe_audit_canon_v1.total_pairs",
                "alias_bpe_audit_v1.mismatch_count",
                "alias_bpe_audit_canon_v1.passed",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q4_suffix_canon",
            description="Q4 EMFF-S22A-SUFFIX-CANON-v1 BPE boundary mismatch reduction.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q4_NOCACHE_S",
            stage="q4",
            receipt_file="q4/q4_receipt.json",
            json_paths=(
                "nocache_bench.dense155_s",
                "nocache_bench.colon209_s",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q4_nocache_s",
            description="Q4 uncached dense155 / colon209 wall time (s).",
        ),
        # --- Stage Q5 (11 macros: 9 table + 2 abstract summaries) ---
        PendingMacroSpec(
            macro_id="WAVE_B_Q5_TORACLE_0_5_10",
            stage="q5",
            receipt_file="q5/q5_receipt.json",
            json_paths=(
                "eval_1bt_pub128_full.t_oracle_by_snr.0dB",
                "eval_1bt_pub128_full.t_oracle_by_snr.5dB",
                "eval_1bt_pub128_full.t_oracle_by_snr.10dB",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q5_toracle",
            description="Q5 pub128 T_ORACLE readability gate at 0/5/10 dB.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q5_PRIMARY_EM2_MINUS_B0_4_5",
            stage="q5",
            receipt_file="q5/q5_receipt.json",
            json_paths=(
                "eval_1bt_pub128_full.degraded.panels.B2_NONDEG64.frontends.T_EM2.root_strict_acc",
                "eval_1bt_pub128_full.degraded.panels.B2_NONDEG64.frontends.T_B0_PHYS.root_strict_acc",
                "eval_1bt_pub128_full.degraded.panels.B2_NONDEG64.frontends.T_EM2.n_roots",
                "q12_nonzero_margin_k2_inference.primary_inference_method",
                "q12_nonzero_margin_k2_inference.contrasts.B2_NONDEG64_g4_5dB_EM2_minus_B0.methods",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q5_primary_deg",
            description="Q5 primary degraded contrast T_EM2 - T_B0_PHYS at (4, 5 dB) with 1s-95% LB and p-value.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q5_CLEAN_NI_0_10",
            stage="q5",
            receipt_file="q5/q5_receipt.json",
            json_paths=(
                "q12_nonzero_margin_k2_inference.primary_inference_method",
                "q12_nonzero_margin_k2_inference.contrasts.B2_NONDEG64_g0_10dB_NI_EM2_minus_B0.methods",
                "q12_nonzero_margin_k2_inference.decision_frameworks.iut_simultaneous.all_components_pass",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q5_clean_ni",
            description="Q5 primary clean NI contrast at (0, 10 dB) with 1s-95% LB and IUT status.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q5_DIAG_ARMS_PUB128",
            stage="q5",
            receipt_file="q5/q5_receipt.json",
            json_paths=(
                "eval_1bt_pub128_full.degraded.panels.B2_NONDEG64.frontends.T_EDGE",
                "eval_1bt_pub128_full.degraded.panels.B2_NONDEG64.frontends.T_SINGER",
                "eval_1bt_pub128_full.degraded.panels.B2_NONDEG64.frontends.T_RAW_F",
                "eval_1bt_pub128_full.degraded.panels.B2_NONDEG64.frontends.T_B0_PHYS_CAL",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q5_diag_arms",
            description="Q5 diagnostic comparator arms on pub128 degraded cell.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q5_CTRL_STRESS_256",
            stage="q5",
            receipt_file="q5/q5_receipt.json",
            json_paths=(
                "control_zero_event_clopper_pearson_1s95.k",
                "control_zero_event_clopper_pearson_1s95.n",
                "control_zero_event_clopper_pearson_1s95.one_sided_upper",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q5_ctrl_stress",
            description="Q5 independent negative-control events k/N and 1s-95% Clopper-Pearson UB (Dot #59 Clause #4).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q5_HOL_A_SPARSE_FADE",
            stage="q5",
            receipt_file="q5/q5_receipt.json",
            json_paths=(
                "hol_1bt_suite_a_to_d.subpanel_a.t_em2_z4_correct",
                "hol_1bt_suite_a_to_d.subpanel_a.t_singer_z4_correct",
                "hol_1bt_suite_a_to_d.subpanel_a.t_edge_z4_correct",
                "hol_1bt_suite_a_to_d.subpanel_a.n_roots",
                "hol_1bt_suite_a_to_d.subpanel_a.delta_em2_minus_edge_acc",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q5_hol_a",
            description="Q5 1B-T-HOL Subpanel A (sparse single-edge fade).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q5_HOL_B_ANOMALY",
            stage="q5",
            receipt_file="q5/q5_receipt.json",
            json_paths=("hol_1bt_suite_a_to_d.subpanel_b.per_angle", "hol_1bt_suite_a_to_d.subpanel_b.passed"),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q5_hol_b",
            description="Q5 1B-T-HOL Subpanel B (non-closed loop anomaly).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q5_HOL_C_CHIRALITY",
            stage="q5",
            receipt_file="q5/q5_receipt.json",
            json_paths=(
                "hol_1bt_suite_a_to_d.subpanel_c.n_roots",
                "hol_1bt_suite_a_to_d.subpanel_c.exact_curved_pos_neg_max_tri_radial_diff",
                "hol_1bt_suite_a_to_d.subpanel_c.q127_noiseless_curved_pos_phi012_rad",
                "hol_1bt_suite_a_to_d.subpanel_c.q127_noiseless_curved_neg_phi012_rad",
                "hol_1bt_suite_a_to_d.subpanel_c.passed",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q5_hol_c",
            description="Q5 1B-T-HOL Subpanel C (q127 3blk-QPSK chirality).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q5_HOL_D_ALIAS_STRESS",
            stage="q5",
            receipt_file="q5/q5_receipt.json",
            json_paths=(
                "hol_1bt_suite_a_to_d.subpanel_d.n_roots_per_attack",
                "hol_1bt_suite_a_to_d.subpanel_d.nyquist_1p15pi.rejected_by_glrt_gate",
                "hol_1bt_suite_a_to_d.subpanel_d.witness_h_period128.rejected_with_template",
                "hol_1bt_suite_a_to_d.subpanel_d.witness_c_interferer_20dB.rejected_by_glrt_sec_peak",
                "hol_1bt_suite_a_to_d.subpanel_d.passed",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q5_hol_d",
            description="Q5 1B-T-HOL Subpanel D (Nyquist 1.15pi, Witness H/C alias rejection).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q5_ALPHA_1BT_SUMMARY",
            stage="q5",
            receipt_file="q5/q5_receipt.json",
            json_paths=(
                "q12_nonzero_margin_k2_inference.contrasts",
                "control_zero_event_clopper_pearson_1s95",
            ),
            category="abstract_summary",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q5_summary",
            description="Outcome Alpha abstract Track 1B-T pub128 summary.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q5_BETA_1BT_SUMMARY",
            stage="q5",
            receipt_file="q5/q5_receipt.json",
            json_paths=(
                "q12_nonzero_margin_k2_inference.contrasts",
                "control_zero_event_clopper_pearson_1s95",
            ),
            category="abstract_summary",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q5_summary",
            description="Outcome Beta abstract Track 1B-T pub128 summary.",
        ),
        # --- Post-Q5 Stage Q6 (13 macros, NOT pre-authorized per Dot #59) ---
        PendingMacroSpec(
            macro_id="WAVE_B_Q6_ALPHA_1C_SUMMARY",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("confirm128_effective_n", "confirm128_verdict", "paired_logit_contrast.mean_logit_diff"),
            category="abstract_summary",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_alpha_summary",
            description="Outcome Alpha abstract Track 1C confirm128 summary (post-Q5).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q6_BETA_M2_SUMMARY",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("arm_metrics.M2_act.strict_k", "arm_metrics.M2_act.n_roots", "arm_metrics.M2_act.sign_delta_mean"),
            category="abstract_summary",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_m2_summary",
            description="Outcome Beta abstract M2-act summary (post-Q5).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q6_BETA_HERM16_SUMMARY",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("herm16_executed", "herm16_summary.strict_k", "herm16_summary.n_roots", "herm16_verdict"),
            category="abstract_summary",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_herm16_summary",
            description="Outcome Beta abstract Herm16 knock-in summary (post-Q5).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q6_CQGATE_BAL",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("arm_metrics.C_QGate_Bal.strict_k", "arm_metrics.C_QGate_Bal.n_roots", "arm_metrics.C_QGate_Bal.sign_delta_mean"),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_arm",
            description="Q6 Table 3A C-QGate-Bal cell.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q6_M2_ACT_3SEED",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("arm_metrics.M2_act.strict_k", "arm_metrics.M2_act.n_roots", "arm_metrics.M2_act.sign_delta_mean"),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_arm",
            description="Q6 Table 3A M2-act 3-seed cell.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q6_M6_ACT_3SEED",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("arm_metrics.M6_act.strict_k", "arm_metrics.M6_act.n_roots", "arm_metrics.M6_act.sign_delta_mean"),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_arm",
            description="Q6 Table 3A M6-act 3-seed cell.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q6_C3_WSD_WD_NEGCTRL",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("arm_metrics.C3_WSD_1024_WD.strict_k", "arm_metrics.C3_WSD_1024_WD.n_roots", "arm_metrics.C3_WSD_1024_WD.sign_delta_mean"),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_arm",
            description="Q6 Table 3A C3-WSD-1024-WD canary cell.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q6_HERM16_KNOCKIN",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("herm16_executed", "herm16_summary.strict_k", "herm16_summary.n_roots", "herm16_verdict"),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_herm16_summary",
            description="Q6 Table 3B Herm16 diagnostic knock-in cell.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q6_C6_160_DECOUPLED",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("arm_metrics.C6_160_decoupled.strict_k", "arm_metrics.C6_160_decoupled.n_roots", "arm_metrics.C6_160_decoupled.sign_delta_mean"),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_arm",
            description="Q6 Table 3C C6-160-decoupled cell.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q6_T0H_P",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("quarantined_metrics.tier0h_k2.active_params_label",),
            category="param_count",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_t0h_p",
            description="Q6 Table 3C Tier 0-H active params.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q6_TIER0H_K2_QUAR",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("quarantined_metrics.tier0h_k2.strict_k", "quarantined_metrics.tier0h_k2.n_roots"),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_t0h_metric",
            description="Q6 Table 3C quarantined Tier 0-H k=2 metric.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q6_T2_P",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("quarantined_metrics.tier2_bilin.active_params_label",),
            category="param_count",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_t2_p",
            description="Q6 Table 3C Tier 2 active params.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q6_TIER2_BILIN_QUAR",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("quarantined_metrics.tier2_bilin.strict_k", "quarantined_metrics.tier2_bilin.n_roots"),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_t2_metric",
            description="Q6 Table 3C quarantined Tier 2 metric.",
        ),
        # --- Post-Q5 Stage Q7 (9 macros: S5 + Track 1D; NOT pre-authorized per Dot #59) ---
        PendingMacroSpec(
            macro_id="WAVE_B_Q7_RULEHOST_1D",
            stage="q7_1d",
            receipt_file="q7/track1d_receipt.json",
            json_paths=("summary_table.row0_rule_host.heldout64_acc",),
            category="abstract_summary",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q7_1d_rulehost",
            description="Track 1D Row-0 RuleHost held-out accuracy.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q7_LLM_1D",
            stage="q7_1d",
            receipt_file="q7/track1d_receipt.json",
            json_paths=("summary_table.llm_host.heldout64_oracle_acc",),
            category="abstract_summary",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q7_1d_llm",
            description="Track 1D LLM held-out oracle accuracy.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q7_1D_BETA_SUMMARY",
            stage="q7_1d",
            receipt_file="q7/track1d_receipt.json",
            json_paths=(
                "summary_table.row0_rule_host.heldout64_acc",
                "summary_table.llm_host.heldout64_oracle_acc",
                "controls.total_ctrl_violations",
                "controls.total_ctrl_probes",
            ),
            category="abstract_summary",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q7_1d_summary",
            description="Outcome Beta abstract Track 1D summary.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q7_GAMMA_1D_SUMMARY",
            stage="q7_1d",
            receipt_file="q7/track1d_receipt.json",
            json_paths=(
                "summary_table.row0_rule_host.heldout64_acc",
                "summary_table.llm_host.heldout64_oracle_acc",
                "controls.total_ctrl_violations",
                "controls.total_ctrl_probes",
            ),
            category="abstract_summary",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q7_1d_summary",
            description="Outcome Gamma abstract Track 1D summary.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q7_1D_P",
            stage="q7_1d",
            receipt_file="q7/track1d_receipt.json",
            json_paths=("active_params_label",),
            category="param_count",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q7_1d_p",
            description="Track 1D Table 3D active parameter count.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q7_TRACK1D_OPEN_SPEC",
            stage="q7_1d",
            receipt_file="q7/track1d_receipt.json",
            json_paths=(
                "summary_table.row0_rule_host.heldout64_acc",
                "summary_table.llm_host.heldout64_oracle_acc",
                "controls.total_ctrl_violations",
                "controls.total_ctrl_probes",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q7_1d_summary",
            description="Track 1D Table 3D & Limitations open-spec metric summary.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q7_S5_SUMMARY",
            stage="q7_s5",
            receipt_file="q7/s5_receipt.json",
            json_paths=(
                "track1a_2seed.mean_l_early_over_l_late",
                "track1c_bcont_q24.sign_saddle_probe.sign_saddle_verdict",
                "track1c_bcont_q24.ctrl_violations",
            ),
            category="abstract_summary",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q7_s5_summary",
            description="S5 Qwen2.5-3B abstract summary (Outcomes Alpha/Beta).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q7_S5_P",
            stage="q7_s5",
            receipt_file="q7/s5_receipt.json",
            json_paths=("active_params_label",),
            category="param_count",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q7_s5_p",
            description="S5 Table 3D active parameter count.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q7_S5_QWEN25_3B",
            stage="q7_s5",
            receipt_file="q7/s5_receipt.json",
            json_paths=(
                "track1a_2seed.mean_l_early_over_l_late",
                "track1c_bcont_q24.sign_saddle_probe.sign_saddle_verdict",
                "track1c_bcont_q24.ctrl_violations",
            ),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q7_s5_summary",
            description="S5 Qwen2.5-3B Table 3D metric cell.",
        ),
        # --- Post-Q5 Conditional Q8 Escalation Ladder (2 macros) ---
        PendingMacroSpec(
            macro_id="WAVE_B_Q8_TIME",
            stage="q8",
            receipt_file="q8/q8_receipt.json",
            json_paths=("wall_seconds",),
            category="timing",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q8_time",
            description="Conditional Q8 escalation ladder wall time (s).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_Q8_ESCALATION_LADDER",
            stage="q8",
            receipt_file="q8/q8_receipt.json",
            json_paths=("triggered", "summary_status"),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q8_ladder",
            description="Conditional Q8 escalation ladder result or SKIPPED status.",
        ),
        # --- Sealed V1 E1 blind64 (2 macros; NEVER unsealed without explicit E1 sign-off) ---
        PendingMacroSpec(
            macro_id="WAVE_B_E1_BLIND64_ALPHA",
            stage="e1",
            receipt_file="e1/blind64_receipt.json",
            json_paths=("primary_em2_minus_b0_delta", "primary_one_sided_lower", "clean_ni_one_sided_lower", "ctrl_k", "ctrl_n"),
            category="abstract_summary",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_e1_blind64",
            description="Sealed V1 blind64 confirmatory summary (Alpha abstract; HOLD_BLIND until signed off).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_E1_BLIND64_PRIMARY",
            stage="e1",
            receipt_file="e1/blind64_receipt.json",
            json_paths=("primary_em2_minus_b0_delta", "primary_one_sided_lower", "clean_ni_one_sided_lower", "ctrl_k", "ctrl_n"),
            category="table_cell",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_e1_blind64",
            description="Sealed V1 blind64 confirmatory cell (Table 2; HOLD_BLIND until signed off).",
        ),
        # --- Conclusion Templates (9 macros) ---
        PendingMacroSpec(
            macro_id="WAVE_B_CONCL_ALPHA_1A",
            stage="q3",
            receipt_file="q3/q3_receipt.json",
            json_paths=("a_s2_wsd512.a_s2_gate.counts", "a_s2_wsd512.a_s2_gate.denominators"),
            category="conclusion_summary",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q3_as2_summary",
            description="Outcome Alpha conclusion Track 1A A-S2 result.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_CONCL_ALPHA_1B",
            stage="q5",
            receipt_file="q5/q5_receipt.json",
            json_paths=("q12_nonzero_margin_k2_inference.contrasts", "control_zero_event_clopper_pearson_1s95"),
            category="conclusion_summary",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_q5_summary",
            description="Outcome Alpha conclusion Track 1B-T pub128 result.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_CONCL_ALPHA_1C",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("confirm128_effective_n", "confirm128_verdict", "paired_logit_contrast.mean_logit_diff"),
            category="conclusion_summary",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_alpha_summary",
            description="Outcome Alpha conclusion Track 1C confirm128 result (post-Q5).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_CONCL_ALPHA_1D",
            stage="q7_1d",
            receipt_file="q7/track1d_receipt.json",
            json_paths=(
                "summary_table.row0_rule_host.heldout64_acc",
                "summary_table.llm_host.heldout64_oracle_acc",
                "controls.total_ctrl_violations",
                "controls.total_ctrl_probes",
            ),
            category="conclusion_summary",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q7_1d_summary",
            description="Outcome Alpha conclusion Track 1D result (post-Q5).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_CONCL_ALPHA_S5",
            stage="q7_s5",
            receipt_file="q7/s5_receipt.json",
            json_paths=(
                "track1a_2seed.mean_l_early_over_l_late",
                "track1c_bcont_q24.sign_saddle_probe.sign_saddle_verdict",
                "track1c_bcont_q24.ctrl_violations",
            ),
            category="conclusion_summary",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q7_s5_summary",
            description="Outcome Alpha conclusion S5 result (post-Q5).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_CONCL_BETA_1AB",
            stage="q3",
            extra_stages=("q5",),
            receipt_file="q3/q3_receipt.json",
            json_paths=("a_s2_wsd512.a_s2_gate.counts", "q12_nonzero_margin_k2_inference.contrasts"),
            category="conclusion_summary",
            is_metric_slot=True,
            required_for_q0_q5=True,
            formatter_name="fmt_concl_beta_1ab",
            description="Outcome Beta conclusion combined Track 1A + Track 1B-T summary.",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_CONCL_BETA_M2",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("arm_metrics.M2_act.strict_k", "arm_metrics.M2_act.n_roots", "arm_metrics.M2_act.sign_delta_mean"),
            category="conclusion_summary",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_m2_summary",
            description="Outcome Beta conclusion M2-act summary (post-Q5).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_CONCL_BETA_HERM16",
            stage="q6",
            receipt_file="q6/waveb_q6_1c_receipt.json",
            json_paths=("herm16_executed", "herm16_summary.strict_k", "herm16_summary.n_roots", "herm16_verdict"),
            category="conclusion_summary",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q6_herm16_summary",
            description="Outcome Beta conclusion Herm16 summary (post-Q5).",
        ),
        PendingMacroSpec(
            macro_id="WAVE_B_CONCL_BETA_S5",
            stage="q7_s5",
            receipt_file="q7/s5_receipt.json",
            json_paths=(
                "track1a_2seed.mean_l_early_over_l_late",
                "track1c_bcont_q24.sign_saddle_probe.sign_saddle_verdict",
                "track1c_bcont_q24.ctrl_violations",
            ),
            category="conclusion_summary",
            is_metric_slot=True,
            required_for_q0_q5=False,
            formatter_name="fmt_q7_s5_summary",
            description="Outcome Beta conclusion S5 summary (post-Q5).",
        ),
    ]
    reg: Dict[str, PendingMacroSpec] = {}
    for spec in specs:
        if spec.macro_id in reg:
            raise AssertionError(f"Duplicate registry macro_id: {spec.macro_id}")
        reg[spec.macro_id] = spec
    return reg


PENDING_MACRO_REGISTRY: Dict[str, PendingMacroSpec] = _build_registry()


def audit_registry_coverage(tex: str) -> Dict[str, Any]:
    """Audit live Pending macro extraction against PENDING_MACRO_REGISTRY."""
    occs = extract_pending_macros(tex)
    unique_ids = sorted({o.macro_id for o in occs})
    reg_ids = sorted(PENDING_MACRO_REGISTRY.keys())
    unmapped = sorted(set(unique_ids) - set(reg_ids))
    unused = sorted(set(reg_ids) - set(unique_ids))
    q0_q5_core_unique = sorted(
        k for k in unique_ids if k in PENDING_MACRO_REGISTRY and PENDING_MACRO_REGISTRY[k].required_for_q0_q5
    )
    post_q5_unique = sorted(
        k for k in unique_ids if k in PENDING_MACRO_REGISTRY and not PENDING_MACRO_REGISTRY[k].required_for_q0_q5
    )
    metric_slot_unique = sorted(
        k for k in unique_ids if k in PENDING_MACRO_REGISTRY and PENDING_MACRO_REGISTRY[k].is_metric_slot
    )
    return {
        "total_occurrences": len(occs),
        "unique_macros": len(unique_ids),
        "metric_slot_unique": len(metric_slot_unique),
        "q0_q5_core_unique": len(q0_q5_core_unique),
        "post_q5_unique": len(post_q5_unique),
        "unmapped_macros": unmapped,
        "unused_registry_keys": unused,
        "unique_ids": unique_ids,
    }


# ---------------------------------------------------------------------------
# Receipt discovery & Dot #59 fail-closed validation
# ---------------------------------------------------------------------------


def _resolve_receipt_path(
    waveb_dir: Optional[Path],
    stage: str,
    explicit_path: Optional[Path] = None,
) -> Optional[Path]:
    if explicit_path is not None:
        if not explicit_path.is_file():
            raise HydrationRefusalError(f"Explicit receipt for stage {stage!r} does not exist: {explicit_path.name}")
        return explicit_path
    if waveb_dir is None:
        return None
    hits: List[Path] = []
    for rel in STAGE_RECEIPT_CANDIDATES.get(stage, ()):
        cand = waveb_dir / rel
        if cand.is_file():
            hits.append(cand)
    if len(hits) > 1:
        shas = {hashlib.sha256(p.read_bytes()).hexdigest() for p in hits}
        if len(shas) > 1:
            names = [p.name for p in hits]
            raise HydrationRefusalError(f"Ambiguous conflicting receipts for stage {stage!r}: {names}")
    return hits[0] if hits else None


def _is_mock_receipt(stage: str, data: Mapping[str, Any]) -> bool:
    if data.get("is_mock") is True:
        return True
    if data.get("synthetic_preview") is True:
        return True
    verdict = str(data.get("verdict", ""))
    if verdict == "PASS_MOCK_DIAGNOSTIC":
        return True
    mode = str(data.get("mode", ""))
    if mode.startswith("mock_"):
        return True
    bt = data.get("backend_tuple")
    if isinstance(bt, Mapping) and bt.get("mock") is True:
        return True
    if stage == "q7_1d":
        host_eval = str(data.get("host_evaluated", ""))
        if host_eval.startswith("MockLLM("):
            return True
    if stage == "q5":
        eval_full = data.get("eval_1bt_pub128_full")
        if isinstance(eval_full, Mapping) and (
            eval_full.get("is_mock") is True or eval_full.get("is_mock_host") is True
        ):
            return True
        hol_host = data.get("hol_frozen_host_eval")
        if isinstance(hol_host, Mapping) and hol_host.get("is_mock_host") is True:
            return True
    return False


def _validate_stage_receipt(
    stage: str,
    data: Mapping[str, Any],
    *,
    allow_synthetic_preview: bool,
    synthetic_stages: List[str],
    qualification_notes: Dict[str, str],
    loaded_receipts: Mapping[str, Mapping[str, Any]],
) -> None:
    is_mock = _is_mock_receipt(stage, data)
    if is_mock:
        if not allow_synthetic_preview:
            raise HydrationRefusalError(
                f"Refusing to hydrate from mock/synthetic receipt for stage {stage!r} "
                f"(pass --allow-synthetic-preview to generate a watermarked preview)."
            )
        if stage not in synthetic_stages:
            synthetic_stages.append(stage)

    if stage == "formal":
        _validate_formal_map(data)
        return

    if stage == "q0":
        verdict = _require_str(data.get("verdict"), "q0.verdict")
        if verdict in ("PASS_SIGN_PROBE_ONLY_NO_ARCHIVED_CKPT", "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT"):
            qualification_notes["q0"] = "diagnostic_sign_probe_only_not_full_qualification"
        elif verdict == "FAIL_INTEGRITY" or verdict == "FAIL_Q0_GATE":
            raise HydrationRefusalError(f"Q0 receipt failed closed: verdict={verdict}")
        else:
            qualification_notes["q0"] = verdict
        return

    if stage == "q1":
        exec_mode = _require_str(data.get("execution_mode_locked"), "q1.execution_mode_locked")
        if exec_mode not in ALLOWED_Q1_EXEC_MODES:
            raise HydrationRefusalError(f"Q1 unknown execution_mode_locked={exec_mode!r}")
        q14 = _require_mapping(data.get("q14_strict_6criterion_cert"), "q1.q14_strict_6criterion_cert")
        if (not is_mock) and q14.get("synthetic_cpu_fp32_only") is True:
            raise HydrationRefusalError(
                "Dot #59 Clause #1: refusing synthetic CPU FP32 Q14 certificate as live L4 BF16 proof"
            )
        if not data.get("passed", False):
            raise HydrationRefusalError(f"Q1 receipt not passed: verdict={data.get('verdict')!r}")
        if exec_mode == "BATCHED_CACHED" and q14.get("passed") is not True:
            raise HydrationRefusalError("Q1 BATCHED_CACHED claimed without q14_strict_6criterion_cert.passed=True")
        _require_mapping(data.get("m14_phase0_parity"), "q1.m14_phase0_parity")
        return

    if stage == "q2":
        if not data.get("passed", False):
            raise HydrationRefusalError(f"Q2 receipt not passed: verdict={data.get('verdict')!r}")
        nf = _require_int(data.get("nonfinite_grad_count"), "q2.nonfinite_grad_count", min_value=0)
        if nf != 0:
            raise HydrationRefusalError(f"Q2 nonfinite_grad_count must be 0, got {nf}")
        if data.get("frozen_weights_immutable") is not True:
            raise HydrationRefusalError("Q2 frozen_weights_immutable must be True")
        byp = _require_mapping(data.get("deceptive_text_bypass"), "q2.deceptive_text_bypass")
        if _require_float(byp.get("max_abs_diff"), "q2.deceptive_text_bypass.max_abs_diff") != 0.0:
            raise HydrationRefusalError("Q2 deceptive_text_bypass.max_abs_diff must be exactly 0.0")
        return

    if stage == "q3":
        if not data.get("passed", False) or data.get("integrity_passed") is not True:
            raise HydrationRefusalError(f"Q3 receipt failed closed: verdict={data.get('verdict')!r}")
        d0r = _require_mapping(data.get("a_d0r_3seed"), "q3.a_d0r_3seed")
        recs = d0r.get("seed_records")
        if not isinstance(recs, list) or len(recs) < 3:
            raise HydrationRefusalError("Dot #59 Clause #2: Q3 a_d0r_3seed.seed_records requires >= 3 seeds")
        seeds = {_require_int(r.get("seed"), "q3.seed_records.seed") for r in recs if isinstance(r, Mapping)}
        if len(seeds) < 3:
            raise HydrationRefusalError("Dot #59 Clause #2: Q3 requires >= 3 distinct A-D0R seeds")
        s2 = _require_mapping(data.get("a_s2_wsd512"), "q3.a_s2_wsd512")
        if s2.get("d0r_weights_migrated") is not False:
            raise HydrationRefusalError("Dot #59 Clause #2: A-D0R -> A-S2 weight migration forbidden")
        if s2.get("zero_d0r_to_s2_leak_verified") is not True:
            raise HydrationRefusalError("Dot #59 Clause #2: zero_d0r_to_s2_leak_verified must be True")
        if (not is_mock) and s2.get("t12_aliased_from_cf64") is True:
            raise HydrationRefusalError("Dot #59 Clause #2: T12 aliased from CF64 refused in live mode")
        if (not is_mock) and s2.get("power_null_hardcoded") is True:
            raise HydrationRefusalError("Dot #59 Clause #2: hardcoded POWER/NULL zeros refused in live mode")
        return

    if stage == "q4":
        if not data.get("passed", False):
            raise HydrationRefusalError(f"Q4 receipt failed closed: verdict={data.get('verdict')!r}")
        winner = _require_str(data.get("winning_codec"), "q4.winning_codec")
        if winner in BANNED_CODECS:
            raise HydrationRefusalError(f"Dot #59 Clause #3: banned winning_codec={winner!r}")
        if data.get("banned_alpha63_verified_disqualified") is not True:
            raise HydrationRefusalError("Q4 must verify alpha63 disqualified")
        arms = _require_mapping(data.get("arm_metrics"), "q4.arm_metrics")
        for cname, am in arms.items():
            if isinstance(am, Mapping) and am.get("a_exact_is_overall_10db_alias") is True and not is_mock:
                raise HydrationRefusalError(
                    f"Dot #59 Clause #3: Q4 codec {cname!r} marks a_exact as overall 10dB alias"
                )
        return

    if stage == "q5":
        if not data.get("passed", False):
            raise HydrationRefusalError(f"Q5 receipt failed closed: verdict={data.get('verdict')!r}")
        codec = _require_str(data.get("codec_name"), "q5.codec_name")
        if codec in BANNED_CODECS:
            raise HydrationRefusalError(f"Dot #59 Clause #3: Q5 banned codec_name={codec!r}")
        if "q4" in loaded_receipts:
            q4_win = _require_str(loaded_receipts["q4"].get("winning_codec"), "q4.winning_codec")
            if codec != q4_win:
                raise HydrationRefusalError(
                    f"Dot #59 Clause #3: cross-codec mismatch Q5 codec={codec!r} != Q4 winning_codec={q4_win!r}"
                )
        if not is_mock:
            lora_sha = _require_str(data.get("strong_host_lora_sha256"), "q5.strong_host_lora_sha256")
            if not HEX_SHA256_RE.fullmatch(lora_sha):
                raise HydrationRefusalError("Dot #59 Clause #3: Q5 live strong_host_lora_sha256 must be 64-hex")
        k2 = _require_mapping(data.get("q12_nonzero_margin_k2_inference"), "q5.q12_nonzero_margin_k2_inference")
        if k2.get("zero_diff_mcnemar_used") is True:
            raise HydrationRefusalError("Zero-difference McNemar prohibited for non-zero margins")
        hol_fam = data.get("q12_hol_mechanism_family")
        if isinstance(hol_fam, Mapping):
            if hol_fam.get("bool_to_p_conversion_used") is True and not is_mock:
                raise HydrationRefusalError(
                    "Dot #59 Clause #4: bool-to-p conversion in HOL Holm family refused in live mode"
                )
            if hol_fam.get("p_value_from_bool") is True and not is_mock:
                raise HydrationRefusalError("Dot #59 Clause #4: p_value_from_bool refused in live mode")
        return

    if stage == "q6":
        if data.get("q12_k_shuffle_inflated") is True:
            raise HydrationRefusalError("Q6 forbids K-shuffle inflation to 2048")
        if _require_int(data.get("confirm128_effective_n"), "q6.confirm128_effective_n", min_value=1) <= 0:
            raise HydrationRefusalError("Q6 confirm128_effective_n must be > 0")
        return

    if stage == "q7_s5":
        arch = _require_mapping(data.get("arch_spec"), "q7_s5.arch_spec")
        if _require_int(arch.get("num_gdn_layers"), "q7_s5.arch_spec.num_gdn_layers", min_value=0) != 0:
            raise HydrationRefusalError("S5 pure-attention control must have num_gdn_layers == 0")
        if not data.get("passed", False):
            raise HydrationRefusalError("Q7 S5 receipt not passed")
        return

    if stage == "q7_1d":
        _require_mapping(data.get("summary_table"), "q7_1d.summary_table")
        _require_mapping(data.get("controls"), "q7_1d.controls")
        return

    if stage == "q8":
        if not isinstance(data.get("triggered"), bool):
            raise HydrationRefusalError("Q8 receipt requires boolean 'triggered'")
        return

    if stage == "e1":
        if not is_mock:
            if data.get("blind64_unsealed_authorized") is not True or data.get("signoff_verified") is not True:
                raise HydrationRefusalError(
                    "E1 blind64 hydration requires blind64_unsealed_authorized=True and signoff_verified=True"
                )
        return


def _validate_formal_map(data: Mapping[str, Any]) -> Dict[str, int]:
    """Validate FORMAL_THEOREM_MAP_V2.json per Dot #59 Clause #6."""
    status = _require_str(data.get("ci_gate_status"), "formal.ci_gate_status")
    if status != "UPGRADED_WITH_CLOUD_CI_RECEIPT":
        raise HydrationRefusalError(
            f"FORMAL_THEOREM_MAP_V2.json ci_gate_status must be UPGRADED_WITH_CLOUD_CI_RECEIPT, got {status!r}"
        )
    acc = _require_mapping(data.get("accounting"), "formal.accounting")
    base_n = _require_int(acc.get("baseline_verified_public_count"), "formal.accounting.baseline_verified_public_count", min_value=1)
    delta_n = _require_int(acc.get("verified_public_declarations_delta"), "formal.accounting.verified_public_declarations_delta", min_value=0)
    total_n = _require_int(acc.get("verified_public_declarations_count"), "formal.accounting.verified_public_declarations_count", min_value=1)
    pending_n = _require_int(acc.get("pending_public_declarations_count"), "formal.accounting.pending_public_declarations_count", min_value=0)
    hw_excl = _require_int(
        acc.get("hardware_assumptions_count_excluded_from_lean_total"),
        "formal.accounting.hardware_assumptions_count_excluded_from_lean_total",
        min_value=0,
    )
    by_kind = _require_mapping(acc.get("verified_public_by_kind"), "formal.accounting.verified_public_by_kind")
    n_thm = _require_int(by_kind.get("theorem"), "formal.accounting.verified_public_by_kind.theorem", min_value=0)
    n_lem = _require_int(by_kind.get("lemma"), "formal.accounting.verified_public_by_kind.lemma", min_value=0)
    n_prop = _require_int(by_kind.get("proposition"), "formal.accounting.verified_public_by_kind.proposition", min_value=0)
    n_hw_in = _require_int(by_kind.get("hardware_assumption"), "formal.accounting.verified_public_by_kind.hardware_assumption", min_value=0)

    if pending_n != 0:
        raise HydrationRefusalError(f"FORMAL_THEOREM_MAP_V2.json still has pending_public_declarations_count={pending_n}")
    if base_n + delta_n != total_n:
        raise HydrationRefusalError(f"Formal arithmetic mismatch: {base_n} + {delta_n} != {total_n}")
    if n_thm + n_lem + n_prop != total_n or n_hw_in != 0:
        raise HydrationRefusalError(
            f"Formal role-split mismatch: {n_thm}/{n_lem}/{n_prop} (hw_in={n_hw_in}) vs total={total_n}"
        )
    if (base_n, delta_n, total_n, n_thm, n_lem, n_prop, hw_excl) != (177, 16, 193, 190, 1, 2, 6):
        raise HydrationRefusalError(
            f"Dot #59 Clause #6 count mismatch: got ({base_n}+{delta_n}={total_n}, split={n_thm}/{n_lem}/{n_prop}, hw_excl={hw_excl}); "
            "expected (177+16=193, split=190/1/2, hw_excl=6)"
        )
    flagship = _require_int(
        acc.get("stage22_unwrap_paper_a_flagship_theorem_count"),
        "formal.accounting.stage22_unwrap_paper_a_flagship_theorem_count",
        min_value=0,
    )
    hw_app = _require_int(
        acc.get("stage22_unwrap_hardware_appendix_count"),
        "formal.accounting.stage22_unwrap_hardware_appendix_count",
        min_value=0,
    )
    dem_prop = _require_int(
        acc.get("stage22_unwrap_demoted_proposition_count"),
        "formal.accounting.stage22_unwrap_demoted_proposition_count",
        min_value=0,
    )
    if flagship + hw_app + dem_prop != delta_n:
        raise HydrationRefusalError(
            f"Additive module split mismatch: {flagship}+{hw_app}+{dem_prop} != {delta_n}"
        )
    # Optional CRT noisy-hypothesis separation check
    crt = data.get("crt_256_255_policy_split")
    if isinstance(crt, Mapping):
        noisy = crt.get("noisy_reliability_hypothesis")
        if isinstance(noisy, Mapping):
            noisy_status = str(noisy.get("ci_status", ""))
            if noisy_status != "NOT_FORMALIZED_EMPIRICAL_NOISY_HYPOTHESIS":
                raise HydrationRefusalError(
                    f"CRT(256,255) noisy hypothesis must remain empirical, got {noisy_status!r}"
                )
    return {
        "base": base_n,
        "delta": delta_n,
        "total": total_n,
        "theorem": n_thm,
        "lemma": n_lem,
        "proposition": n_prop,
        "hw_excluded": hw_excl,
    }


def format_lean_cfo_unwrap_summary(formal_map: Mapping[str, Any]) -> str:
    """Format Dot #59 Clause #6 Lean count cleanly without forbidden claims."""
    c = _validate_formal_map(formal_map)
    return (
        f"verified in cloud CI ({c['base']}+{c['delta']}={c['total']} public declarations; "
        f"role split {c['theorem']}/{c['lemma']}/{c['proposition']}: "
        f"{c['theorem']} theorem, {c['lemma']} lemma, {c['proposition']} demoted propositions; "
        f"additive module 14+1+1; {c['hw_excluded']} hardware assumptions excluded)"
    )


# ---------------------------------------------------------------------------
# Per-macro deterministic formatters
# ---------------------------------------------------------------------------


def _extract_q3_as2_counts(q3: Mapping[str, Any]) -> Dict[str, int]:
    s2 = _require_mapping(q3.get("a_s2_wsd512"), "q3.a_s2_wsd512")
    gate = _require_mapping(s2.get("a_s2_gate"), "q3.a_s2_wsd512.a_s2_gate")
    denoms = _require_mapping(gate.get("denominators"), "q3.a_s2_wsd512.a_s2_gate.denominators")
    counts_src: Mapping[str, Any]
    if isinstance(gate.get("counts"), Mapping):
        counts_src = gate["counts"]
    elif isinstance(s2.get("a_s2_eval_summary"), Mapping):
        counts_src = s2["a_s2_eval_summary"]
    else:
        raise HydrationRefusalError(
            "Missing explicit A-S2 counts in q3.a_s2_wsd512.a_s2_gate.counts (refusing to infer from booleans)"
        )
    b2_n = _require_int(denoms.get("b2_n"), "q3.a_s2_gate.denominators.b2_n", min_value=1)
    nd_n = _require_int(denoms.get("nondeg64_n"), "q3.a_s2_gate.denominators.nondeg64_n", min_value=1)
    t12_n = _require_int(denoms.get("t12_n"), "q3.a_s2_gate.denominators.t12_n", min_value=1)
    cf64_n = _require_int(denoms.get("cf64_n", b2_n), "q3.a_s2_gate.denominators.cf64_n", min_value=1)
    power_n = _require_int(denoms.get("power_68_n", b2_n), "q3.a_s2_gate.denominators.power_68_n", min_value=1)
    null_n = _require_int(denoms.get("null_68_n", b2_n), "q3.a_s2_gate.denominators.null_68_n", min_value=1)
    return {
        "b2_k": _require_int(counts_src.get("b2_comp_strict"), "q3.a_s2.counts.b2_comp_strict", min_value=0),
        "b2_n": b2_n,
        "cf64_k": _require_int(counts_src.get("cf64_strict"), "q3.a_s2.counts.cf64_strict", min_value=0),
        "cf64_n": cf64_n,
        "nd64_k": _require_int(counts_src.get("nondeg64_strict"), "q3.a_s2.counts.nondeg64_strict", min_value=0),
        "nd64_n": nd_n,
        "t12_k": _require_int(counts_src.get("t12_strict"), "q3.a_s2.counts.t12_strict", min_value=0),
        "t12_n": t12_n,
        "power_k": _require_int(counts_src.get("power_68_count"), "q3.a_s2.counts.power_68_count", min_value=0),
        "power_n": power_n,
        "null_k": _require_int(counts_src.get("null_68_count"), "q3.a_s2.counts.null_68_count", min_value=0),
        "null_n": null_n,
    }


def _extract_q5_contrast_stats(q5: Mapping[str, Any], contrast_key: str) -> Dict[str, Any]:
    k2 = _require_mapping(q5.get("q12_nonzero_margin_k2_inference"), "q5.q12_nonzero_margin_k2_inference")
    method = _require_str(k2.get("primary_inference_method"), "q5.q12.primary_inference_method")
    contrasts = _require_mapping(k2.get("contrasts"), "q5.q12.contrasts")
    c_obj = _require_mapping(contrasts.get(contrast_key), f"q5.q12.contrasts.{contrast_key}")
    methods = _require_mapping(c_obj.get("methods"), f"q5.q12.contrasts.{contrast_key}.methods")
    m_obj = _require_mapping(methods.get(method), f"q5.q12.contrasts.{contrast_key}.methods.{method}")
    return {
        "method": method,
        "margin": _require_float(c_obj.get("margin"), f"{contrast_key}.margin"),
        "delta_hat": _require_float(m_obj.get("delta_hat"), f"{contrast_key}.delta_hat"),
        "one_sided_lower": _require_float(m_obj.get("one_sided_lower"), f"{contrast_key}.one_sided_lower"),
        "p_value": _require_float(m_obj.get("p_value"), f"{contrast_key}.p_value"),
    }


def _fmt_prose_pattern_ref(_: Mapping[str, Mapping[str, Any]]) -> str:
    return f"{BS}texttt{{WAVE{BS}_B{BS}_*}}"


def _fmt_lean_cfo_unwrap(rec: Mapping[str, Mapping[str, Any]]) -> str:
    return format_lean_cfo_unwrap_summary(rec["formal"])


def _fmt_q1_colon209_ssys(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q1 = rec["q1"]
    node = _require_mapping(
        _get_nested(q1, "optimization_telemetry.prefix_cache_bench.colon209_ssys"),
        "q1.prefix_cache_bench.colon209_ssys",
    )
    ms = fmt_float(node.get("wall_ms"), "colon209_ssys.wall_ms")
    sp = fmt_float(node.get("speedup_vs_alpha63"), "colon209_ssys.speedup_vs_alpha63")
    return f"{ms} ms/page ({sp}x vs uncached alpha63)"


def _fmt_q1_dense155_ssys(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q1 = rec["q1"]
    node = _require_mapping(
        _get_nested(q1, "optimization_telemetry.prefix_cache_bench.dense155_ssys"),
        "q1.prefix_cache_bench.dense155_ssys",
    )
    ms = fmt_float(node.get("wall_ms"), "dense155_ssys.wall_ms")
    sp = fmt_float(node.get("speedup_vs_base352"), "dense155_ssys.speedup_vs_base352")
    return f"{ms} ms/page ({sp}x vs base352)"


def _fmt_q1_batch_parity(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q1 = rec["q1"]
    mode = _require_str(q1.get("execution_mode_locked"), "q1.execution_mode_locked")
    m14 = _require_mapping(q1.get("m14_phase0_parity"), "q1.m14_phase0_parity")
    fp32 = _require_mapping(m14.get("fp32_parity"), "q1.m14.fp32_parity")
    bf16 = _require_mapping(m14.get("bf16_parity"), "q1.m14.bf16_parity")
    q14 = _require_mapping(q1.get("q14_strict_6criterion_cert"), "q1.q14_strict_6criterion_cert")
    return (
        f"{_tex_code(mode, 'q1.mode')}; FP32 {fmt_float(fp32.get('max_abs_dlogit'), 'fp32.dlogit')} "
        f"(cos {fmt_float(fp32.get('cosine_sim'), 'fp32.cos')}); "
        f"BF16 {fmt_float(bf16.get('max_abs_diff'), 'bf16.dlogit')}, "
        f"flips {fmt_ratio(bf16.get('argmax_flips'), bf16.get('n_probes'), 'bf16.flips')}; "
        f"Q14={_tex_code('PASS' if q14.get('passed') else 'FALLBACK', 'q14.status')}"
    )


def _fmt_q1_1c_step_s(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q1 = rec["q1"]
    node = _require_mapping(
        _get_nested(q1, "m14_phase0_parity.stage22c_step_bench"),
        "q1.m14_phase0_parity.stage22c_step_bench",
    )
    ser = fmt_float(node.get("serial_step_s"), "stage22c.serial_step_s")
    par = fmt_float(node.get("pair_bwd_step_s"), "stage22c.pair_bwd_step_s")
    return f"serial {ser} s/step; pair-bwd {par} s/step"


def _fmt_q1_p0act_vram(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q1 = rec["q1"]
    vb = _require_mapping(_get_nested(q1, "m14_phase0_parity.vram_budget"), "q1.vram_budget")
    aq = _require_mapping(_get_nested(q1, "m14_phase0_parity.active_qproj_info"), "q1.active_qproj_info")
    peak = fmt_float(vb.get("device_peak_gib"), "vram.device_peak_gib")
    proj = fmt_float(vb.get("projected_l4_lru32_fork4_gib"), "vram.projected_gib")
    sav = fmt_float(aq.get("saved_weight_plus_adam_mib"), "active_qproj.saved_mib")
    return f"peak {peak} GiB (proj {proj} GiB); saved {sav} MiB"


def _fmt_q1_conv1d_status(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q1 = rec["q1"]
    cp = _require_mapping(_get_nested(q1, "m14_phase0_parity.causal_conv1d_probe"), "q1.conv1d_probe")
    bc = _tex_code(_require_str(cp.get("backend_choice"), "conv1d.backend_choice"), "conv1d.backend_choice")
    st = sanitize_latex_text(_require_str(cp.get("status"), "conv1d.status"), "conv1d.status")
    el = fmt_float(cp.get("build_elapsed_s"), "conv1d.build_elapsed_s")
    return f"{bc} ({st}, {el} s)"


def _fmt_q1_checksum_ms(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q1 = rec["q1"]
    cb = _require_mapping(_get_nested(q1, "m14_phase0_parity.checksum_benchmark"), "q1.checksum_benchmark")
    sha_ms = fmt_float(cb.get("cpu_sha256_ms_per_sample"), "checksum.sha_ms")
    sm_ms = fmt_float(cb.get("splitmix128_ms_per_sample"), "checksum.sm_ms")
    proj_s = fmt_float(cb.get("projected_cpu_sha256_1bt_s"), "checksum.proj_s")
    sel = _tex_code(_require_str(cb.get("selected_inner_loop_digest"), "checksum.selected"), "checksum.selected")
    return f"SHA {sha_ms} ms, SM128 {sm_ms} ms (1B-T {proj_s} s); {sel}"


def _fmt_q2_time(rec: Mapping[str, Mapping[str, Any]]) -> str:
    return f"{fmt_float(rec['q2'].get('wall_seconds'), 'q2.wall_seconds')} s"


def _fmt_q2_b4_base352_s(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q2 = rec["q2"]
    s = fmt_float(q2.get("wall_seconds"), "q2.wall_seconds")
    bs = _require_int(q2.get("micro_batch_size_used"), "q2.micro_batch_size_used", min_value=1)
    steps = _require_int(q2.get("steps_run"), "q2.steps_run", min_value=1)
    return f"{s} s (B={bs}, {steps} steps)"


def _fmt_q2_anchor(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q2 = rec["q2"]
    steps = _require_int(q2.get("steps_run"), "q2.steps_run", min_value=1)
    bs = _require_int(q2.get("micro_batch_size_used"), "q2.micro_batch_size_used", min_value=1)
    l0 = fmt_float(q2.get("loss_first"), "q2.loss_first")
    l1 = fmt_float(q2.get("loss_last"), "q2.loss_last")
    byp = fmt_float(_get_nested(q2, "deceptive_text_bypass.max_abs_diff"), "q2.bypass")
    vd = _tex_code(_require_str(q2.get("verdict"), "q2.verdict"), "q2.verdict")
    return f"B={bs}, {steps} steps, loss {l0} to {l1}, bypass {byp} ({vd})"


def _fmt_q3_as1_time(rec: Mapping[str, Mapping[str, Any]]) -> str:
    return f"{fmt_float(_get_nested(rec['q3'], 'a_s1_v2_receipt_summary.wall_seconds'), 'q3.as1.wall_seconds')} s"


def _fmt_q3_as1_metrics(rec: Mapping[str, Mapping[str, Any]]) -> str:
    inter = _require_mapping(
        _get_nested(rec["q3"], "a_s1_v2_receipt_summary.strict_6_intersection"),
        "q3.as1.strict_6_intersection",
    )
    met = _require_mapping(inter.get("metrics"), "q3.as1.metrics")
    strict = fmt_ratio(met.get("strict_k"), met.get("strict_n"), "q3.as1.strict")
    drop = fmt_signed(met.get("signal_causal_drop"), "q3.as1.drop")
    dlog = fmt_signed(met.get("gold_logit_delta"), "q3.as1.gold_logit_delta")
    same = fmt_float(met.get("same_pred"), "q3.as1.same_pred")
    phase = fmt_ratio(met.get("phase_k"), met.get("phase_n"), "q3.as1.phase")
    tail = fmt_float(met.get("tail16_single_ans"), "q3.as1.tail16_single_ans")
    vd = _tex_code(_require_str(inter.get("verdict"), "q3.as1.verdict"), "q3.as1.verdict")
    return f"strict {strict}, drop {drop}, dlogit {dlog}, same {same}, PHASE {phase}, tail {tail} ({vd})"


def _fmt_q3_d0r_time(rec: Mapping[str, Mapping[str, Any]]) -> str:
    return f"{fmt_float(_get_nested(rec['q3'], 'a_d0r_3seed.wall_seconds'), 'q3.d0r.wall_seconds')} s"


def _fmt_q3_ad0r_3seed(rec: Mapping[str, Mapping[str, Any]]) -> str:
    d0r = _require_mapping(rec["q3"].get("a_d0r_3seed"), "q3.a_d0r_3seed")
    gate = _require_mapping(d0r.get("gate"), "q3.a_d0r_3seed.gate")
    recs = d0r.get("seed_records")
    assert isinstance(recs, list) and len(recs) >= 3
    pooled_raw = _require_str(gate.get("pooled_b2_comp"), "q3.d0r.pooled_b2_comp")
    min_k = _require_int(gate.get("min_seed_b2_comp"), "q3.d0r.min_seed_b2_comp", min_value=0)
    per_seed_vals = [
        f"s{_require_int(r.get('seed'), 'seed')}:{_require_int(r.get('b2_comp_strict_roots'), 'b2')}/16"
        for r in recs[:3]
    ]
    b_t1_min = min(_require_float(r.get("b_given_gold_a_T1"), "b_T1") for r in recs)
    b_t2_min = min(_require_float(r.get("b_given_gold_a_T2"), "b_T2") for r in recs)
    b_t12_min = min(_require_float(r.get("b_given_gold_a_T12"), "b_T12") for r in recs)
    return (
        f"sum {sanitize_latex_text(pooled_raw, 'q3.d0r.pooled')}, min {min_k}/16 "
        f"({', '.join(per_seed_vals)}); "
        f"min B$|$gold A: T1 {fmt_float(b_t1_min, 'b_T1')}, T2 {fmt_float(b_t2_min, 'b_T2')}, T12 {fmt_float(b_t12_min, 'b_T12')}"
    )


def _fmt_q3_as2_time(rec: Mapping[str, Mapping[str, Any]]) -> str:
    return f"{fmt_float(_get_nested(rec['q3'], 'a_s2_wsd512.wall_seconds'), 'q3.as2.wall_seconds')} s"


def _fmt_q3_as2_table(rec: Mapping[str, Mapping[str, Any]]) -> str:
    c = _extract_q3_as2_counts(rec["q3"])
    gate = _require_mapping(_get_nested(rec["q3"], "a_s2_wsd512.a_s2_gate"), "q3.as2.gate")
    st = _tex_code("PASS" if gate.get("passed") else "FAIL", "q3.as2.status")
    return (
        f"B2 {fmt_ratio(c['b2_k'], c['b2_n'], 'b2')}, "
        f"CF64 {fmt_ratio(c['cf64_k'], c['cf64_n'], 'cf64')}, "
        f"ND64 {fmt_ratio(c['nd64_k'], c['nd64_n'], 'nd64')}, "
        f"T12 {fmt_ratio(c['t12_k'], c['t12_n'], 't12')}, "
        f"PWR {fmt_ratio(c['power_k'], c['power_n'], 'pwr')}, "
        f"NULL {fmt_ratio(c['null_k'], c['null_n'], 'null')} ({st})"
    )


def _fmt_q3_as2_summary(rec: Mapping[str, Mapping[str, Any]]) -> str:
    c = _extract_q3_as2_counts(rec["q3"])
    return (
        f"B2 {c['b2_k']}/{c['b2_n']}, CF64 {c['cf64_k']}/{c['cf64_n']}, "
        f"ND64 {c['nd64_k']}/{c['nd64_n']}, T12 {c['t12_k']}/{c['t12_n']}, "
        f"POWER/NULL {c['power_k']}/{c['power_n']} and {c['null_k']}/{c['null_n']}"
    )


def _fmt_q4_codec_t(rec: Mapping[str, Mapping[str, Any]]) -> str:
    return f"{fmt_float(rec['q4'].get('wall_seconds'), 'q4.wall_seconds')} s"


def _fmt_q4_codec_matrix(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q4 = rec["q4"]
    winner = _require_str(q4.get("winning_codec"), "q4.winning_codec")
    arms = _require_mapping(q4.get("arm_metrics"), "q4.arm_metrics")
    short = {
        "base352": "352",
        "dense_signed_no_delim_155": "155",
        "arrow_colon_209": "209",
    }
    parts: List[str] = []
    for cname in ("base352", "dense_signed_no_delim_155", "arrow_colon_209"):
        if cname not in arms:
            raise HydrationRefusalError(f"Q4 arm_metrics missing codec {cname!r}")
        am = _require_mapping(arms[cname], f"q4.arm_metrics.{cname}")
        hits = _require_mapping(am.get("t_oracle_hits_by_snr"), f"q4.{cname}.t_oracle_hits_by_snr")
        dg = _require_mapping(am.get("dual_t_oracle_gate"), f"q4.{cname}.dual_t_oracle_gate")
        n_or = _require_int(dg.get("n_roots", 64), f"q4.{cname}.n_roots", min_value=1)
        vals = [fmt_ratio(hits.get(s), n_or, f"q4.{cname}.{s}") for s in ("0dB", "5dB", "10dB", "20dB")]
        parts.append(f"{short[cname]}: {'/'.join(v.split('/')[0] for v in vals)} (of {n_or})")
    return f"{'; '.join(parts)}; win {_tex_code(winner, 'q4.winner')}"


def _fmt_q4_suf_t(rec: Mapping[str, Mapping[str, Any]]) -> str:
    return f"{fmt_float(_get_nested(rec['q4'], 'alias_bpe_audit_canon_v1.wall_seconds'), 'q4.suf.wall_seconds')} s"


def _fmt_q4_suffix_canon(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q4 = rec["q4"]
    c1 = _require_mapping(q4.get("alias_bpe_audit_canon_v1"), "q4.alias_bpe_audit_canon_v1")
    v1 = _require_mapping(q4.get("alias_bpe_audit_v1"), "q4.alias_bpe_audit_v1")
    tot = _require_int(c1.get("total_pairs"), "q4.canon.total_pairs", min_value=1)
    m_v1 = _require_int(v1.get("mismatch_count"), "q4.v1.mismatch_count", min_value=0)
    m_c1 = _require_int(c1.get("mismatch_count"), "q4.canon.mismatch_count", min_value=0)
    st = _tex_code("PASS" if c1.get("passed") else "FAIL", "q4.canon.status")
    return f"mismatches {m_v1}/{tot} to {m_c1}/{tot} ({st})"


def _fmt_q4_nocache_s(rec: Mapping[str, Mapping[str, Any]]) -> str:
    nc = _require_mapping(rec["q4"].get("nocache_bench"), "q4.nocache_bench")
    return (
        f"dense155 {fmt_float(nc.get('dense155_s'), 'q4.nocache.dense155_s')} s; "
        f"colon209 {fmt_float(nc.get('colon209_s'), 'q4.nocache.colon209_s')} s"
    )


def _fmt_q5_toracle(rec: Mapping[str, Mapping[str, Any]]) -> str:
    node = _require_mapping(
        _get_nested(rec["q5"], "eval_1bt_pub128_full.t_oracle_by_snr"),
        "q5.eval_1bt_pub128_full.t_oracle_by_snr",
    )
    parts: List[str] = []
    for snr in ("0dB", "5dB", "10dB"):
        s_obj = _require_mapping(node.get(snr), f"q5.t_oracle_by_snr.{snr}")
        parts.append(f"{snr}: {fmt_float(s_obj.get('host_acc'), f'tor.{snr}.host')}")
    return ", ".join(parts)


def _fmt_q5_primary_deg(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q5 = rec["q5"]
    fe = _require_mapping(
        _get_nested(q5, "eval_1bt_pub128_full.degraded.panels.B2_NONDEG64.frontends"),
        "q5.degraded.B2_NONDEG64.frontends",
    )
    em2 = _require_mapping(fe.get("T_EM2"), "q5.T_EM2")
    b0 = _require_mapping(fe.get("T_B0_PHYS"), "q5.T_B0_PHYS")
    st = _extract_q5_contrast_stats(q5, "B2_NONDEG64_g4_5dB_EM2_minus_B0")
    return (
        f"EM2 {fmt_float(em2.get('root_strict_acc'), 'em2.acc')} vs "
        f"B0 {fmt_float(b0.get('root_strict_acc'), 'b0.acc')}, "
        f"diff {fmt_signed(st['delta_hat'], 'deg.diff')}, "
        f"1s LB {fmt_signed(st['one_sided_lower'], 'deg.lb')}, "
        f"p={fmt_float(st['p_value'], 'deg.p')}"
    )


def _fmt_q5_clean_ni(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q5 = rec["q5"]
    st = _extract_q5_contrast_stats(q5, "B2_NONDEG64_g0_10dB_NI_EM2_minus_B0")
    iut_ok = _get_nested(q5, "q12_nonzero_margin_k2_inference.decision_frameworks.iut_simultaneous.all_components_pass")
    if not isinstance(iut_ok, bool):
        raise HydrationRefusalError("q5.iut_simultaneous.all_components_pass must be boolean")
    return (
        f"diff {fmt_signed(st['delta_hat'], 'cln.diff')}, "
        f"1s LB {fmt_signed(st['one_sided_lower'], 'cln.lb')}, "
        f"p={fmt_float(st['p_value'], 'cln.p')} "
        f"(IUT {_tex_code('PASS' if iut_ok else 'HOLD', 'q5.iut')})"
    )


def _fmt_q5_diag_arms(rec: Mapping[str, Mapping[str, Any]]) -> str:
    fe = _require_mapping(
        _get_nested(rec["q5"], "eval_1bt_pub128_full.degraded.panels.B2_NONDEG64.frontends"),
        "q5.degraded.B2_NONDEG64.frontends",
    )
    labels = (
        ("T_EDGE", "EDGE"),
        ("T_SINGER", "SINGER"),
        ("T_RAW_F", "RAW-F"),
        ("T_B0_PHYS_CAL", "B0-CAL"),
    )
    parts: List[str] = []
    for key, lbl in labels:
        obj = _require_mapping(fe.get(key), f"q5.diag.{key}")
        parts.append(f"{lbl} {fmt_float(obj.get('root_strict_acc'), f'q5.{key}.acc')}")
    return ", ".join(parts)


def _fmt_q5_ctrl_stress(rec: Mapping[str, Mapping[str, Any]]) -> str:
    cp = _require_mapping(
        rec["q5"].get("control_zero_event_clopper_pearson_1s95"),
        "q5.control_zero_event_clopper_pearson_1s95",
    )
    ratio = fmt_ratio(cp.get("k"), cp.get("n"), "q5.ctrl_cp")
    ub = fmt_pct_from_frac(cp.get("one_sided_upper"), "q5.ctrl_cp.one_sided_upper")
    return f"{ratio} (1s-95{BS}% UB {ub})"


def _fmt_q5_hol_a(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q5 = rec["q5"]
    hol_fh = q5.get("hol_frozen_host_eval")
    if isinstance(hol_fh, Mapping) and isinstance(hol_fh.get("subpanel_a"), Mapping):
        a_wrap = hol_fh["subpanel_a"]
        host = a_wrap.get("frozen_host_free_run_eval")
        fix = a_wrap.get("frontend_synthetic_fixture_audit")
        if isinstance(host, Mapping) and host.get("evaluated_on_host") is True:
            n_val = host.get("n_roots_evaluated") if "n_roots_evaluated" in host else host.get("evaluated_n_roots")
            n = _require_int(n_val, "q5.hol_a.frozen_host.n_roots_evaluated", min_value=1)
            em2 = _require_int(host.get("em2_host_strict_pass"), "q5.hol_a.em2_host_strict_pass", min_value=0)
            b0 = _require_int(host.get("b0_host_strict_pass"), "q5.hol_a.b0_host_strict_pass", min_value=0)
            edge = _require_int(host.get("edge_host_strict_pass"), "q5.hol_a.edge_host_strict_pass", min_value=0)
            if "em2_host_strict_acc" in host and "edge_host_strict_acc" in host:
                delta = _require_float(host.get("em2_host_strict_acc"), "q5.hol_a.em2_host_strict_acc") - _require_float(
                    host.get("edge_host_strict_acc"), "q5.hol_a.edge_host_strict_acc"
                )
            else:
                delta = float(em2 - edge) / float(n)
            return (
                f"EM2 {fmt_ratio(em2, n, 'hol_a.em2')}, "
                f"B0 {fmt_ratio(b0, n, 'hol_a.b0')}, "
                f"EDGE {fmt_ratio(edge, n, 'hol_a.edge')}, "
                f"delta {fmt_signed(delta, 'hol_a.delta')}"
            )
        if isinstance(fix, Mapping):
            n = _require_int(fix.get("n_roots"), "q5.hol_a.n_roots", min_value=1)
            return (
                f"EM2 {fmt_ratio(fix.get('t_em2_z4_correct'), n, 'hol_a.em2')}, "
                f"SINGER {fmt_ratio(fix.get('t_singer_z4_correct'), n, 'hol_a.singer')}, "
                f"EDGE {fmt_ratio(fix.get('t_edge_z4_correct'), n, 'hol_a.edge')}, "
                f"delta {fmt_signed(fix.get('delta_em2_minus_edge_acc'), 'hol_a.delta')} [synth-fixture]"
            )
        raise HydrationRefusalError("q5.hol_frozen_host_eval.subpanel_a missing frozen_host_free_run_eval")
    a = _require_mapping(_get_nested(q5, "hol_1bt_suite_a_to_d.subpanel_a"), "q5.hol_a")
    n = _require_int(a.get("n_roots"), "q5.hol_a.n_roots", min_value=1)
    tag = " [synth-fixture]" if a.get("evaluation_kind") == "synthetic_fixture" else ""
    return (
        f"EM2 {fmt_ratio(a.get('t_em2_z4_correct'), n, 'hol_a.em2')}, "
        f"SINGER {fmt_ratio(a.get('t_singer_z4_correct'), n, 'hol_a.singer')}, "
        f"EDGE {fmt_ratio(a.get('t_edge_z4_correct'), n, 'hol_a.edge')}, "
        f"delta {fmt_signed(a.get('delta_em2_minus_edge_acc'), 'hol_a.delta')}{tag}"
    )


def _fmt_q5_hol_b(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q5 = rec["q5"]
    hol_fh = q5.get("hol_frozen_host_eval")
    if isinstance(hol_fh, Mapping) and isinstance(hol_fh.get("subpanel_b"), Mapping):
        b_wrap = hol_fh["subpanel_b"]
        host = b_wrap.get("frozen_host_free_run_eval")
        fix = b_wrap.get("frontend_synthetic_fixture_audit")
        if isinstance(host, Mapping) and host.get("evaluated_on_host") is True:
            pa = host.get("per_angle")
            n_ang = len(pa) if isinstance(pa, (list, dict)) else 0
            if n_ang == 0:
                raise HydrationRefusalError("q5.hol_b.per_angle must be non-empty")
            passed_raw = host["passed"] if "passed" in host else (fix.get("passed") if isinstance(fix, Mapping) else hol_fh.get("passed"))
            st = _tex_code("PASS" if passed_raw is True else "FAIL", "q5.hol_b.status")
            return f"{n_ang} angles checked ({st})"
        if isinstance(fix, Mapping):
            pa = fix.get("per_angle")
            n_ang = len(pa) if isinstance(pa, (list, dict)) else 0
            if n_ang == 0:
                raise HydrationRefusalError("q5.hol_b.per_angle must be non-empty")
            st = _tex_code("PASS" if fix.get("passed") else "FAIL", "q5.hol_b.status")
            return f"{n_ang} angles checked ({st}) [synth-fixture]"
        raise HydrationRefusalError("q5.hol_frozen_host_eval.subpanel_b missing frozen_host_free_run_eval")
    b = _require_mapping(_get_nested(q5, "hol_1bt_suite_a_to_d.subpanel_b"), "q5.hol_b")
    pa = b.get("per_angle")
    n_ang = len(pa) if isinstance(pa, (list, dict)) else 0
    if n_ang == 0:
        raise HydrationRefusalError("q5.hol_b.per_angle must be non-empty")
    tag = " [synth-fixture]" if b.get("evaluation_kind") == "synthetic_fixture" else ""
    st = _tex_code("PASS" if b.get("passed") else "FAIL", "q5.hol_b.status")
    return f"{n_ang} angles checked ({st}){tag}"


def _fmt_q5_hol_c(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q5 = rec["q5"]
    hol_fh = q5.get("hol_frozen_host_eval")
    if isinstance(hol_fh, Mapping) and isinstance(hol_fh.get("subpanel_c"), Mapping):
        c_wrap = hol_fh["subpanel_c"]
        c = c_wrap.get("frontend_synthetic_fixture_audit") if isinstance(c_wrap.get("frontend_synthetic_fixture_audit"), Mapping) else c_wrap
        n = _require_int(c.get("n_roots"), "q5.hol_c.n_roots", min_value=1)
        rd = fmt_float(c.get("exact_curved_pos_neg_max_tri_radial_diff"), "hol_c.radial_diff")
        p_pos = fmt_signed(c.get("q127_noiseless_curved_pos_phi012_rad"), "hol_c.phi_pos")
        p_neg = fmt_signed(c.get("q127_noiseless_curved_neg_phi012_rad"), "hol_c.phi_neg")
        is_synth = (
            c.get("evaluation_kind") == "synthetic_fixture"
            or c.get("is_host_evidence") is False
            or c_wrap.get("evaluation_scope") == "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE"
        )
        tag = " [synth-fixture]" if is_synth else ""
        return f"n={n}, rad diff {rd}, phi {p_pos}/{p_neg} rad{tag}"
    c = _require_mapping(_get_nested(q5, "hol_1bt_suite_a_to_d.subpanel_c"), "q5.hol_c")
    n = _require_int(c.get("n_roots"), "q5.hol_c.n_roots", min_value=1)
    rd = fmt_float(c.get("exact_curved_pos_neg_max_tri_radial_diff"), "hol_c.radial_diff")
    p_pos = fmt_signed(c.get("q127_noiseless_curved_pos_phi012_rad"), "hol_c.phi_pos")
    p_neg = fmt_signed(c.get("q127_noiseless_curved_neg_phi012_rad"), "hol_c.phi_neg")
    tag = " [synth-fixture]" if c.get("evaluation_kind") == "synthetic_fixture" else ""
    return f"n={n}, rad diff {rd}, phi {p_pos}/{p_neg} rad{tag}"


def _fmt_q5_hol_d(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q5 = rec["q5"]
    hol_fh = q5.get("hol_frozen_host_eval")
    if isinstance(hol_fh, Mapping) and isinstance(hol_fh.get("subpanel_d"), Mapping):
        d_wrap = hol_fh["subpanel_d"]
        host = d_wrap.get("frozen_host_free_run_eval")
        fix = d_wrap.get("frontend_synthetic_fixture_audit") if isinstance(d_wrap.get("frontend_synthetic_fixture_audit"), Mapping) else d_wrap
        n = _require_int(fix.get("n_roots_per_attack"), "q5.hol_d.n_roots_per_attack", min_value=1)
        nyq_host = host.get("nyquist_1p15pi_host_check") if isinstance(host, Mapping) else None
        if isinstance(nyq_host, Mapping) and host.get("evaluated_on_host") is True:
            n_nyq = _require_int(nyq_host.get("n_roots_evaluated"), "q5.hol_d.nyq_host.n_roots_evaluated", min_value=1)
            nyq = fmt_ratio(nyq_host.get("glrt_edge01_rejected_count"), n_nyq, "hol_d.nyq_host")
            tag = " [host-nyq, synth-witness]"
        else:
            nyq = fmt_ratio(_get_nested(fix, "nyquist_1p15pi.rejected_by_glrt_gate"), n, "hol_d.nyq")
            is_synth = fix.get("evaluation_kind") == "synthetic_fixture" or fix.get("is_host_evidence") is False
            tag = " [synth-fixture]" if is_synth else ""
        wh = fmt_ratio(_get_nested(fix, "witness_h_period128.rejected_with_template"), n, "hol_d.wh")
        wc = fmt_ratio(_get_nested(fix, "witness_c_interferer_20dB.rejected_by_glrt_sec_peak"), n, "hol_d.wc")
        return f"Nyq {nyq}, Wit-H {wh}, Wit-C {wc}{tag}"
    d = _require_mapping(_get_nested(q5, "hol_1bt_suite_a_to_d.subpanel_d"), "q5.hol_d")
    n = _require_int(d.get("n_roots_per_attack"), "q5.hol_d.n_roots_per_attack", min_value=1)
    nyq = fmt_ratio(_get_nested(d, "nyquist_1p15pi.rejected_by_glrt_gate"), n, "hol_d.nyq")
    wh = fmt_ratio(_get_nested(d, "witness_h_period128.rejected_with_template"), n, "hol_d.wh")
    wc = fmt_ratio(_get_nested(d, "witness_c_interferer_20dB.rejected_by_glrt_sec_peak"), n, "hol_d.wc")
    tag = " [synth-fixture]" if d.get("evaluation_kind") == "synthetic_fixture" else ""
    return f"Nyq {nyq}, Wit-H {wh}, Wit-C {wc}{tag}"


def _fmt_q5_summary(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q5 = rec["q5"]
    deg = _extract_q5_contrast_stats(q5, "B2_NONDEG64_g4_5dB_EM2_minus_B0")
    cln = _extract_q5_contrast_stats(q5, "B2_NONDEG64_g0_10dB_NI_EM2_minus_B0")
    cp = _require_mapping(q5.get("control_zero_event_clopper_pearson_1s95"), "q5.ctrl_cp")
    return (
        f"deg diff {fmt_signed(deg['delta_hat'], 'deg.diff')} (1s LB {fmt_signed(deg['one_sided_lower'], 'deg.lb')}), "
        f"clean NI LB {fmt_signed(cln['one_sided_lower'], 'cln.lb')}, "
        f"ctrl {fmt_ratio(cp.get('k'), cp.get('n'), 'q5.ctrl_cp')}"
    )


def _fmt_concl_beta_1ab(rec: Mapping[str, Mapping[str, Any]]) -> str:
    return f"Track 1A {_fmt_q3_as2_summary(rec)}; Track 1B-T {_fmt_q5_summary(rec)}"


def _fmt_q6_alpha_summary(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q6 = rec["q6"]
    n_eff = _require_int(q6.get("confirm128_effective_n"), "q6.confirm128_effective_n", min_value=1)
    vd = _tex_code(_require_str(q6.get("confirm128_verdict"), "q6.confirm128_verdict"), "q6.verdict")
    diff = fmt_signed(_get_nested(q6, "paired_logit_contrast.mean_logit_diff"), "q6.mean_logit_diff")
    return f"confirm128 n={n_eff}, mean logit diff {diff} ({vd})"


def _fmt_q6_arm_field(rec: Mapping[str, Mapping[str, Any]], arm_key: str) -> str:
    am = _require_mapping(_get_nested(rec["q6"], f"arm_metrics.{arm_key}"), f"q6.arm_metrics.{arm_key}")
    ratio = fmt_ratio(am.get("strict_k"), am.get("n_roots"), f"q6.{arm_key}.strict")
    sd = fmt_signed(am.get("sign_delta_mean"), f"q6.{arm_key}.sign_delta_mean")
    return f"{ratio} (SIGN dlogit {sd})"


def _fmt_q6_m2_summary(rec: Mapping[str, Mapping[str, Any]]) -> str:
    return _fmt_q6_arm_field(rec, "M2_act")


def _fmt_q6_herm16_summary(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q6 = rec["q6"]
    if not q6.get("herm16_executed", False):
        vd = _tex_code(_require_str(q6.get("herm16_verdict"), "q6.herm16_verdict"), "q6.herm16_verdict")
        return f"skipped ({vd})"
    hs = _require_mapping(q6.get("herm16_summary"), "q6.herm16_summary")
    return fmt_ratio(hs.get("strict_k"), hs.get("n_roots"), "q6.herm16")


def _fmt_q6_t0h_p(rec: Mapping[str, Mapping[str, Any]]) -> str:
    return sanitize_latex_text(
        _require_str(_get_nested(rec["q6"], "quarantined_metrics.tier0h_k2.active_params_label"), "q6.t0h.p"),
        "q6.t0h.p",
    )


def _fmt_q6_t0h_metric(rec: Mapping[str, Mapping[str, Any]]) -> str:
    node = _require_mapping(_get_nested(rec["q6"], "quarantined_metrics.tier0h_k2"), "q6.t0h")
    return fmt_ratio(node.get("strict_k"), node.get("n_roots"), "q6.t0h.strict")


def _fmt_q6_t2_p(rec: Mapping[str, Mapping[str, Any]]) -> str:
    return sanitize_latex_text(
        _require_str(_get_nested(rec["q6"], "quarantined_metrics.tier2_bilin.active_params_label"), "q6.t2.p"),
        "q6.t2.p",
    )


def _fmt_q6_t2_metric(rec: Mapping[str, Mapping[str, Any]]) -> str:
    node = _require_mapping(_get_nested(rec["q6"], "quarantined_metrics.tier2_bilin"), "q6.t2")
    return fmt_ratio(node.get("strict_k"), node.get("n_roots"), "q6.t2.strict")


def _fmt_q7_1d_rulehost(rec: Mapping[str, Mapping[str, Any]]) -> str:
    acc = _get_nested(rec["q7_1d"], "summary_table.row0_rule_host.heldout64_acc")
    return fmt_pct_from_frac(acc, "q7_1d.rule_host.heldout64_acc")


def _fmt_q7_1d_llm(rec: Mapping[str, Mapping[str, Any]]) -> str:
    acc = _get_nested(rec["q7_1d"], "summary_table.llm_host.heldout64_oracle_acc")
    return fmt_pct_from_frac(acc, "q7_1d.llm.heldout64_oracle_acc")


def _fmt_q7_1d_summary(rec: Mapping[str, Mapping[str, Any]]) -> str:
    d = rec["q7_1d"]
    rh = fmt_pct_from_frac(_get_nested(d, "summary_table.row0_rule_host.heldout64_acc"), "q7_1d.rh")
    llm = fmt_pct_from_frac(_get_nested(d, "summary_table.llm_host.heldout64_oracle_acc"), "q7_1d.llm")
    ctrl = fmt_ratio(
        _get_nested(d, "controls.total_ctrl_violations"),
        _get_nested(d, "controls.total_ctrl_probes"),
        "q7_1d.ctrl",
    )
    return f"RuleHost {rh} vs LLM {llm}, ctrl {ctrl}"


def _fmt_q7_1d_p(rec: Mapping[str, Mapping[str, Any]]) -> str:
    return sanitize_latex_text(_require_str(rec["q7_1d"].get("active_params_label"), "q7_1d.p"), "q7_1d.p")


def _fmt_q7_s5_p(rec: Mapping[str, Mapping[str, Any]]) -> str:
    return sanitize_latex_text(_require_str(rec["q7_s5"].get("active_params_label"), "q7_s5.p"), "q7_s5.p")


def _fmt_q7_s5_summary(rec: Mapping[str, Mapping[str, Any]]) -> str:
    s5 = rec["q7_s5"]
    ratio = fmt_float(_get_nested(s5, "track1a_2seed.mean_l_early_over_l_late"), "q7_s5.grad_ratio")
    saddle = _tex_code(
        _require_str(_get_nested(s5, "track1c_bcont_q24.sign_saddle_probe.sign_saddle_verdict"), "q7_s5.saddle"),
        "q7_s5.saddle",
    )
    cv = _require_int(_get_nested(s5, "track1c_bcont_q24.ctrl_violations"), "q7_s5.ctrl_violations", min_value=0)
    return f"1A L-early/late {ratio}x, 1C {saddle}, ctrl {cv}"


def _fmt_q8_time(rec: Mapping[str, Mapping[str, Any]]) -> str:
    return f"{fmt_float(rec['q8'].get('wall_seconds'), 'q8.wall_seconds')} s"


def _fmt_q8_ladder(rec: Mapping[str, Mapping[str, Any]]) -> str:
    q8 = rec["q8"]
    st = _tex_code(_require_str(q8.get("summary_status"), "q8.summary_status"), "q8.summary_status")
    return f"triggered: {st}" if q8.get("triggered") else f"skipped ({st})"


def _fmt_e1_blind64(rec: Mapping[str, Mapping[str, Any]]) -> str:
    e1 = rec["e1"]
    d = fmt_signed(e1.get("primary_em2_minus_b0_delta"), "e1.delta")
    lb = fmt_signed(e1.get("primary_one_sided_lower"), "e1.deg_lb")
    ni = fmt_signed(e1.get("clean_ni_one_sided_lower"), "e1.clean_ni_lb")
    ctrl = fmt_ratio(e1.get("ctrl_k"), e1.get("ctrl_n"), "e1.ctrl")
    return f"deg diff {d} (1s LB {lb}), clean NI LB {ni}, ctrl {ctrl}"


def _dispatch_format(spec: PendingMacroSpec, loaded: Mapping[str, Mapping[str, Any]]) -> str:
    fn_map: Dict[str, Callable[[Mapping[str, Mapping[str, Any]]], str]] = {
        "fmt_prose_pattern_ref": _fmt_prose_pattern_ref,
        "fmt_lean_cfo_unwrap": _fmt_lean_cfo_unwrap,
        "fmt_q1_colon209_ssys": _fmt_q1_colon209_ssys,
        "fmt_q1_dense155_ssys": _fmt_q1_dense155_ssys,
        "fmt_q1_batch_parity": _fmt_q1_batch_parity,
        "fmt_q1_1c_step_s": _fmt_q1_1c_step_s,
        "fmt_q1_p0act_vram": _fmt_q1_p0act_vram,
        "fmt_q1_conv1d_status": _fmt_q1_conv1d_status,
        "fmt_q1_checksum_ms": _fmt_q1_checksum_ms,
        "fmt_q2_time": _fmt_q2_time,
        "fmt_q2_b4_base352_s": _fmt_q2_b4_base352_s,
        "fmt_q2_anchor": _fmt_q2_anchor,
        "fmt_q3_as1_time": _fmt_q3_as1_time,
        "fmt_q3_as1_metrics": _fmt_q3_as1_metrics,
        "fmt_q3_d0r_time": _fmt_q3_d0r_time,
        "fmt_q3_ad0r_3seed": _fmt_q3_ad0r_3seed,
        "fmt_q3_as2_time": _fmt_q3_as2_time,
        "fmt_q3_as2_table": _fmt_q3_as2_table,
        "fmt_q3_as2_summary": _fmt_q3_as2_summary,
        "fmt_q4_codec_t": _fmt_q4_codec_t,
        "fmt_q4_codec_matrix": _fmt_q4_codec_matrix,
        "fmt_q4_suf_t": _fmt_q4_suf_t,
        "fmt_q4_suffix_canon": _fmt_q4_suffix_canon,
        "fmt_q4_nocache_s": _fmt_q4_nocache_s,
        "fmt_q5_toracle": _fmt_q5_toracle,
        "fmt_q5_primary_deg": _fmt_q5_primary_deg,
        "fmt_q5_clean_ni": _fmt_q5_clean_ni,
        "fmt_q5_diag_arms": _fmt_q5_diag_arms,
        "fmt_q5_ctrl_stress": _fmt_q5_ctrl_stress,
        "fmt_q5_hol_a": _fmt_q5_hol_a,
        "fmt_q5_hol_b": _fmt_q5_hol_b,
        "fmt_q5_hol_c": _fmt_q5_hol_c,
        "fmt_q5_hol_d": _fmt_q5_hol_d,
        "fmt_q5_summary": _fmt_q5_summary,
        "fmt_concl_beta_1ab": _fmt_concl_beta_1ab,
        "fmt_q6_alpha_summary": _fmt_q6_alpha_summary,
        "fmt_q6_m2_summary": _fmt_q6_m2_summary,
        "fmt_q6_herm16_summary": _fmt_q6_herm16_summary,
        "fmt_q6_t0h_p": _fmt_q6_t0h_p,
        "fmt_q6_t0h_metric": _fmt_q6_t0h_metric,
        "fmt_q6_t2_p": _fmt_q6_t2_p,
        "fmt_q6_t2_metric": _fmt_q6_t2_metric,
        "fmt_q7_1d_rulehost": _fmt_q7_1d_rulehost,
        "fmt_q7_1d_llm": _fmt_q7_1d_llm,
        "fmt_q7_1d_summary": _fmt_q7_1d_summary,
        "fmt_q7_1d_p": _fmt_q7_1d_p,
        "fmt_q7_s5_p": _fmt_q7_s5_p,
        "fmt_q7_s5_summary": _fmt_q7_s5_summary,
        "fmt_q8_time": _fmt_q8_time,
        "fmt_q8_ladder": _fmt_q8_ladder,
        "fmt_e1_blind64": _fmt_e1_blind64,
    }
    if spec.formatter_name == "fmt_q6_arm":
        arm_map = {
            "WAVE_B_Q6_CQGATE_BAL": "C_QGate_Bal",
            "WAVE_B_Q6_M2_ACT_3SEED": "M2_act",
            "WAVE_B_Q6_M6_ACT_3SEED": "M6_act",
            "WAVE_B_Q6_C3_WSD_WD_NEGCTRL": "C3_WSD_1024_WD",
            "WAVE_B_Q6_C6_160_DECOUPLED": "C6_160_decoupled",
        }
        return _fmt_q6_arm_field(loaded, arm_map[spec.macro_id])
    return fn_map[spec.formatter_name](loaded)


# ---------------------------------------------------------------------------
# Post-hydration structural, Row-0, D10, and hygiene verification
# ---------------------------------------------------------------------------


def _extract_table_blocks(tex: str) -> Dict[str, str]:
    blocks: Dict[str, str] = {}
    pat = re.compile(
        re.escape(BS + "begin{") + r"table\*?\}(.*?)" + re.escape(BS + "end{") + r"table\*?\}",
        re.DOTALL,
    )
    lbl_pat = re.compile(re.escape(BS + "label{") + r"([^}]+)\}")
    for m in pat.finditer(tex):
        body = m.group(1)
        lm = lbl_pat.search(body)
        if lm:
            blocks[lm.group(1)] = body
    return blocks


def _extract_row0_lines(tex: str) -> Dict[str, str]:
    out: Dict[str, str] = {}
    blocks = _extract_table_blocks(tex)
    tab_pat = re.compile(
        re.escape(BS + "begin{tabular}") + r".*?" + re.escape(BS + "toprule") + r".*?"
        + re.escape(BS + "midrule") + r"(.*?)" + re.escape(BS + "bottomrule"),
        re.DOTALL,
    )
    for lbl in ROW_ZERO_REQUIRED_TABLES:
        body = blocks.get(lbl, "")
        tm = tab_pat.search(body)
        if tm:
            first_line = tm.group(1).lstrip().splitlines()[0] if tm.group(1).lstrip() else ""
            out[lbl] = first_line
        else:
            out[lbl] = ""
    return out


def verify_hydrated_outputs(
    tex: str,
    macros_tex: str,
    *,
    source_tex: Optional[str] = None,
    require_zero_pending: bool = False,
    require_stages: Sequence[str] = (),
) -> List[str]:
    """Run fail-closed Row-0, D10, LaTeX balance, hygiene, and Pending leftover audits."""
    errs: List[str] = []
    for name, content in (("out_tex", tex), ("waveb_results_macros.tex", macros_tex)):
        if "\r" in content:
            errs.append(f"{name}: CR/CRLF detected (pure LF required)")
        normalized = content.replace(BS, "/")
        for label, pat in HYGIENE_PATTERNS.items():
            if pat.search(normalized):
                errs.append(f"{name}: hygiene violation ({label})")
        local_user = os.environ.get("USERNAME", "")
        if len(local_user) >= 4 or (local_user and not local_user.isascii()):
            if re.search(r"(?<!\w)" + re.escape(local_user) + r"(?!\w)", content, re.I):
                errs.append(f"{name}: machine user identifier leaked")
        for tok in FORBIDDEN_MAIN_TEX_TOKENS:
            if tok in content:
                errs.append(f"{name}: forbidden internal/retired token {tok!r}")
        sha_hit = RAW_HEX_DIGEST_RE.search(content) or MIXED_COMMIT_SHA_RE.search(content)
        if sha_hit:
            errs.append(f"{name}: raw commit SHA/hex digest detected (D10): {sha_hit.group(0)!r}")

    # Environment balance & bare '&' check on out_tex.
    cleaned_lines = [_strip_latex_comment_line(ln) for ln in tex.splitlines()]
    cleaned = "\n".join(cleaned_lines)
    env_pat = re.compile(re.escape(BS) + r"(begin|end)\{([^}]+)\}")
    stack: List[str] = []
    for m in env_pat.finditer(cleaned):
        kind, env = m.group(1), m.group(2)
        if kind == "begin":
            stack.append(env)
        elif not stack or stack[-1] != env:
            errs.append(f"out_tex: mismatched end environment {env!r} (stack={stack})")
        else:
            stack.pop()
    if stack:
        errs.append(f"out_tex: unclosed environments {stack}")

    in_doc = False
    in_amp_env = 0
    bare_amp = re.compile(r"(?<!" + re.escape(BS) + r")&")
    for lineno, line in enumerate(cleaned_lines, start=1):
        for m in env_pat.finditer(line):
            kind, env = m.group(1), m.group(2)
            if env == "document":
                in_doc = kind == "begin"
            elif env in {"tabular", "tabularx", "align", "align*", "array", "matrix", "bmatrix"}:
                in_amp_env += 1 if kind == "begin" else -1
        if in_doc and in_amp_env == 0 and bare_amp.search(line):
            errs.append(f"out_tex:{lineno}: unescaped '&' outside tabular/align environment")

    # Row-0 preservation across all 6 required tables (covering all 4 Track groups).
    blocks = _extract_table_blocks(tex)
    for lbl in ALL_REQUIRED_TABLES:
        if lbl not in blocks:
            errs.append(f"out_tex: missing table block {lbl!r}")
    row0_out = _extract_row0_lines(tex)
    row0_src = _extract_row0_lines(source_tex) if source_tex is not None else {}
    for lbl in ROW_ZERO_REQUIRED_TABLES:
        line = row0_out.get(lbl, "")
        if not line.startswith(BS + "RowZero"):
            errs.append(f"out_tex: table {lbl} does not place RowZero as Row 0")
        if RULE_HOST_SYMBOL not in line:
            errs.append(f"out_tex: table {lbl} Row 0 missing {RULE_HOST_SYMBOL}")
        if source_tex is not None and row0_src.get(lbl) and line != row0_src[lbl]:
            errs.append(f"out_tex: table {lbl} Row 0 altered during hydration")

    # Pending leftovers check.
    leftover = extract_pending_macros(tex)
    if require_zero_pending and leftover:
        ids = sorted({o.macro_id for o in leftover})
        errs.append(f"out_tex: leftover Pending macros ({len(leftover)}): {ids[:10]}")
    if require_stages:
        req = set(require_stages)
        for o in leftover:
            spec = PENDING_MACRO_REGISTRY.get(o.macro_id)
            if spec is not None and (set(spec.all_stages()) & req):
                errs.append(f"out_tex: required-stage Pending macro left unhydrated: {o.macro_id}")

    return errs


# ---------------------------------------------------------------------------
# Emission helpers & core hydration pipeline
# ---------------------------------------------------------------------------


def _render_macros_tex(
    hydrated_values: Mapping[str, str],
    *,
    is_synthetic: bool,
    synthetic_stages: Sequence[str],
) -> str:
    lines: List[str] = [
        "% Auto-generated by publication/stage22_main_ml_hydrator/hydrate_main_ml_macros.py",
        f"% Spec: {HYDRATOR_SPEC_ID}",
        "% Pure LF, UTF-8 without BOM, sorted deterministically for clean diffs.",
    ]
    if is_synthetic:
        lines.append(f"% WATERMARK: {SYNTHETIC_WATERMARK} (synthetic stages: {', '.join(sorted(synthetic_stages))})")
    lines.extend(
        [
            f"{BS}makeatletter",
            f"{BS}providecommand{{{BS}WaveBDef}}[2]{{{BS}expandafter{BS}gdef{BS}csname wb@#1{BS}endcsname{{#2}}}}",
            f"{BS}providecommand{{{BS}WaveBVal}}[1]{{{BS}csname wb@#1{BS}endcsname}}",
            f"{BS}makeatother",
            "",
        ]
    )
    if is_synthetic:
        wm_esc = SYNTHETIC_WATERMARK.replace("_", BS + "_")
        lines.append(f"{BS}WaveBDef{{HYDRATION-WATERMARK}}{{{wm_esc}}}")
    for macro_id in sorted(hydrated_values.keys()):
        val = hydrated_values[macro_id]
        lines.append(f"% {macro_id}")
        lines.append(f"{BS}WaveBDef{{{_macro_tex_key(macro_id)}}}{{{val}}}")
    return "\n".join(lines) + "\n"


def _inject_watermark(tex: str, synthetic_stages: Sequence[str]) -> str:
    marker = f"{BS}begin{{document}}"
    if marker not in tex:
        raise HydrationRefusalError("Input main.tex missing document begin marker")
    wm_esc = SYNTHETIC_WATERMARK.replace("_", BS + "_")
    stages_esc = sanitize_latex_text(", ".join(sorted(synthetic_stages)), "synthetic_stages")
    banner = (
        f"\n% WATERMARK: {SYNTHETIC_WATERMARK}\n"
        f"{BS}begin{{center}}\n"
        f"{BS}fbox{{{BS}parbox{{0.96{BS}textwidth}}{{{BS}centering\n"
        f"{BS}Huge{BS}color{{red!80!black}}{BS}textbf{{{wm_esc}}}\n"
        f"{BS}par{BS}smallskip{BS}normalsize{BS}color{{black}}\n"
        f"Preview hydrated from synthetic/mock receipts ({stages_esc}). Do not submit.\n"
        f"}}}}\n"
        f"{BS}end{{center}}\n"
    )
    return tex.replace(marker, marker + banner, 1)


def _inject_macros_input(tex: str, macros_rel_name: str) -> str:
    marker = f"{BS}begin{{document}}"
    if marker not in tex:
        raise HydrationRefusalError("Input main.tex missing document begin marker")
    if not re.fullmatch(r"[A-Za-z0-9._/-]+", macros_rel_name) or ".." in macros_rel_name.split("/") or macros_rel_name.startswith("/"):
        raise HydrationRefusalError(f"Unsafe macros input path: {macros_rel_name!r}")
    return tex.replace(marker, f"{BS}input{{{macros_rel_name}}}\n{marker}", 1)


def _replace_pending_calls(
    tex: str,
    hydrated_values: Mapping[str, str],
    *,
    use_macro_refs: bool,
) -> Tuple[str, List[str], List[str]]:
    """Replace matched Pending calls line-by-line while preserving LaTeX comments untouched."""
    replaced: List[str] = []
    leftover: List[str] = []
    out_lines: List[str] = []
    for raw_line in tex.splitlines(keepends=True):
        ending = "\n" if raw_line.endswith("\n") else ""
        body = raw_line[:-1] if ending else raw_line
        code = _strip_latex_comment_line(body)
        comment = body[len(code):]

        def _sub(match: re.Match[str]) -> str:
            macro_id = _normalize_macro_arg(match.group(1))
            if macro_id not in hydrated_values:
                leftover.append(macro_id)
                return match.group(0)
            replaced.append(macro_id)
            if use_macro_refs:
                return f"{BS}WaveBVal{{{_macro_tex_key(macro_id)}}}"
            return hydrated_values[macro_id]

        out_lines.append(PENDING_CALL_RE.sub(_sub, code) + comment + ending)
    return "".join(out_lines), replaced, leftover


def hydrate_main_ml(
    *,
    main_tex_path: Path,
    waveb_dir: Optional[Path] = None,
    out_tex_path: Path,
    report_json_path: Path,
    macros_out_path: Optional[Path] = None,
    formal_map_path: Optional[Path] = None,
    q6_receipt_path: Optional[Path] = None,
    q7_s5_receipt_path: Optional[Path] = None,
    q7_1d_receipt_path: Optional[Path] = None,
    q8_receipt_path: Optional[Path] = None,
    e1_receipt_path: Optional[Path] = None,
    allow_synthetic_preview: bool = False,
    require_zero_pending: bool = False,
    require_stages: Sequence[str] = (),
    use_macro_refs: bool = False,
) -> Dict[str, Any]:
    """Hydrate `main.tex` strictly from verified receipts and emit macros + JSON report."""
    raw_tex = main_tex_path.read_bytes()
    if raw_tex.startswith(b"\xef\xbb\xbf"):
        raise HydrationRefusalError("Input main.tex has forbidden UTF-8 BOM")
    source_tex = raw_tex.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")

    coverage = audit_registry_coverage(source_tex)
    if coverage["unmapped_macros"]:
        raise HydrationRefusalError(
            f"Unmapped Pending macros in main.tex: {coverage['unmapped_macros']}"
        )

    explicit_overrides: Dict[str, Optional[Path]] = {
        "formal": formal_map_path,
        "q6": q6_receipt_path,
        "q7_s5": q7_s5_receipt_path,
        "q7_1d": q7_1d_receipt_path,
        "q8": q8_receipt_path,
        "e1": e1_receipt_path,
    }
    stage_order = ("formal", "q0", "q1", "q2", "q3", "q4", "q5", "q6", "q7_s5", "q7_1d", "q8", "e1")
    loaded: Dict[str, Dict[str, Any]] = {}
    receipt_digests: Dict[str, str] = {}
    receipt_labels: Dict[str, str] = {}
    synthetic_stages: List[str] = []
    qualification_notes: Dict[str, str] = {}

    for st in stage_order:
        rpath = _resolve_receipt_path(waveb_dir, st, explicit_overrides.get(st))
        if rpath is None:
            continue
        raw_bytes = rpath.read_bytes()
        data = load_json_strict(rpath, label=f"{st}:{rpath.name}")
        _validate_stage_receipt(
            st,
            data,
            allow_synthetic_preview=allow_synthetic_preview,
            synthetic_stages=synthetic_stages,
            qualification_notes=qualification_notes,
            loaded_receipts=loaded,
        )
        loaded[st] = data
        receipt_digests[st] = hashlib.sha256(raw_bytes).hexdigest()
        receipt_labels[st] = _safe_rel_label(rpath, waveb_dir) or rpath.name

    # Compute hydrated values only for macros whose required stage receipts are all loaded.
    unique_in_tex = coverage["unique_ids"]
    hydrated_values: Dict[str, str] = {}
    skipped_missing_stage: Dict[str, List[str]] = {}
    for macro_id in unique_in_tex:
        spec = PENDING_MACRO_REGISTRY[macro_id]
        missing = [st for st in spec.all_stages() if st != "meta" and st not in loaded]
        if missing:
            skipped_missing_stage[macro_id] = missing
            continue
        val = _dispatch_format(spec, loaded)
        hydrated_values[macro_id] = _validate_hydrated_fragment(macro_id, val)

    # Check if any prose marker `WAVE_B_...` should be replaced: only when full q0..q5+formal or zero leftover metric slots.
    has_all_q0_q5_formal = all(st in loaded for st in ("formal", "q1", "q2", "q3", "q4", "q5"))
    if (not has_all_q0_q5_formal or skipped_missing_stage) and "WAVE_B_..." in hydrated_values:
        # Retain prose pattern marker if metric slots remain PENDING unless zero-pending requested.
        if not require_zero_pending and any(k != "WAVE_B_..." for k in skipped_missing_stage):
            del hydrated_values["WAVE_B_..."]
            skipped_missing_stage["WAVE_B_..."] = ["remaining_post_q5_or_missing_receipts"]

    out_tex, replaced_ids, leftover_ids = _replace_pending_calls(
        source_tex, hydrated_values, use_macro_refs=use_macro_refs
    )

    resolved_macros_path = macros_out_path or (out_tex_path.parent / "waveb_results_macros.tex")
    if use_macro_refs:
        macros_rel = _safe_rel_label(resolved_macros_path, out_tex_path.parent) or resolved_macros_path.name
        out_tex = _inject_macros_input(out_tex, macros_rel)

    is_synthetic = len(synthetic_stages) > 0
    if is_synthetic:
        out_tex = _inject_watermark(out_tex, synthetic_stages)

    macros_tex = _render_macros_tex(
        hydrated_values, is_synthetic=is_synthetic, synthetic_stages=synthetic_stages
    )

    verify_errs = verify_hydrated_outputs(
        out_tex,
        macros_tex,
        source_tex=source_tex,
        require_zero_pending=require_zero_pending,
        require_stages=require_stages,
    )
    if verify_errs:
        raise HydrationRefusalError("Post-hydration verification failed:\n- " + "\n- ".join(verify_errs))

    out_tex_sha = write_bytes_lf_atomic(out_tex_path, out_tex.encode("utf-8"))
    macros_sha = write_bytes_lf_atomic(resolved_macros_path, macros_tex.encode("utf-8"))

    leftover_q0_q5 = sorted(
        {
            mid
            for mid in leftover_ids
            if mid in PENDING_MACRO_REGISTRY
            and PENDING_MACRO_REGISTRY[mid].required_for_q0_q5
            and mid != "WAVE_B_..."
        }
    )

    report: Dict[str, Any] = {
        "spec_id": HYDRATOR_SPEC_ID,
        "source_tex_name": main_tex_path.name,
        "source_tex_sha256": hashlib.sha256(raw_tex).hexdigest(),
        "out_tex_name": out_tex_path.name,
        "out_tex_sha256": out_tex_sha,
        "macros_tex_name": resolved_macros_path.name,
        "macros_tex_sha256": macros_sha,
        "use_macro_refs": bool(use_macro_refs),
        "synthetic_preview": is_synthetic,
        "watermark": SYNTHETIC_WATERMARK if is_synthetic else None,
        "synthetic_stages": sorted(synthetic_stages),
        "loaded_stages": sorted(loaded.keys()),
        "receipt_labels": receipt_labels,
        "receipt_sha256": receipt_digests,
        "qualification_notes": qualification_notes,
        "registry_coverage": {
            "total_occurrences": coverage["total_occurrences"],
            "unique_macros": coverage["unique_macros"],
            "metric_slot_unique": coverage["metric_slot_unique"],
            "q0_q5_core_unique": coverage["q0_q5_core_unique"],
            "post_q5_unique": coverage["post_q5_unique"],
            "unmapped_macros": coverage["unmapped_macros"],
            "unused_registry_keys": coverage["unused_registry_keys"],
        },
        "hydrated_unique_count": len(hydrated_values),
        "hydrated_occurrence_count": len(replaced_ids),
        "hydrated_macro_ids": sorted(hydrated_values.keys()),
        "leftover_occurrence_count": len(leftover_ids),
        "leftover_unique_ids": sorted(set(leftover_ids)),
        "leftover_q0_q5_metric_ids": leftover_q0_q5,
        "skipped_missing_stage": {k: sorted(v) for k, v in sorted(skipped_missing_stage.items())},
        "row_zero_tables_verified": list(ROW_ZERO_REQUIRED_TABLES),
        "verification_errors": [],
        "passed": True,
    }
    write_json_lf(report_json_path, report)
    return report


def _parse_args(argv: Optional[Sequence[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Zero-hallucination LaTeX macro & table hydrator for stage22_main_ml_v2."
    )
    parser.add_argument("--main-tex", type=Path, required=True, help="Read-only source main.tex path.")
    parser.add_argument("--waveb-dir", type=Path, default=None, help="Directory holding q0..q5 (+ optional formal/q6/q7/q8/e1) JSON receipts.")
    parser.add_argument("--out-tex", type=Path, required=True, help="Output hydrated LaTeX file path.")
    parser.add_argument("--report-json", type=Path, required=True, help="Output JSON hydration audit report path.")
    parser.add_argument("--macros-out", type=Path, default=None, help="Optional path for waveb_results_macros.tex.")
    parser.add_argument("--formal-map", type=Path, default=None, help="Optional explicit FORMAL_THEOREM_MAP_V2.json path.")
    parser.add_argument("--q6-receipt", type=Path, default=None, help="Optional explicit Q6 receipt JSON path.")
    parser.add_argument("--q7-s5-receipt", type=Path, default=None, help="Optional explicit Q7 S5 receipt JSON path.")
    parser.add_argument("--q7-1d-receipt", type=Path, default=None, help="Optional explicit Q7 Track 1D receipt JSON path.")
    parser.add_argument("--q8-receipt", type=Path, default=None, help="Optional explicit Q8 escalation receipt JSON path.")
    parser.add_argument("--e1-blind64-receipt", type=Path, default=None, help="Optional explicit signed-off E1 blind64 receipt JSON path.")
    parser.add_argument("--allow-synthetic-preview", action="store_true", help="Permit is_mock=True receipts with SYNTHETIC_MOCK_PREVIEW_DO_NOT_SUBMIT watermark.")
    parser.add_argument("--require-zero-pending", action="store_true", help="Fail closed if ANY Pending macro remains in out-tex.")
    parser.add_argument("--require-stages", default="", help="Comma-separated stages that must have zero leftover Pending macros (e.g. formal,q1,q2,q3,q4,q5).")
    parser.add_argument("--use-macro-refs", action="store_true", help="Emit WaveBVal references + input of waveb_results_macros.tex instead of inline values.")
    return parser.parse_args(argv)


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = _parse_args(argv)
    req_stages = tuple(s.strip() for s in str(args.require_stages).split(",") if s.strip())
    try:
        rep = hydrate_main_ml(
            main_tex_path=args.main_tex,
            waveb_dir=args.waveb_dir,
            out_tex_path=args.out_tex,
            report_json_path=args.report_json,
            macros_out_path=args.macros_out,
            formal_map_path=args.formal_map,
            q6_receipt_path=args.q6_receipt,
            q7_s5_receipt_path=args.q7_s5_receipt,
            q7_1d_receipt_path=args.q7_1d_receipt,
            q8_receipt_path=args.q8_receipt,
            e1_receipt_path=args.e1_blind64_receipt,
            allow_synthetic_preview=bool(args.allow_synthetic_preview),
            require_zero_pending=bool(args.require_zero_pending),
            require_stages=req_stages,
            use_macro_refs=bool(args.use_macro_refs),
        )
    except HydrationRefusalError as exc:
        print(f"REFUSED: {exc}", file=sys.stderr)
        return 2
    print(
        json.dumps(
            {
                "passed": rep["passed"],
                "synthetic_preview": rep["synthetic_preview"],
                "hydrated_unique_count": rep["hydrated_unique_count"],
                "leftover_occurrence_count": rep["leftover_occurrence_count"],
                "unmapped_macros": rep["registry_coverage"]["unmapped_macros"],
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
