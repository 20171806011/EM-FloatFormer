"""Shared foundations, memory budget guards, conic whitening, and static Lean hygiene audits for M01 v2.0."""
from __future__ import annotations

import ctypes
import ctypes.wintypes
import hashlib
import math
import os
import re
import sys
from enum import Enum
from pathlib import Path
from typing import Any, Dict, Tuple

import numpy as np


class EvidenceTier(str, Enum):
    """Strict epistemic classification tags required for every M01 v2.0 claim."""

    PROVED_EXACT = "PROVED_EXACT"
    CERTIFIED_OUTER = "CERTIFIED_OUTER"
    CERTIFIED_INNER = "CERTIFIED_INNER"
    FINITE_NUMERICAL_CHECK = "FINITE_NUMERICAL_CHECK"


class _PROCESS_MEMORY_COUNTERS(ctypes.Structure):
    _fields_ = [
        ("cb", ctypes.wintypes.DWORD),
        ("PageFaultCount", ctypes.wintypes.DWORD),
        ("PeakWorkingSetSize", ctypes.c_size_t),
        ("WorkingSetSize", ctypes.c_size_t),
        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
        ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
        ("PagefileUsage", ctypes.c_size_t),
        ("PeakPagefileUsage", ctypes.c_size_t),
    ]


def get_process_rss_mb() -> float:
    """Return current process resident set size (Working Set / RSS) in MiB."""
    if os.name == "nt":
        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
        kernel32.GetCurrentProcess.argtypes = []
        kernel32.GetCurrentProcess.restype = ctypes.wintypes.HANDLE
        h_proc = kernel32.GetCurrentProcess()

        pmc = _PROCESS_MEMORY_COUNTERS()
        pmc.cb = ctypes.sizeof(_PROCESS_MEMORY_COUNTERS)

        for dll_name, fn_name in (
            ("psapi", "GetProcessMemoryInfo"),
            ("kernel32", "K32GetProcessMemoryInfo"),
        ):
            try:
                dll = ctypes.WinDLL(dll_name, use_last_error=True)
                fn = getattr(dll, fn_name)
                fn.argtypes = [
                    ctypes.wintypes.HANDLE,
                    ctypes.POINTER(_PROCESS_MEMORY_COUNTERS),
                    ctypes.wintypes.DWORD,
                ]
                fn.restype = ctypes.wintypes.BOOL
                if fn(h_proc, ctypes.byref(pmc), pmc.cb):
                    return float(pmc.WorkingSetSize) / (1024.0 * 1024.0)
            except (OSError, AttributeError):
                continue
        raise OSError("Failed to query Windows process memory info via psapi/kernel32")

    import resource  # POSIX fallback

    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform == "darwin":
        return float(rss) / (1024.0 * 1024.0)
    return float(rss) / 1024.0


def check_memory_budget(limit_mb: float = 200.0) -> float:
    """Verify current process RSS is strictly below limit_mb; raise MemoryError otherwise."""
    rss_mb = get_process_rss_mb()
    if not math.isfinite(rss_mb) or rss_mb >= limit_mb:
        raise MemoryError(
            f"Process RSS {rss_mb:.2f} MB exceeds memory budget limit {limit_mb:.2f} MB"
        )
    return rss_mb


def whiten_conic_problem(
    J: Any,
    b_obj: Any,
    W: Any,
    D_t: Any,
    D_p: Any,
    tau_reg: Any,
) -> Dict[str, Any]:
    """Transform anisotropic conic editing inputs into whitened coordinates.

    Returns J_tilde = D_scale^{-1} J W^{-1/2}, b_eff = (b_obj/D_t, -tau_reg/D_p),
    along with symmetric W^{-1/2}, W^{1/2}, D_scale, and dimension metadata.
    """
    J_arr = np.asarray(J, dtype=float)
    if J_arr.ndim == 0:
        J_arr = J_arr.reshape(1, 1)
    elif J_arr.ndim == 1:
        J_arr = J_arr.reshape(1, -1)
    elif J_arr.ndim != 2:
        raise ValueError(f"J must be 2D, got shape {J_arr.shape}")

    m, p_dim = int(J_arr.shape[0]), int(J_arr.shape[1])

    b_obj_arr = np.asarray(b_obj, dtype=float).reshape(-1)
    m_obj = int(b_obj_arr.shape[0])

    W_arr = np.asarray(W, dtype=float)
    if W_arr.ndim == 0:
        W_arr = W_arr.reshape(1, 1)
    elif W_arr.ndim == 1:
        W_arr = np.diag(W_arr)
    if W_arr.ndim != 2 or W_arr.shape != (p_dim, p_dim):
        raise ValueError(f"W must have shape ({p_dim}, {p_dim}), got {W_arr.shape}")
    if not np.allclose(W_arr, W_arr.T, rtol=1e-8, atol=1e-10):
        raise ValueError("W must be symmetric")

    D_t_arr = (
        np.ones(m_obj, dtype=float)
        if D_t is None
        else np.asarray(D_t, dtype=float).reshape(-1)
    )
    if int(D_t_arr.shape[0]) != m_obj:
        raise ValueError(f"len(D_t)={D_t_arr.shape[0]} must match m_obj={m_obj}")

    if D_p is None:
        m_prot = m - m_obj
        if m_prot < 0:
            raise ValueError(f"m_obj={m_obj} exceeds J.shape[0]={m}")
        D_p_arr = np.ones(m_prot, dtype=float)
    else:
        D_p_arr = np.asarray(D_p, dtype=float).reshape(-1)
        m_prot = int(D_p_arr.shape[0])
        if m_prot == 0 and m > m_obj:
            raise ValueError(
                f"D_p is empty while J has {m - m_obj} protected rows beyond m_obj={m_obj}"
            )
    if m_obj + m_prot != m:
        raise ValueError(
            f"m_obj ({m_obj}) + m_prot ({m_prot}) must equal J.shape[0] ({m})"
        )

    W_sym = 0.5 * (W_arr + W_arr.T)
    eigvals, eigvecs = np.linalg.eigh(W_sym)
    if np.any(eigvals <= 0.0):
        raise ValueError(f"W must be strictly positive definite (min eig={eigvals.min():.3e})")

    inv_sqrt_vals = 1.0 / np.sqrt(eigvals)
    sqrt_vals = np.sqrt(eigvals)
    W_inv_sqrt = (eigvecs * inv_sqrt_vals[None, :]) @ eigvecs.T
    W_inv_sqrt = 0.5 * (W_inv_sqrt + W_inv_sqrt.T)
    W_sqrt = (eigvecs * sqrt_vals[None, :]) @ eigvecs.T
    W_sqrt = 0.5 * (W_sqrt + W_sqrt.T)

    if m > 0:
        D_scale = np.concatenate([D_t_arr, D_p_arr])
    else:
        D_scale = np.zeros(0, dtype=float)
    if np.any(D_scale <= 0.0):
        raise ValueError("All entries of D_t and D_p must be strictly positive")

    J_tilde = (J_arr @ W_inv_sqrt) / D_scale[:, None]

    tau_arr = np.asarray(tau_reg, dtype=float)
    if tau_arr.ndim == 0:
        tau_reg_vec = np.full(m_prot, float(tau_arr), dtype=float)
    else:
        tau_reg_vec = tau_arr.reshape(-1)
        if int(tau_reg_vec.shape[0]) != m_prot:
            raise ValueError(
                f"tau_reg vector length {tau_reg_vec.shape[0]} must match m_prot={m_prot}"
            )

    parts = []
    if m_obj > 0:
        parts.append(b_obj_arr / D_t_arr)
    if m_prot > 0:
        parts.append(-tau_reg_vec / D_p_arr)
    b_eff = np.concatenate(parts) if parts else np.zeros(0, dtype=float)

    if not (
        np.all(np.isfinite(J_tilde))
        and np.all(np.isfinite(b_eff))
        and np.all(np.isfinite(W_inv_sqrt))
    ):
        raise ValueError("Non-finite values produced during conic whitening")

    return {
        "J_tilde": J_tilde,
        "b_eff": b_eff,
        "W_inv_sqrt": W_inv_sqrt,
        "W_sqrt": W_sqrt,
        "D_scale": D_scale,
        "tau_reg_vec": tau_reg_vec,
        "m_obj": m_obj,
        "m_prot": m_prot,
        "m": m,
        "p_dim": p_dim,
    }


def orthonormal_nullspace_basis(
    J_NL: np.ndarray | None,
    dim: int,
    tol: float = 1e-10,
) -> np.ndarray:
    """Compute an orthonormal basis V for ker(J_NL) in R^{dim} via SVD."""
    if dim < 0:
        raise ValueError(f"dim must be non-negative, got {dim}")
    if J_NL is None:
        return np.eye(dim, dtype=float)

    J_arr = np.asarray(J_NL, dtype=float)
    if J_arr.size == 0:
        return np.eye(dim, dtype=float)
    if J_arr.ndim == 1:
        J_arr = J_arr.reshape(1, -1)
    if J_arr.ndim != 2 or J_arr.shape[1] != dim:
        raise ValueError(f"J_NL must have {dim} columns, got shape {J_arr.shape}")
    if dim == 0:
        return np.zeros((0, 0), dtype=float)

    _, singular_values, vt = np.linalg.svd(J_arr, full_matrices=True)
    s_max = float(singular_values[0]) if singular_values.size > 0 else 0.0
    cutoff = tol * max(1.0, s_max)
    rank = int(np.sum(singular_values > cutoff))
    return vt[rank:, :].T.copy()


def _strip_lean_comments_and_strings(text: str) -> Tuple[str, bool]:
    """Strip Lean 4 line comments, nested block comments, and string/char literals."""
    out: list[str] = []
    n = len(text)
    i = 0
    comment_depth = 0

    while i < n:
        ch = text[i]
        if comment_depth > 0:
            if ch == "/" and i + 1 < n and text[i + 1] == "-":
                comment_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and i + 1 < n and text[i + 1] == "/":
                comment_depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if ch == "-" and i + 1 < n and text[i + 1] == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue

        if ch == "/" and i + 1 < n and text[i + 1] == "-":
            comment_depth = 1
            out.extend((" ", " "))
            i += 2
            continue

        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                c = text[i]
                if c == "\\" and i + 1 < n:
                    out.append("\n" if text[i + 1] == "\n" else " ")
                    out.append(" ")
                    i += 2
                    continue
                out.append("\n" if c == "\n" else " ")
                i += 1
                if c == '"':
                    break
            continue

        if ch == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in ("_", "'"))):
            # Detect char literal ('a', '\n', '\x41', '\u03b1') without consuming prime identifiers.
            matched_end = -1
            if i + 2 < n and text[i + 1] not in ("\\", "\n", "\r", "'") and text[i + 2] == "'":
                matched_end = i + 2
            elif i + 3 < n and text[i + 1] == "\\":
                j = i + 2
                limit = min(n, i + 10)
                while j < limit and text[j] not in ("\n", "\r"):
                    if text[j] == "'":
                        matched_end = j
                        break
                    j += 1
            if matched_end != -1:
                out.extend([" "] * (matched_end - i + 1))
                i = matched_end + 1
                continue

        out.append(ch)
        i += 1

    return "".join(out), comment_depth == 0


def _check_balanced_delimiters(code: str) -> bool:
    pairs = {")": "(", "]": "[", "}": "{"}
    openers = set(pairs.values())
    stack: list[str] = []
    for ch in code:
        if ch in openers:
            stack.append(ch)
        elif ch in pairs:
            if not stack or stack[-1] != pairs[ch]:
                return False
            stack.pop()
    return len(stack) == 0


def _workflow_has_unsafe_sorry(wf_text: str) -> bool:
    """Return True if workflow allows/uses 'sorry' outside negative audit checks."""
    if re.search(r"(?:--allow-sorry|allow_sorry)", wf_text, flags=re.IGNORECASE):
        return True

    audit_ctx_re = re.compile(
        r"\b(?:assert|not|for|grep|rg|search|findall|match|count|check|audit|forbid|reject|disallow|ban)\b"
    )
    quoted_re = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'')

    for raw_line in wf_text.splitlines():
        if not re.search(r"\bsorry\b", raw_line):
            continue
        non_comment_segments: list[str] = []
        i = 0
        in_quote: str | None = None
        while i < len(raw_line):
            c = raw_line[i]
            if in_quote is not None:
                non_comment_segments.append(c)
                if c == "\\" and i + 1 < len(raw_line):
                    non_comment_segments.append(raw_line[i + 1])
                    i += 2
                    continue
                if c == in_quote:
                    in_quote = None
                i += 1
            else:
                if c in ('"', "'"):
                    in_quote = c
                    non_comment_segments.append(c)
                    i += 1
                elif c == "#":
                    break
                else:
                    non_comment_segments.append(c)
                    i += 1
        code_only = "".join(non_comment_segments)
        if not re.search(r"\bsorry\b", code_only):
            continue
        unquoted = quoted_re.sub(" ", code_only)
        if re.search(r"\bsorry\b", unquoted):
            return True
        if not audit_ctx_re.search(unquoted):
            return True
    return False


def audit_lean_static(
    lean_path: Path,
    workflow_path: Path | None = None,
    lakefile_path: Path | None = None,
) -> Dict[str, Any]:
    """Run pure-Python static hygiene audit on Lean 4 source, lakefile, and CI workflow."""
    lean_p = Path(lean_path)
    result: Dict[str, Any] = {
        "lean_path": str(lean_p),
        "lean_exists": lean_p.is_file(),
        "utf8_no_bom": False,
        "lf_only": False,
        "comments_closed": False,
        "delimiters_balanced": False,
        "sorry_count": -1,
        "admit_count": -1,
        "native_decide_count": -1,
        "custom_axiom_count": -1,
        "print_axioms_count": 0,
        "lakefile_checked": lakefile_path is not None,
        "lakefile_passed": lakefile_path is None,
        "workflow_checked": workflow_path is not None,
        "workflow_passed": workflow_path is None,
        "passed": False,
    }

    if not lean_p.is_file():
        return result

    raw_lean = lean_p.read_bytes()
    has_bom = raw_lean.startswith(b"\xef\xbb\xbf")
    lf_only = (b"\r\n" not in raw_lean) and (b"\r" not in raw_lean)
    try:
        lean_text = raw_lean.decode("utf-8")
        utf8_ok = not has_bom
    except UnicodeDecodeError:
        return result

    stripped, comments_closed = _strip_lean_comments_and_strings(lean_text)
    delimiters_balanced = _check_balanced_delimiters(stripped)
    sorry_count = len(re.findall(r"\bsorry\b", stripped))
    admit_count = len(re.findall(r"\badmit\b", stripped))
    native_decide_count = len(re.findall(r"\bnative_decide\b", stripped))
    custom_axiom_count = len(re.findall(r"\baxiom\b", stripped))
    print_axioms_count = len(re.findall(r"#print\s+axioms\b", stripped))

    result.update(
        {
            "utf8_no_bom": utf8_ok,
            "lf_only": lf_only,
            "comments_closed": comments_closed,
            "delimiters_balanced": delimiters_balanced,
            "sorry_count": sorry_count,
            "admit_count": admit_count,
            "native_decide_count": native_decide_count,
            "custom_axiom_count": custom_axiom_count,
            "print_axioms_count": print_axioms_count,
        }
    )

    lean_ok = (
        utf8_ok
        and lf_only
        and comments_closed
        and delimiters_balanced
        and sorry_count == 0
        and admit_count == 0
        and native_decide_count == 0
        and custom_axiom_count == 0
    )

    lake_ok = True
    if lakefile_path is not None:
        lake_p = Path(lakefile_path)
        lake_info: Dict[str, Any] = {"path": str(lake_p), "exists": lake_p.is_file()}
        if not lake_p.is_file():
            lake_ok = False
        else:
            raw_lake = lake_p.read_bytes()
            lake_no_bom = not raw_lake.startswith(b"\xef\xbb\xbf")
            lake_lf = (b"\r\n" not in raw_lake) and (b"\r" not in raw_lake)
            try:
                lake_text = raw_lake.decode("utf-8")
                lake_utf8 = lake_no_bom
            except UnicodeDecodeError:
                lake_text = ""
                lake_utf8 = False
            has_default_targets = bool(
                re.search(r'defaultTargets\s*=\s*\[\s*"M01V2Core"\s*\]', lake_text)
            )
            has_lib_name = bool(re.search(r'name\s*=\s*"M01V2Core"', lake_text))
            has_rev = bool(re.search(r'rev\s*=\s*"v4\.36\.0"', lake_text))
            lake_ok = (
                lake_utf8
                and lake_lf
                and has_default_targets
                and has_lib_name
                and has_rev
            )
            lake_info.update(
                {
                    "utf8_no_bom": lake_utf8,
                    "lf_only": lake_lf,
                    "has_default_targets": has_default_targets,
                    "has_lib_name": has_lib_name,
                    "has_mathlib_rev": has_rev,
                }
            )
        result["lakefile_details"] = lake_info
        result["lakefile_passed"] = lake_ok

    wf_ok = True
    if workflow_path is not None:
        wf_p = Path(workflow_path)
        wf_info: Dict[str, Any] = {"path": str(wf_p), "exists": wf_p.is_file()}
        if not wf_p.is_file():
            wf_ok = False
        else:
            raw_wf = wf_p.read_bytes()
            wf_no_bom = not raw_wf.startswith(b"\xef\xbb\xbf")
            wf_lf = (b"\r\n" not in raw_wf) and (b"\r" not in raw_wf)
            try:
                wf_text = raw_wf.decode("utf-8")
                wf_utf8 = wf_no_bom
            except UnicodeDecodeError:
                wf_text = ""
                wf_utf8 = False
            has_lake_build = bool(re.search(r"\blake\s+build\b", wf_text))
            has_actions = "actions/" in wf_text
            no_continue_on_error = not bool(
                re.search(r"continue-on-error\s*:\s*true", wf_text, re.IGNORECASE)
            )
            has_sorry_guard = "sorry" in wf_text
            wf_no_sorry = not _workflow_has_unsafe_sorry(wf_text)
            no_placeholder = "[PROVISIONAL_PLACEHOLDER]" not in wf_text
            wf_ok = (
                wf_utf8
                and wf_lf
                and has_lake_build
                and has_actions
                and no_continue_on_error
                and wf_no_sorry
                and no_placeholder
            )
            wf_info.update(
                {
                    "utf8_no_bom": wf_utf8,
                    "lf_only": wf_lf,
                    "has_lake_build": has_lake_build,
                    "has_actions_step": has_actions,
                    "no_continue_on_error": no_continue_on_error,
                    "no_sorry": wf_no_sorry,
                    "has_sorry_guard": has_sorry_guard,
                    "no_placeholder": no_placeholder,
                }
            )
        result["workflow_details"] = wf_info
        result["workflow_passed"] = wf_ok

    result["passed"] = bool(lean_ok and lake_ok and wf_ok)
    return result


def sha256_file(path: Path) -> str:
    """Compute lowercase hexadecimal SHA-256 digest of a file."""
    p = Path(path)
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def json_sanitize(obj: Any) -> Any:
    """Convert NumPy/Path/Enum objects into strict JSON-serializable values, rejecting NaN/Inf."""
    if obj is None or isinstance(obj, (bool, str)):
        return obj
    if isinstance(obj, Enum):
        return json_sanitize(obj.value)
    if isinstance(obj, Path):
        return str(obj)
    if isinstance(obj, np.bool_):
        return bool(obj)
    if isinstance(obj, (int, np.integer)):
        return int(obj)
    if isinstance(obj, (float, np.floating)):
        val = float(obj)
        if not math.isfinite(val):
            raise ValueError(f"Non-finite float value {val!r} cannot be serialized to JSON")
        return val
    if isinstance(obj, np.ndarray):
        return json_sanitize(obj.tolist())
    if isinstance(obj, dict):
        return {str(k): json_sanitize(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple, set)):
        return [json_sanitize(v) for v in obj]
    raise TypeError(f"Unsupported type for json_sanitize: {type(obj).__name__}")
