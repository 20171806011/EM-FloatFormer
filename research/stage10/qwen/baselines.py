"""Stage 10 Step 2 Baselines: Honest Strong A3 and Zero-Intrusion S2.

Strict fairness & blindness rules:
  - A3 consumes ONLY the raw natural-language prompt string, the 34-byte physical
    record packet (via ``contracts.unpack_record_packet``), and the public rules
    in ``PROTOCOL_SPEC.md``. Zero hidden ASTs, zero unquantized channels, zero
    private truth access.
  - S2 is a zero-intrusion multi-layer, multi-position linear/ridge readout fitted
    strictly on train/dev frozen backbone hidden states + 34-byte packet features,
    with zero backbone intervention and strictly using its own predicted steps.
"""
from __future__ import annotations

import math
import re
import sys
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np

# Ensure stage10/common is importable regardless of working directory
_THIS_DIR = Path(__file__).resolve().parent
_STAGE10_COMMON = _THIS_DIR.parent / "common"
for _p in (str(_STAGE10_COMMON), str(_THIS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import contracts  # noqa: E402


# ---------------------------------------------------------------------------
# Public canonical output normalization & exact-match helper (dev-only check)
# ---------------------------------------------------------------------------

def normalize_structured_output(text: str) -> str:
    """Apply the public equivalence normalization from PROTOCOL_SPEC.md §4."""
    first_line = ""
    for line in str(text).splitlines():
        s = line.strip()
        if s:
            first_line = s
            break
    if not first_line:
        return ""
    cleaned = first_line.replace(";", " ").replace("|", " ")
    tokens = [tok.upper() for tok in cleaned.split() if tok]
    return " ".join(tokens)


def parse_kv_fields(text: str) -> dict[str, str]:
    """Parse normalized space-separated KEY:VAL tokens into a dictionary."""
    norm = normalize_structured_output(text)
    out: dict[str, str] = {}
    for tok in norm.split():
        if ":" in tok:
            k, v = tok.split(":", 1)
            if k and v:
                out[k] = v
    return out


# ---------------------------------------------------------------------------
# Honest Strong A3: Raw-NL Parser + 34-Byte Physical Executor (Zero AST)
# ---------------------------------------------------------------------------

_TERM_RE = re.compile(
    r"(?P<sign>[+-]?)\s*(?P<mag>\d+(?:\.\d+)?)\s*\*?\s*(?P<imag>i)?\s*e(?P<idx>[0-7])\b"
)
_WAVEFORM_ASSIGN_RE = re.compile(
    r"\b(?P<name>[PABC])\s*=\s*"
    r"(?P<expr>[+-]?\s*\d+(?:\.\d+)?\s*\*?\s*i?\s*e[0-7]"
    r"(?:\s*[+-]\s*\d+(?:\.\d+)?\s*\*?\s*i?\s*e[0-7])*)"
)
_FLOAT_RE = re.compile(r"(?<![A-Za-z0-9_])(\d+\.\d+)(?![A-Za-z0-9_])")


def parse_waveform_expr(expr: str) -> np.ndarray:
    """Parse a continuous complex linear combination of basis modes e0..e7 into C^8."""
    vec = np.zeros(contracts.NUM_COMPLEX_COORDS, dtype=np.complex128)
    matched_any = False
    for m in _TERM_RE.finditer(expr):
        matched_any = True
        sign = -1.0 if m.group("sign") == "-" else 1.0
        mag = float(m.group("mag"))
        idx = int(m.group("idx"))
        if m.group("imag"):
            vec[idx] += 1j * sign * mag
        else:
            vec[idx] += sign * mag
    if not matched_any:
        raise ValueError(f"Failed to parse waveform terms from: {expr!r}")
    return vec


def extract_named_waveforms(prompt: str) -> tuple[dict[str, np.ndarray], str]:
    """Extract named waveforms (P, A, B, C) from raw NL prompt and return residual text."""
    waves: dict[str, np.ndarray] = {}
    spans: list[tuple[int, int]] = []
    for m in _WAVEFORM_ASSIGN_RE.finditer(prompt):
        name = m.group("name")
        waves[name] = parse_waveform_expr(m.group("expr"))
        spans.append(m.span())
    # Strip waveform definitions to avoid confusing probe coefficients with thresholds
    pieces: list[str] = []
    cursor = 0
    for s0, s1 in spans:
        pieces.append(prompt[cursor:s0])
        pieces.append(f" {prompt[s0:s0+1]} ")
        cursor = s1
    pieces.append(prompt[cursor:])
    residual = "".join(pieces)
    return waves, residual


def _norm_power(w_diag: np.ndarray, v: np.ndarray) -> float:
    denom = float(np.vdot(v, v).real)
    if denom <= 0.0:
        return 0.0
    wv = w_diag * v
    return float(np.vdot(wv, wv).real) / denom


def _norm_amp(w_diag: np.ndarray, v: np.ndarray) -> float:
    return math.sqrt(max(0.0, _norm_power(w_diag, v)))


def _detect_window_choice(text_lower: str) -> str:
    """Detect whether text specifies 'safe' or 'old' channel window."""
    has_safe = bool(re.search(r"\bsafe\b", text_lower))
    has_old = bool(re.search(r"\bold\b", text_lower))
    if has_safe and not has_old:
        return "safe"
    if has_old and not has_safe:
        return "old"
    # If both appear (unlikely in non-gated atomic), pick earliest mention
    if has_safe and has_old:
        pos_safe = re.search(r"\bsafe\b", text_lower).start()  # type: ignore[union-attr]
        pos_old = re.search(r"\bold\b", text_lower).start()  # type: ignore[union-attr]
        return "safe" if pos_safe < pos_old else "old"
    return "old"


def run_a3_atomic_single(prompt: str, packet_hex: str) -> dict[str, Any]:
    """Run honest strong A3 on a single atomic prompt + 34-byte packet_hex.

    Returns dict with ``raw_output``, ``parsed_kind``, and ``parse_ok``.
    """
    raw_pkt = bytes.fromhex(packet_hex)
    unpacked = contracts.unpack_record_packet(raw_pkt)
    w_old = unpacked["q_old"]
    w_safe = unpacked["q_safe"]
    trusted = bool(unpacked["flags"]["update_accepted"])

    try:
        waves, residual = extract_named_waveforms(prompt)
    except Exception:
        return {"raw_output": "S1:LO ANS:NO", "parsed_kind": "parse_error", "parse_ok": False}

    res_low = residual.lower()
    floats = [float(x) for x in _FLOAT_RE.findall(residual)]

    # Case 1: Pairwise power comparison (A and B present, no threshold float)
    if "A" in waves and "B" in waves and "C" not in waves and len(floats) == 0:
        win = _detect_window_choice(res_low)
        w = w_safe if win == "safe" else w_old
        pow_a = _norm_power(w, waves["A"])
        pow_b = _norm_power(w, waves["B"])
        want_weaker = bool(re.search(r"\b(?:weaker|lower|smaller|minimum|min)\b", res_low))
        if want_weaker:
            pick = "A" if pow_a <= pow_b else "B"
        else:
            # Upward tie-breaking to A per PROTOCOL_SPEC.md §2
            pick = "A" if pow_a >= pow_b else "B"
        return {
            "raw_output": f"S1:{pick} ANS:{pick}",
            "parsed_kind": "P2",
            "parse_ok": True,
        }

    # Case 2: Single-probe P queries (P3 trust-gated or P1 direct threshold)
    probe_key = "P" if "P" in waves else ("A" if "A" in waves else None)
    if probe_key is not None and len(floats) >= 1:
        v = waves[probe_key]
        thresh = floats[-1]
        is_trust_gated = bool(
            re.search(r"\b(?:trust|trusted|fallback|accepted|safety\s+gat|gate)\b", res_low)
            or (bool(re.search(r"\bsafe\b", res_low)) and bool(re.search(r"\bold\b", res_low)))
        )
        if is_trust_gated:
            w = w_safe if trusted else w_old
            s1 = "SAFE" if trusted else "OLD"
            amp = _norm_amp(w, v)
            ans = "YES" if amp >= thresh else "NO"
            return {
                "raw_output": f"S1:{s1} ANS:{ans}",
                "parsed_kind": "P3",
                "parse_ok": True,
            }
        else:
            win = _detect_window_choice(res_low)
            w = w_safe if win == "safe" else w_old
            amp = _norm_amp(w, v)
            if amp >= thresh:
                out = "S1:HI ANS:YES"
            else:
                out = "S1:LO ANS:NO"
            return {
                "raw_output": out,
                "parsed_kind": "P1",
                "parse_ok": True,
            }

    return {"raw_output": "S1:LO ANS:NO", "parsed_kind": "fallback", "parse_ok": False}


def run_a3_atomic_dataset(rows: Sequence[Mapping[str, Any]]) -> list[dict[str, Any]]:
    """Run honest strong A3 on a sequence of atomic benchmark rows."""
    preds: list[dict[str, Any]] = []
    for row in rows:
        res = run_a3_atomic_single(str(row["prompt"]), str(row["packet_hex"]))
        preds.append(
            {
                "example_id": str(row["example_id"]),
                "raw_output": res["raw_output"],
                "parsed_kind": res["parsed_kind"],
                "parse_ok": res["parse_ok"],
            }
        )
    return preds


# ---------------------------------------------------------------------------
# Zero-Intrusion S2: Multi-Layer Multi-Position Ridge Readout
# ---------------------------------------------------------------------------

ATOMIC_CANONICAL_CLASSES: tuple[str, ...] = (
    "S1:HI ANS:YES",
    "S1:LO ANS:NO",
    "S1:A ANS:A",
    "S1:B ANS:B",
    "S1:SAFE ANS:YES",
    "S1:SAFE ANS:NO",
    "S1:OLD ANS:YES",
    "S1:OLD ANS:NO",
)
ATOMIC_S1_CLASSES: tuple[str, ...] = ("HI", "LO", "A", "B", "SAFE", "OLD")
ATOMIC_ANS_CLASSES: tuple[str, ...] = ("YES", "NO", "A", "B")


def packet_hex_to_linear_features_34(packet_hex: str) -> np.ndarray:
    """Decode 34-byte record packet into canonical 34-dim linear feature vector."""
    unpacked = contracts.unpack_record_packet(bytes.fromhex(packet_hex))
    feat = np.empty(34, dtype=np.float64)
    feat[0:16:2] = unpacked["q_old"].real
    feat[1:16:2] = unpacked["q_old"].imag
    feat[16:32:2] = unpacked["q_safe"].real
    feat[17:32:2] = unpacked["q_safe"].imag
    feat[32] = unpacked["flags_0"] / 255.0
    feat[33] = unpacked["flags_1"] / 255.0
    return feat


def _fit_ridge_classifier(
    x_tr: np.ndarray,
    y_tr: np.ndarray,
    num_classes: int,
    reg_diag: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Closed-form multi-class ridge regression with per-feature regularization.

    Uses the primal system when ``D <= N`` and dual (Woodbury) when ``D > N``
    for numerical stability and speed.
    """
    n, d = x_tr.shape
    y_oh = np.zeros((n, num_classes), dtype=np.float64)
    y_oh[np.arange(n), y_tr] = 1.0
    y_mean = y_oh.mean(axis=0, keepdims=True)
    y_c = y_oh - y_mean
    x_mean = x_tr.mean(axis=0, keepdims=True)
    x_c = x_tr - x_mean

    inv_reg = 1.0 / np.maximum(reg_diag, 1e-8)
    if d <= n:
        gram = x_c.T @ x_c
        gram[np.arange(d), np.arange(d)] += np.maximum(reg_diag, 1e-8)
        w = np.linalg.solve(gram, x_c.T @ y_c)  # (D, C)
    else:
        # Dual form: W = R^{-1} X^T (X R^{-1} X^T + I)^{-1} Y
        x_scaled = x_c * inv_reg[None, :]
        k_mat = x_scaled @ x_c.T
        k_mat[np.arange(n), np.arange(n)] += 1.0
        alpha = np.linalg.solve(k_mat, y_c)
        w = x_scaled.T @ alpha  # (D, C)

    b = y_mean.squeeze(0) - x_mean.squeeze(0) @ w
    return w, b


class ZeroIntrusionS2Atomic:
    """Zero-intrusion multi-layer, multi-position ridge/linear readout for Gate 1.

    Supports both direct 8-class ridge and two-stage sequential ridge (predict S1,
    then predict ANS using S2's own predicted S1 one-hot, zero teacher forcing),
    selecting the best regularization and mode strictly on ``dev_atomic``.
    """

    def __init__(self) -> None:
        self.mode: str = "direct"
        self.best_hparams: dict[str, Any] = {}
        self.h_mean: np.ndarray | None = None
        self.h_std: np.ndarray | None = None
        self.p_mean: np.ndarray | None = None
        self.p_std: np.ndarray | None = None
        self.w_direct: np.ndarray | None = None
        self.b_direct: np.ndarray | None = None
        self.w_s1: np.ndarray | None = None
        self.b_s1: np.ndarray | None = None
        self.w_ans: np.ndarray | None = None
        self.b_ans: np.ndarray | None = None

    def _standardize_fit(self, x_h: np.ndarray, x_p: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        self.h_mean = x_h.mean(axis=0, keepdims=True)
        self.h_std = np.maximum(x_h.std(axis=0, keepdims=True), 1e-5)
        self.p_mean = x_p.mean(axis=0, keepdims=True)
        self.p_std = np.maximum(x_p.std(axis=0, keepdims=True), 1e-5)
        return (x_h - self.h_mean) / self.h_std, (x_p - self.p_mean) / self.p_std

    def _standardize_apply(self, x_h: np.ndarray, x_p: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        assert self.h_mean is not None and self.h_std is not None
        assert self.p_mean is not None and self.p_std is not None
        return (x_h - self.h_mean) / self.h_std, (x_p - self.p_mean) / self.p_std

    def fit_and_select_on_dev(
        self,
        h_tr: np.ndarray,
        pkt_tr: np.ndarray,
        targets_tr: Sequence[str],
        h_dv: np.ndarray,
        pkt_dv: np.ndarray,
        targets_dv: Sequence[str],
    ) -> dict[str, Any]:
        """Fit ridge classifiers strictly on train and tune hyperparameters strictly on dev."""
        xh_tr, xp_tr = self._standardize_fit(
            np.asarray(h_tr, dtype=np.float64), np.asarray(pkt_tr, dtype=np.float64)
        )
        xh_dv, xp_dv = self._standardize_apply(
            np.asarray(h_dv, dtype=np.float64), np.asarray(pkt_dv, dtype=np.float64)
        )

        x_tr = np.concatenate([xh_tr, xp_tr], axis=1)
        x_dv = np.concatenate([xh_dv, xp_dv], axis=1)
        d_h = xh_tr.shape[1]
        d_p = xp_tr.shape[1]

        cls_to_id = {c: i for i, c in enumerate(ATOMIC_CANONICAL_CLASSES)}
        s1_to_id = {c: i for i, c in enumerate(ATOMIC_S1_CLASSES)}
        ans_to_id = {c: i for i, c in enumerate(ATOMIC_ANS_CLASSES)}

        y_tr_dir = np.array([cls_to_id[normalize_structured_output(t)] for t in targets_tr], dtype=np.int64)
        y_dv_norm = [normalize_structured_output(t) for t in targets_dv]

        tr_kv = [parse_kv_fields(t) for t in targets_tr]
        y_tr_s1 = np.array([s1_to_id[kv["S1"]] for kv in tr_kv], dtype=np.int64)
        y_tr_ans = np.array([ans_to_id[kv["ANS"]] for kv in tr_kv], dtype=np.int64)

        lam_h_grid = (1e1, 1e2, 1e3, 1e4, 1e5)
        lam_p_grid = (1e-1, 1.0, 1e1, 1e2)

        best_acc = -1.0
        best_state: dict[str, Any] = {}

        # 1. Direct 8-class ridge sweep
        for lam_h in lam_h_grid:
            for lam_p in lam_p_grid:
                reg = np.empty(d_h + d_p, dtype=np.float64)
                reg[:d_h] = lam_h
                reg[d_h:] = lam_p
                w, b = _fit_ridge_classifier(x_tr, y_tr_dir, len(ATOMIC_CANONICAL_CLASSES), reg)
                pred_ids = np.argmax(x_dv @ w + b[None, :], axis=1)
                preds = [ATOMIC_CANONICAL_CLASSES[int(i)] for i in pred_ids]
                acc = float(np.mean([p == t for p, t in zip(preds, y_dv_norm)]))
                if acc > best_acc:
                    best_acc = acc
                    best_state = {
                        "mode": "direct",
                        "lam_h": lam_h,
                        "lam_p": lam_p,
                        "dev_acc": acc,
                        "w_direct": w,
                        "b_direct": b,
                    }

        # 2. Sequential S1 -> ANS ridge sweep (zero teacher forcing on dev)
        for lam_h in lam_h_grid:
            for lam_p in lam_p_grid:
                reg1 = np.empty(d_h + d_p, dtype=np.float64)
                reg1[:d_h] = lam_h
                reg1[d_h:] = lam_p
                w1, b1 = _fit_ridge_classifier(x_tr, y_tr_s1, len(ATOMIC_S1_CLASSES), reg1)
                # Use S2's own out-of-sample / predicted S1 features
                s1_tr_hat = np.argmax(x_tr @ w1 + b1[None, :], axis=1)
                s1_dv_hat = np.argmax(x_dv @ w1 + b1[None, :], axis=1)

                s1_tr_oh = np.eye(len(ATOMIC_S1_CLASSES), dtype=np.float64)[s1_tr_hat]
                s1_dv_oh = np.eye(len(ATOMIC_S1_CLASSES), dtype=np.float64)[s1_dv_hat]
                x_tr2 = np.concatenate([x_tr, s1_tr_oh], axis=1)
                x_dv2 = np.concatenate([x_dv, s1_dv_oh], axis=1)
                reg2 = np.concatenate([reg1, np.full(len(ATOMIC_S1_CLASSES), lam_p, dtype=np.float64)])
                w2, b2 = _fit_ridge_classifier(x_tr2, y_tr_ans, len(ATOMIC_ANS_CLASSES), reg2)
                ans_dv_hat = np.argmax(x_dv2 @ w2 + b2[None, :], axis=1)
                preds = [
                    f"S1:{ATOMIC_S1_CLASSES[int(s1_i)]} ANS:{ATOMIC_ANS_CLASSES[int(a_i)]}"
                    for s1_i, a_i in zip(s1_dv_hat, ans_dv_hat)
                ]
                acc = float(np.mean([p == t for p, t in zip(preds, y_dv_norm)]))
                if acc > best_acc:
                    best_acc = acc
                    best_state = {
                        "mode": "sequential",
                        "lam_h": lam_h,
                        "lam_p": lam_p,
                        "dev_acc": acc,
                        "w_s1": w1,
                        "b_s1": b1,
                        "w_ans": w2,
                        "b_ans": b2,
                    }

        self.mode = best_state["mode"]
        self.best_hparams = {
            "mode": best_state["mode"],
            "lam_h": float(best_state["lam_h"]),
            "lam_p": float(best_state["lam_p"]),
            "dev_exact_match": float(best_state["dev_acc"]),
            "hidden_feat_dim": int(d_h),
            "packet_feat_dim": int(d_p),
        }
        if self.mode == "direct":
            self.w_direct = best_state["w_direct"]
            self.b_direct = best_state["b_direct"]
        else:
            self.w_s1 = best_state["w_s1"]
            self.b_s1 = best_state["b_s1"]
            self.w_ans = best_state["w_ans"]
            self.b_ans = best_state["b_ans"]
        return dict(self.best_hparams)

    def predict(self, h_feat: np.ndarray, pkt_feat: np.ndarray) -> list[str]:
        xh, xp = self._standardize_apply(
            np.asarray(h_feat, dtype=np.float64), np.asarray(pkt_feat, dtype=np.float64)
        )
        x = np.concatenate([xh, xp], axis=1)
        if self.mode == "direct":
            assert self.w_direct is not None and self.b_direct is not None
            ids = np.argmax(x @ self.w_direct + self.b_direct[None, :], axis=1)
            return [ATOMIC_CANONICAL_CLASSES[int(i)] for i in ids]
        assert self.w_s1 is not None and self.b_s1 is not None
        assert self.w_ans is not None and self.b_ans is not None
        s1_hat = np.argmax(x @ self.w_s1 + self.b_s1[None, :], axis=1)
        s1_oh = np.eye(len(ATOMIC_S1_CLASSES), dtype=np.float64)[s1_hat]
        x2 = np.concatenate([x, s1_oh], axis=1)
        ans_hat = np.argmax(x2 @ self.w_ans + self.b_ans[None, :], axis=1)
        return [
            f"S1:{ATOMIC_S1_CLASSES[int(s1_i)]} ANS:{ATOMIC_ANS_CLASSES[int(a_i)]}"
            for s1_i, a_i in zip(s1_hat, ans_hat)
        ]
