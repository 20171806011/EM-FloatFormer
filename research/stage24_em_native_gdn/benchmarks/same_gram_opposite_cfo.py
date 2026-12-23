"""Stage 24A Task A (`Same-Gram Opposite-CFO`) Information-Theoretic Separation Witness & DSP Baselines.

Implements Astra Section 8.1 verbatim:
  - Four bursts of length 512 placed at n_j = 512 + 2048 * j (j = 0, 1, 2, 3), i.e., block starts [4, 20, 36, 52].
  - Period-32 BPSK/QPSK pilot p[r] repeated identically across each 512-sample burst (16 exact periods).
  - Opposite-CFO pair x^+ and x^-:
        x^pm[n_j + r] = a_j * p[r] * exp(pm i * 2 * pi * k * (n_j + r) / 2048),   k in {1, ..., 31}.
  - Exact algebraic identity:
        conj(x^pm[n_i + r]) * x^pm[n_j + r]
          = conj(a_i) * a_j * |p[r]|^2 * exp(pm i * 2*pi*k * 2048*(j-i) / 2048)
          = conj(a_i) * a_j * |p[r]|^2
    ==> IDENTICAL half-window powers, IDENTICAL slot starts, IDENTICAL quantized Hermitian Gram table,
        IDENTICAL 352-token Qwen3.5-4B token IDs!
    ==> Acc_352 <= 50%, PairExact_352 == 0.0% for ANY deterministic decoder consuming the 352-token table!
  - Meanwhile, on raw IQ, simple lag-32 complex correlation C_32 = sum conj(x[n]) x[n+32] has
    Im(C_32) proportional to sin(pm 2*pi*k / 64) != 0 for all k in {1..31}, achieving 100.0% PairExact!

Also provides:
  - Blind lag-32 complex correlator DSP baseline (zero slot-start privilege)
  - Coherent maximum-likelihood CFO frequency-search DSP baseline
  - Low-SNR stress preview at SNR in {-5, -2.5, 0, +5} dB (Task B preview)
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import math
from pathlib import Path
import sys
from typing import Any, Sequence

import numpy as np

EMFF_REPO = Path(os.environ.get("EMFF_REPO_DIR", "."))
if str(EMFF_REPO) not in sys.path:
    sys.path.insert(0, str(EMFF_REPO))

from research.stage20_rcg_rnd.data_s20 import (  # noqa: E402
    BURST_LEN,
    PAGE_SAMPLES,
    SAMPLES_PER_BLOCK,
    canonicalize_state_and_aliases,
    extract_s20_operator_state,
    render_s20_struct_table,
)

TASK_A_SLOT_STARTS_SAMPLES: tuple[int, ...] = (512, 2560, 4608, 6656)
TASK_A_SLOT_STARTS_BLOCKS: tuple[int, ...] = (4, 20, 36, 52)
TASK_A_PILOT_PERIOD: int = 32
TASK_A_CFO_DENOM: int = 2048


@dataclass(frozen=True)
class OppositeCFOWitnessPair:
    """Paired (x_pos, x_neg) raw IQ pages sharing identical Stage 20 352-token Gram tables."""

    root_id: int
    k_cfo: int
    x_pos: np.ndarray  # complex64 [8192]
    x_neg: np.ndarray  # complex64 [8192]
    slot_coeffs: tuple[complex, ...]
    pilot_32: np.ndarray  # complex64 [32]
    cfo_rad_per_sample: float


def build_opposite_cfo_pair(
    *,
    root_id: int,
    k_cfo: int,
    seed: int = 24001,
) -> OppositeCFOWitnessPair:
    """Construct a mathematically guaranteed Same-Gram Opposite-CFO witness pair `(x_pos, x_neg)`.

    Uses unit-modulus period-32 pilot and well-separated Z4-friendly complex slot coefficients `a_j`
    so the quantized Stage 20 Gram state is strictly non-degenerate, far from integer rounding ties,
    and bit-for-bit identical between `+k_cfo` and `-k_cfo`.
    """
    if not (1 <= int(k_cfo) <= 31):
        raise ValueError(f"k_cfo must be in [1, 31] to avoid sin(2*pi*k/64)==0 aliasing, got {k_cfo}")

    rng = np.random.default_rng(int(seed) + 10_007 * int(root_id) + 31 * int(k_cfo))
    # Period-32 BPSK pilot with |p[r]| == 1 exactly
    pilot_bits = rng.choice(np.array([-1.0, 1.0], dtype=np.float64), size=TASK_A_PILOT_PERIOD)
    pilot_512 = np.tile(pilot_bits, BURST_LEN // TASK_A_PILOT_PERIOD)

    # Non-trivial slot amplitudes (in [1.2, 2.0], safely above energy_threshold=0.50) and distinct Z4-shifted phases
    # Chosen with rational-friendly phase offsets away from half-integer quantization boundaries
    base_phase = float(rng.uniform(0.0, 2.0 * math.pi))
    rel_angles = rng.choice(np.array([0.0, 0.35, 0.85, 1.45, 2.1, -1.25, -0.65]), size=4, replace=False)
    amps = rng.uniform(1.3, 1.9, size=4)
    slot_coeffs = tuple(complex(amps[j] * np.exp(1j * (base_phase + rel_angles[j]))) for j in range(4))

    omega = 2.0 * math.pi * float(k_cfo) / float(TASK_A_CFO_DENOM)
    x_pos = np.zeros(PAGE_SAMPLES, dtype=np.complex128)
    x_neg = np.zeros(PAGE_SAMPLES, dtype=np.complex128)
    r_idx = np.arange(BURST_LEN, dtype=np.float64)

    for j, n_j in enumerate(TASK_A_SLOT_STARTS_SAMPLES):
        t_abs = float(n_j) + r_idx
        carrier_pos = np.exp(+1j * omega * t_abs)
        carrier_neg = np.exp(-1j * omega * t_abs)
        x_pos[n_j : n_j + BURST_LEN] = slot_coeffs[j] * pilot_512 * carrier_pos
        x_neg[n_j : n_j + BURST_LEN] = slot_coeffs[j] * pilot_512 * carrier_neg

    return OppositeCFOWitnessPair(
        root_id=int(root_id),
        k_cfo=int(k_cfo),
        x_pos=x_pos.astype(np.complex64),
        x_neg=x_neg.astype(np.complex64),
        slot_coeffs=slot_coeffs,
        pilot_32=pilot_bits.astype(np.complex64),
        cfo_rad_per_sample=omega,
    )


def add_awgn_by_active_signal_power(
    x_clean: np.ndarray,
    snr_db: float,
    rng: np.random.Generator,
    active_mask: np.ndarray | None = None,
) -> np.ndarray:
    """Add circularly symmetric complex AWGN calibrated strictly to active burst signal power (Astra 8.2)."""
    xc = np.asarray(x_clean, dtype=np.complex128)
    if active_mask is None:
        active_mask = np.abs(xc) > 1e-9
    sig_pow = float(np.mean(np.abs(xc[active_mask]) ** 2))
    noise_pow = sig_pow / (10.0 ** (float(snr_db) / 10.0))
    sigma = math.sqrt(noise_pow / 2.0)
    noise = sigma * (rng.standard_normal(xc.shape) + 1j * rng.standard_normal(xc.shape))
    return (xc + noise).astype(np.complex64)


# ---------------------------------------------------------------------------
# Independent DSP Reference Baselines (Blind & Coherent ML)
# ---------------------------------------------------------------------------

def dsp_lag32_correlator_sign(page: np.ndarray, lag: int = TASK_A_PILOT_PERIOD) -> dict[str, Any]:
    """Completely prompt-blind, slot-start-blind lag-32 complex correlator.

    C_32 = sum_{n=0}^{L-lag-1} conj(x[n]) * x[n + lag].
    For period-32 pilot under CFO omega, Im(C_32) > 0 <=> +CFO, Im(C_32) < 0 <=> -CFO (for |32*omega| < pi).
    """
    x = np.asarray(page, dtype=np.complex128)
    c32 = complex(np.vdot(x[:-lag], x[lag:]))  # np.vdot conjugates first arg!
    pred = +1 if c32.imag >= 0.0 else -1
    est_omega = math.atan2(c32.imag, c32.real) / float(lag)
    return {
        "pred_sign": int(pred),
        "c32_real": float(c32.real),
        "c32_imag": float(c32.imag),
        "est_omega_rad_per_sample": float(est_omega),
    }


def dsp_coherent_ml_cfo_search(
    page: np.ndarray,
    *,
    period: int = TASK_A_PILOT_PERIOD,
    n_grid: int = 512,
) -> dict[str, Any]:
    """Prompt-blind coherent multi-patch ML frequency search over normalized patch CFO nu in (-0.5, +0.5).

    Reshapes the 8192-sample page into 256 patches of length 32, computes the coherent de-rotated
    sum across all patches after removing each candidate frequency nu = 32 * f / F_s, and maximizes
    coherent matched-filter energy sum_{r=0}^{31} |sum_{m=0}^{255} x[m, r] * exp(-i 2pi nu m)|^2
    (ignoring the ambiguous DC bin nu == 0).
    """
    x = np.asarray(page, dtype=np.complex128)
    n_patches = len(x) // period
    patches = x[: n_patches * period].reshape(n_patches, period)  # [256, 32]
    # Zero-padded FFT along patch axis (axis=0) computes exact coherent ML spectrum across `n_grid` frequencies!
    fft_n = max(int(n_grid), n_patches)
    spec = np.fft.fft(patches, n=fft_n, axis=0)            # [fft_n, 32]
    power = np.sum(np.abs(spec) ** 2, axis=1)              # [fft_n]
    freqs = np.fft.fftfreq(fft_n, d=1.0)                   # cycles per 32-sample patch in [-0.5, 0.5)
    # Exclude DC (nu=0) and Nyquist (-0.5) sign ambiguity
    valid = (np.abs(freqs) > 1e-9) & (np.abs(freqs) < 0.5 - 1e-9)
    idx_valid = np.flatnonzero(valid)
    best_idx = int(idx_valid[int(np.argmax(power[idx_valid]))])
    nu_hat = float(freqs[best_idx])
    pred = +1 if nu_hat >= 0.0 else -1
    return {
        "pred_sign": int(pred),
        "nu_hat_cycles_per_patch": nu_hat,
        "est_omega_rad_per_sample": float(2.0 * math.pi * nu_hat / float(period)),
        "peak_power": float(power[best_idx]),
    }


def _try_load_qwen35_tokenizer() -> tuple[Any | None, str | None]:
    """Load real local Qwen/Qwen3.5-4B tokenizer if cached (zero network access)."""
    snap = (
        Path.home()
        / ".cache"
        / "huggingface"
        / "hub"
        / "models--Qwen--Qwen3.5-4B"
        / "snapshots"
        / "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
    )
    tok_json = snap / "tokenizer.json"
    if not tok_json.is_file():
        return None, None
    try:
        from tokenizers import Tokenizer  # fast Rust HF tokenizers, zero transformers overhead!

        return Tokenizer.from_file(str(tok_json)), str(tok_json)
    except Exception:
        try:
            from transformers import AutoTokenizer

            return AutoTokenizer.from_pretrained(str(snap), local_files_only=True), str(snap)
        except Exception:
            return None, None


def _encode_ids(tok: Any, text: str) -> list[int]:
    if hasattr(tok, "encode"):
        out = tok.encode(text)
        if hasattr(out, "ids"):
            return list(out.ids)
        return list(out)
    raise TypeError(f"Unsupported tokenizer type: {type(tok)}")


def run_task_a_witness_audit(
    *,
    k_values: Sequence[int] = tuple(range(1, 32)),
    roots_per_k: int = 2,
    seed: int = 24001,
    snr_sweep_db: Sequence[float] = (-5.0, -2.5, 0.0, 5.0),
) -> dict[str, Any]:
    """Execute full Task A separation audit + real Qwen3.5-4B 352-token check + DSP baselines."""
    tok, tok_path = _try_load_qwen35_tokenizer()

    total_pairs = 0
    exact_state_matches = 0
    exact_table_matches = 0
    exact_token_id_matches = 0
    token_lengths: set[int] = set()
    detected_4_slots = 0
    block_starts_matched = 0

    lag32_page_hits = 0
    lag32_pair_hits = 0
    ml_page_hits = 0
    ml_pair_hits = 0

    mismatches: list[dict[str, Any]] = []
    sample_witness: dict[str, Any] | None = None

    for k in k_values:
        for r in range(int(roots_per_k)):
            root_id = (int(k) - 1) * int(roots_per_k) + r
            pair = build_opposite_cfo_pair(root_id=root_id, k_cfo=int(k), seed=seed)
            total_pairs += 1

            st_pos_raw = extract_s20_operator_state(pair.x_pos, mode="full")
            st_neg_raw = extract_s20_operator_state(pair.x_neg, mode="full")
            st_pos, _, _ = canonicalize_state_and_aliases(st_pos_raw)
            st_neg, _, _ = canonicalize_state_and_aliases(st_neg_raw)
            tbl_pos = render_s20_struct_table(st_pos)
            tbl_neg = render_s20_struct_table(st_neg)

            if st_pos.num_detected == 4 and st_neg.num_detected == 4:
                detected_4_slots += 1
            starts_pos = tuple(row[1] for row in st_pos.slot_rows)
            starts_neg = tuple(row[1] for row in st_neg.slot_rows)
            if starts_pos == TASK_A_SLOT_STARTS_BLOCKS and starts_neg == TASK_A_SLOT_STARTS_BLOCKS:
                block_starts_matched += 1

            state_eq = (
                st_pos.slot_rows == st_neg.slot_rows
                and st_pos.pair_rows == st_neg.pair_rows
                and st_pos.state_sha256 == st_neg.state_sha256
            )
            tbl_eq = tbl_pos == tbl_neg
            if state_eq:
                exact_state_matches += 1
            if tbl_eq:
                exact_table_matches += 1

            tok_eq: bool | None = None
            tok_len: int | None = None
            if tok is not None:
                ids_pos = _encode_ids(tok, tbl_pos)
                ids_neg = _encode_ids(tok, tbl_neg)
                tok_len = len(ids_pos)
                token_lengths.add(tok_len)
                tok_eq = ids_pos == ids_neg
                if tok_eq:
                    exact_token_id_matches += 1

            if not (state_eq and tbl_eq and (tok_eq is None or tok_eq)):
                mismatches.append(
                    {
                        "root_id": root_id,
                        "k_cfo": int(k),
                        "state_eq": state_eq,
                        "tbl_eq": tbl_eq,
                        "tok_eq": tok_eq,
                        "pos_pairs": st_pos.pair_rows,
                        "neg_pairs": st_neg.pair_rows,
                    }
                )

            # DSP baselines on noiseless raw IQ witness
            d_pos = dsp_lag32_correlator_sign(pair.x_pos)
            d_neg = dsp_lag32_correlator_sign(pair.x_neg)
            h_pos = d_pos["pred_sign"] == +1
            h_neg = d_neg["pred_sign"] == -1
            lag32_page_hits += int(h_pos) + int(h_neg)
            lag32_pair_hits += int(h_pos and h_neg)

            m_pos = dsp_coherent_ml_cfo_search(pair.x_pos)
            m_neg = dsp_coherent_ml_cfo_search(pair.x_neg)
            mh_pos = m_pos["pred_sign"] == +1
            mh_neg = m_neg["pred_sign"] == -1
            ml_page_hits += int(mh_pos) + int(mh_neg)
            ml_pair_hits += int(mh_pos and mh_neg)

            if sample_witness is None and int(k) == 7 and r == 0:
                sample_witness = {
                    "root_id": root_id,
                    "k_cfo": int(k),
                    "state_sha256": st_pos.state_sha256,
                    "table_sha256": hashlib.sha256(tbl_pos.encode("utf-8")).hexdigest(),
                    "table_token_len": tok_len,
                    "slot_starts_blocks": list(starts_pos),
                    "lag32_pos_imag": round(d_pos["c32_imag"], 3),
                    "lag32_neg_imag": round(d_neg["c32_imag"], 3),
                    "ml_pos_nu_hat": round(m_pos["nu_hat_cycles_per_patch"], 6),
                    "ml_neg_nu_hat": round(m_neg["nu_hat_cycles_per_patch"], 6),
                    "true_nu": round(32.0 * float(k) / float(TASK_A_CFO_DENOM), 6),
                }

    # Low-SNR preview (Task B calibration preview using continuous random CFO |nu| < 0.5)
    snr_preview: dict[str, Any] = {}
    rng_snr = np.random.default_rng(int(seed) + 777_001)
    n_snr_pairs = 64
    for snr_db in snr_sweep_db:
        l32_hits = 0
        ml_hits = 0
        for idx in range(n_snr_pairs):
            k_cfo = int(rng_snr.integers(1, 32))
            pair = build_opposite_cfo_pair(root_id=10_000 + idx, k_cfo=k_cfo, seed=seed)
            for sgn, x_clean in ((+1, pair.x_pos), (-1, pair.x_neg)):
                x_noisy = add_awgn_by_active_signal_power(x_clean, float(snr_db), rng_snr)
                if dsp_lag32_correlator_sign(x_noisy)["pred_sign"] == sgn:
                    l32_hits += 1
                if dsp_coherent_ml_cfo_search(x_noisy)["pred_sign"] == sgn:
                    ml_hits += 1
        snr_preview[f"snr_{snr_db:+.1f}dB"] = {
            "pages": 2 * n_snr_pairs,
            "lag32_acc": round(l32_hits / float(2 * n_snr_pairs), 4),
            "coherent_ml_acc": round(ml_hits / float(2 * n_snr_pairs), 4),
        }

    gate1_witness_passed = (
        total_pairs > 0
        and exact_state_matches == total_pairs
        and exact_table_matches == total_pairs
        and detected_4_slots == total_pairs
        and block_starts_matched == total_pairs
        and (tok is None or (exact_token_id_matches == total_pairs and token_lengths == {352}))
        and lag32_pair_hits == total_pairs
        and ml_pair_hits == total_pairs
    )

    return {
        "gate1_witness_passed": gate1_witness_passed,
        "total_pairs": total_pairs,
        "total_pages": 2 * total_pairs,
        "k_range": [min(k_values), max(k_values)],
        "detected_4_slots": f"{detected_4_slots}/{total_pairs}",
        "block_starts_exact_4_20_36_52": f"{block_starts_matched}/{total_pairs}",
        "exact_quantized_state_matches": f"{exact_state_matches}/{total_pairs}",
        "exact_rendered_table_matches": f"{exact_table_matches}/{total_pairs}",
        "tokenizer_loaded": tok is not None,
        "tokenizer_path": tok_path,
        "exact_qwen35_token_id_matches": f"{exact_token_id_matches}/{total_pairs}" if tok is not None else None,
        "observed_table_token_lengths": sorted(token_lengths),
        "theoretical_352tok_upper_bound_acc": 0.50,
        "theoretical_352tok_deterministic_pair_exact": 0.00,
        "dsp_lag32_noiseless_page_acc": lag32_page_hits / float(2 * total_pairs),
        "dsp_lag32_noiseless_pair_exact": lag32_pair_hits / float(total_pairs),
        "dsp_coherent_ml_noiseless_page_acc": ml_page_hits / float(2 * total_pairs),
        "dsp_coherent_ml_noiseless_pair_exact": ml_pair_hits / float(total_pairs),
        "sample_witness": sample_witness,
        "low_snr_dsp_preview": snr_preview,
        "mismatches_count": len(mismatches),
        "mismatches_head": mismatches[:3],
    }
