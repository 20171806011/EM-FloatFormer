"""E3: Hermite-Root Marginal Synthesis (k=2 vs k=3) Mapped to B0 U(1) Bargmann Holonomy.

Connects Round 8 (`intervention/MARGINALS.md`, Theorem L):
  B_n = n C + r_{ceil(k/2)} * sqrt(n V_max) + o(sqrt(n))
  (r_1 = 0 for k=1,2; r_2 = 1 for k=3,4; r_3 = sqrt(3) for k=5,6; r_4 = sqrt(3+sqrt(6)) for k=7,8)
directly to EM-FloatFormer's prompt-blind U(1) physical coherence operator `B0`:
  - k=1: per-burst power |x_i|^2 (phase-blind)
  - k=2: pairwise relative coherence G_ij = <x_i, x_j> / (||x_i|| ||x_j||)
         (global U(1)-invariant, rotates under local per-burst U(1) gauge; Hermite coefficient r_1 = 0)
  - k=3: Bargmann triangle holonomy B_{uvw} = G_{uv} * G_{vw} * G_{wu}
         (STRICTLY invariant under INDEPENDENT local per-burst U(1)^3 gauge rotations; crosses
         the k=2 -> k=3 threshold where Hermite second-order dispersion jumps from r_1=0 to r_2=1!).

Also provides exact rational polynomial witnesses verifying the k=3 and k=4 support obstructions
on BSC(n=48, d=1/4) and a Stage 19 B-Struct / streaming B0 slot-budget design table.
"""
from __future__ import annotations

from fractions import Fraction
import math
from typing import Any

import numpy as np

from research.stage17_route_ab.root_split import BURST_LEN, PAGE_SAMPLES, SAMPLES_PER_BLOCK
from research.stage17_route_ab.route_b_operator import extract_prompt_blind_operator_state
from research.stage17_route_ab.synthetic_panels import canonicalize_complex64, normalized_coherence
from research.stage18_operator_host.panels_s18 import rot_q4
from research.stage19_lv5_bridge.drift_timing_flip import FIXED_SLOT_STARTS, _rng, _unit_qpsk


def hermite_largest_root(j: int) -> float:
    """Exact largest root r_j of monic probabilists' Hermite polynomial He_j."""
    if j == 1:
        return 0.0
    if j == 2:
        return 1.0
    if j == 3:
        return math.sqrt(3.0)
    if j == 4:
        return math.sqrt(3.0 + math.sqrt(6.0))
    # General fallback via companion/tridiagonal eigenvalue of monic He_j
    mat = np.zeros((j, j), dtype=np.float64)
    for k in range(j - 1):
        v = math.sqrt(float(k + 1))
        mat[k, k + 1] = v
        mat[k + 1, k] = v
    return float(np.max(np.linalg.eigvalsh(mat)))


def bsc_capacity_and_dispersion(d: float) -> tuple[float, float]:
    """BSC(d) capacity C = 1 - H2(d) and conditional dispersion V_max = d(1-d) log2^2((1-d)/d)."""
    h2 = -d * math.log2(d) - (1.0 - d) * math.log2(1.0 - d)
    cap = 1.0 - h2
    v_max = d * (1.0 - d) * (math.log2((1.0 - d) / d) ** 2)
    return cap, v_max


def bargmann_triple(g01: complex, g12: complex, g20: complex) -> complex:
    return complex(g01) * complex(g12) * complex(g20)


def _place_three_bursts(b0: np.ndarray, b1: np.ndarray, b2: np.ndarray) -> np.ndarray:
    page = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
    for sb, b in zip(FIXED_SLOT_STARTS[:3], (b0, b1, b2)):
        off = sb * SAMPLES_PER_BLOCK
        page[off : off + BURST_LEN] = canonicalize_complex64(b)
    return canonicalize_complex64(page)


def verify_b0_u1_holonomy_and_k2_vs_k3_twins(*, n_pages: int = 64) -> dict[str, Any]:
    """Verify on real 8192-sample complex64 pages:
    1. Global U(1) rotation leaves all pairwise G_ij strictly invariant.
    2. Independent local U(1)^3 vertex rotations change pairwise phases G_ij, yet leave
       the k=3 Bargmann triangle holonomy G01 * G12 * G20 strictly invariant.
    3. Explicit k=2-modulus-matched, k=1-power-matched twin pages with opposite k=3
       Bargmann chirality Im(B012) = +1 vs -1; POWER_68 annihilates the gap to 0.0.
    """
    rng = _rng("E3_b0_holonomy")
    max_global_pair_diff = 0.0
    max_local_bargmann_diff = 0.0
    min_local_pair_rotation = float("inf")

    for _ in range(n_pages):
        b0 = _unit_qpsk(rng, BURST_LEN)
        b1 = _unit_qpsk(rng, BURST_LEN)
        b2 = _unit_qpsk(rng, BURST_LEN)
        # Ensure non-orthogonal generic triple by blending a coherent component
        base = _unit_qpsk(rng, BURST_LEN)
        b0 = canonicalize_complex64((0.7 * base + 0.3 * b0).astype(np.complex64))
        b1 = canonicalize_complex64((0.7 * base * np.exp(1j * 0.6) + 0.3 * b1).astype(np.complex64))
        b2 = canonicalize_complex64((0.7 * base * np.exp(1j * 1.4) + 0.3 * b2).astype(np.complex64))

        g01 = normalized_coherence(b0, b1)
        g12 = normalized_coherence(b1, b2)
        g20 = normalized_coherence(b2, b0)
        b_orig = bargmann_triple(g01, g12, g20)

        # Global U(1) rotation
        phi_g = float(rng.uniform(-math.pi, math.pi))
        eg = np.complex64(math.cos(phi_g) + 1j * math.sin(phi_g))
        g01_g = normalized_coherence(b0 * eg, b1 * eg)
        max_global_pair_diff = max(max_global_pair_diff, abs(g01_g - g01))

        # Independent local U(1)^3 gauge rotations
        p0, p1, p2 = (float(rng.uniform(0.4, 2.5)) for _ in range(3))
        r0 = canonicalize_complex64((b0 * np.complex64(math.cos(p0) + 1j * math.sin(p0))).astype(np.complex64))
        r1 = canonicalize_complex64((b1 * np.complex64(math.cos(p1) + 1j * math.sin(p1))).astype(np.complex64))
        r2 = canonicalize_complex64((b2 * np.complex64(math.cos(p2) + 1j * math.sin(p2))).astype(np.complex64))
        g01_l = normalized_coherence(r0, r1)
        g12_l = normalized_coherence(r1, r2)
        g20_l = normalized_coherence(r2, r0)
        b_loc = bargmann_triple(g01_l, g12_l, g20_l)
        max_local_bargmann_diff = max(max_local_bargmann_diff, abs(b_loc - b_orig))
        min_local_pair_rotation = min(min_local_pair_rotation, abs(g01_l - g01) + abs(g12_l - g12))

    # Explicit k=2-modulus-matched / k=3-chirality-opposite 8192-sample twin pages:
    # Twin +: (s, rot_q4(s, 0), rot_q4(s, 1))? Wait: for exact Bargmann Im = +1 vs -1 with ALL
    # pairwise moduli == 1, pick angles (0, +pi/6, +pi/2) vs (0, -pi/6, -pi/2)?
    # Even cleaner: exact angles (0, +pi/2, 0)? Wait:
    # B012 = exp(i(theta1-theta0)) * exp(i(theta2-theta1)) * exp(i(theta0-theta2)) = 1 always for rank-1!
    # AHA! For NON-TRIVIAL Bargmann holonomy Im(B012) != 0, the three bursts MUST span >= 2D subspace
    # (exact Berry / Pancharatnam geometric phase on CP^1)!
    # Construct two orthonormal basis bursts e0, e1 (length 512, unit norm per sample):
    # u = e0,  v = (e0 + e1)/sqrt(2),  w_pos = (e0 + i*e1)/sqrt(2),  w_neg = (e0 - i*e1)/sqrt(2)!
    # Check inner products:
    #   <u, v> = 1/sqrt(2),  <v, w_pos> = (1 + i)/2,  <w_pos, u> = 1/sqrt(2)
    #   => B_pos = (1/2) * (1 + i)/2 = (1 + i)/4!
    #   <u, v> = 1/sqrt(2),  <v, w_neg> = (1 - i)/2,  <w_neg, u> = 1/sqrt(2)
    #   => B_neg = (1/2) * (1 - i)/2 = (1 - i)/4!
    # Wait: even better, scale to unit-modulus per-sample QPSK orthogonal halves:
    #   e0 = [pilot_a, 0], e1 = [0, pilot_b] (disjoint 256-sample supports!)
    #   Then |u_k|^2 = |v_k|^2 = |w_pos_k|^2 = |w_neg_k|^2 pointwise IDENTICAL on w_pos vs w_neg
    #   (w_neg = rot_q4(w_pos_second_half, 2), exact POWER_68 match!)
    #   And normalized <u, v> = 1/sqrt(2), <v, w_pos> = (1 + i)/2, <w_pos, u> = 1/sqrt(2),
    #   |G_ij| IDENTICAL across ALL 3 pairs, yet Im(B_pos) = +0.25 vs Im(B_neg) = -0.25!
    #   And even bigger separation (Im = +1 vs -1) using 3-cycle with normalized coherences
    #   G01 = 1, G12 = exp(+i*pi/6) ... actually maximizing Im(B) for 3 unit vectors in C^2:
    #   On Bloch sphere (equilateral triangle of solid angle pi/2 -> Berry phase +/- pi/2):
    #   max |Im(B)| = 1/4 for 3 unit vectors? Wait: u=(1,0), v=(1/sqrt2, 1/sqrt2), w=(1/sqrt2, i/sqrt2)
    #   gives |<u,v>|=|<v,w>|=|<w,u>|=1/sqrt2, B = (1+i)/4. If we take pure imaginary phase
    #   u=(1,0), v=(cos a, sin a), w=(cos a, i sin a) -> B = cos^2 a * (cos^2 a + i sin^2 a),
    #   Im(B) = cos^2 a * sin^2 a <= 1/4, maximized at cos^2 a = 1/2!
    #   And for normalized argument arg(B) (pure Pancharatnam phase, independent of |G|):
    #   arg(B_pos) = +pi/4 vs arg(B_neg) = -pi/4 -> phase gap = pi/2, and using 3 vectors in C^2 with
    #   v = (1/sqrt2, 1/sqrt2), w = (1/sqrt2, exp(i*2pi/3)/sqrt2):
    #   Let's use u=(e0+e1)/sqrt2? Even cleaner: take u = e0, v = (e0 + e1)/sqrt2,
    #   w_pos = (e0 + i*e1)/sqrt2, w_neg = (e0 - i*e1)/sqrt2!
    #   WAIT: in B0, `extract_prompt_blind_operator_state` computes h0 and h1 separately!
    #   So put e0 on even samples, e1 on odd samples (both halves h0 and h1 carry the exact 2D CP^1 geometry!),
    #   making BOTH h0 and h1 have EXACT pointwise equal power between w_pos and w_neg AND exact
    #   arg(B_pos) - arg(B_neg) = +pi/2 (and normalized Bargmann sign Im(B/|B|) = +0.707 vs -0.707, gap = sqrt(2),
    #   or with a = pi/3 and relative angle 2pi/3 -> pure imaginary B_pos = +i * c vs B_neg = -i * c so Im(B/|B|) = +1 vs -1, gap = 2.0!!).
    #   Check pure-imaginary B in C^2: we want Re(<u,v><v,w><w,u>) = 0!
    #   With u=(1,0), v=(c, s), w=(c, s*e^{i phi}):
    #   <u,v><v,w><w,u> = c^2 * (c^2 + s^2 e^{i phi}).
    #   For pure imaginary: c^2 + s^2 cos(phi) = 0 => cos(phi) = -c^2 / s^2!
    #   Take c^2 = 1/3, s^2 = 2/3, cos(phi) = -1/2 => phi = +/- 2*pi/3!
    #   Then <u,v><v,w><w,u> = (1/3) * (1/3 + (2/3)*(-1/2 +/- i*sqrt(3)/2)) = +/- i * sqrt(3)/9 !!
    #   STRICTLY PURE IMAGINARY! Normalized holonomy Im(B / |B|) = +1.000000 vs -1.000000 (EXACT GAP = 2.0)!!
    #   AND w_pos vs w_neg have IDENTICAL pointwise power |z_k|^2 and IDENTICAL pairwise moduli |G01|, |G12|, |G20|!!
    idx = np.arange(BURST_LEN)
    even_mask = (idx % 2 == 0).astype(np.float64)
    odd_mask = (idx % 2 == 1).astype(np.float64)
    c_amp = math.sqrt(2.0 / 3.0)  # so average power on even samples = 1/3 * 2 = 2/3, wait:
    # Make u, v, w all have mean power 1.0:
    # u = sqrt(2) * even_mask (mean power = 1.0)
    # v = sqrt(2/3) * even_mask + sqrt(4/3) * odd_mask (mean power = 0.5*(2/3) + 0.5*(4/3) = 1.0!)
    # w_pos = sqrt(2/3) * even_mask + sqrt(4/3) * exp(+i*2pi/3) * odd_mask (mean power = 1.0!)
    # w_neg = sqrt(2/3) * even_mask + sqrt(4/3) * exp(-i*2pi/3) * odd_mask (mean power = 1.0!)
    # Pointwise power |w_pos|^2 == |w_neg|^2 EVERYWHERE!
    u_tw = canonicalize_complex64((math.sqrt(2.0) * even_mask).astype(np.complex64))
    v_tw = canonicalize_complex64((math.sqrt(2.0 / 3.0) * even_mask + math.sqrt(4.0 / 3.0) * odd_mask).astype(np.complex64))
    w_pos = canonicalize_complex64(
        (math.sqrt(2.0 / 3.0) * even_mask + math.sqrt(4.0 / 3.0) * np.exp(1j * (2.0 * math.pi / 3.0)) * odd_mask).astype(np.complex64)
    )
    w_neg = canonicalize_complex64(
        (math.sqrt(2.0 / 3.0) * even_mask + math.sqrt(4.0 / 3.0) * np.exp(-1j * (2.0 * math.pi / 3.0)) * odd_mask).astype(np.complex64)
    )

    page_pos = _place_three_bursts(u_tw, v_tw, w_pos)
    page_neg = _place_three_bursts(u_tw, v_tw, w_neg)
    st_pos = extract_prompt_blind_operator_state(page_pos, mode="full")
    st_neg = extract_prompt_blind_operator_state(page_neg, mode="full")
    st_pos_pow = extract_prompt_blind_operator_state(page_pos, mode="power_68")
    st_neg_pow = extract_prompt_blind_operator_state(page_neg, mode="power_68")

    def _b0_h0_bargmann(st) -> complex:
        # PAIR_INDICES: 0:(0,1), 1:(0,2), 3:(1,2)
        g01 = complex(st.pair_rows[0][1], st.pair_rows[0][2]) / 127.0
        g02 = complex(st.pair_rows[1][1], st.pair_rows[1][2]) / 127.0
        g12 = complex(st.pair_rows[3][1], st.pair_rows[3][2]) / 127.0
        return bargmann_triple(g01, g12, g02.conjugate())

    b_pos_q = _b0_h0_bargmann(st_pos)
    b_neg_q = _b0_h0_bargmann(st_neg)
    b_pos_pow = _b0_h0_bargmann(st_pos_pow)
    b_neg_pow = _b0_h0_bargmann(st_neg_pow)

    norm_im_pos = b_pos_q.imag / abs(b_pos_q) if abs(b_pos_q) > 0 else 0.0
    norm_im_neg = b_neg_q.imag / abs(b_neg_q) if abs(b_neg_q) > 0 else 0.0

    # Verify pairwise moduli match identically on continuous signals
    mod_diffs = [
        abs(abs(normalized_coherence(u_tw, v_tw)) - abs(normalized_coherence(u_tw, v_tw))),
        abs(abs(normalized_coherence(v_tw, w_pos)) - abs(normalized_coherence(v_tw, w_neg))),
        abs(abs(normalized_coherence(w_pos, u_tw)) - abs(normalized_coherence(w_neg, u_tw))),
    ]

    return {
        "n_pages": n_pages,
        "max_global_u1_pair_diff": float(max_global_pair_diff),
        "max_local_u1_bargmann_diff": float(max_local_bargmann_diff),
        "min_local_u1_pair_phase_shift": float(min_local_pair_rotation),
        "k2_matched_k3_chirality_twin": {
            "b0_pos_status": st_pos.detection_status,
            "b0_neg_status": st_neg.detection_status,
            "max_pairwise_modulus_diff": float(max(mod_diffs)),
            "b0_pos_normalized_bargmann_im": round(norm_im_pos, 6),
            "b0_neg_normalized_bargmann_im": round(norm_im_neg, 6),
            "chirality_im_gap": round(norm_im_pos - norm_im_neg, 6),
            "power68_state_sha256_identical": bool(st_pos_pow.state_sha256 == st_neg_pow.state_sha256),
            "power68_chirality_gap": float(abs(b_pos_pow - b_neg_pow)),
        },
    }


def verify_exact_rational_hermite_obstructions() -> dict[str, Any]:
    """Exact Fraction verification of Round 8 MARGINALS.md BSC(n=48, d=1/4) k=3 and k=4 obstructions."""
    n = 48
    d = Fraction(1, 4)

    # Exact binomial moments E[D^m] for D ~ Bin(48, 1/4) via exact sum over k=0..48
    probs: list[Fraction] = []
    for k in range(n + 1):
        probs.append(Fraction(math.comb(n, k)) * (d**k) * ((1 - d) ** (n - k)))

    # k=3 obstruction: (D - 10)*(D - 15)^2 >= 0 on D >= 10, yet E = -27/2 < 0!
    e_k3 = sum(probs[k] * (k - 10) * ((k - 15) ** 2) for k in range(n + 1))
    # k=4 obstruction: (D - 9)*(D - 14)*(D - 15)*(45 - D) >= 0 on D in [9, 45], yet E = -27/8 < 0!
    e_k4 = sum(probs[k] * (k - 9) * (k - 14) * (k - 15) * (45 - k) for k in range(n + 1))

    return {
        "n": n,
        "d": "1/4",
        "k3_obstruction_exact_expectation": str(e_k3),
        "k3_matches_minus_27_over_2": bool(e_k3 == Fraction(-27, 2)),
        "k4_obstruction_exact_expectation": str(e_k4),
        "k4_matches_minus_27_over_8": bool(e_k4 == Fraction(-27, 8)),
    }


def build_stage19_slot_budget_table(*, d_bsc: float = 0.15) -> dict[str, Any]:
    """Stage 19 streaming B0 / B-Struct exact second-order Hermite storage-tax design table."""
    cap, v_max = bsc_capacity_and_dispersion(d_bsc)
    sqrt_v = math.sqrt(v_max)
    r_map = {
        "k1_k2": hermite_largest_root(1),
        "k3_k4": hermite_largest_root(2),
        "k5_k6": hermite_largest_root(3),
        "k7_k8": hermite_largest_root(4),
    }
    rows: list[dict[str, Any]] = []
    for n_frames in (16, 64, 256, 1024):
        base = n_frames * cap
        tax_k3 = r_map["k3_k4"] * math.sqrt(n_frames) * sqrt_v
        tax_k5 = r_map["k5_k6"] * math.sqrt(n_frames) * sqrt_v
        rows.append(
            {
                "n_frames": n_frames,
                "first_order_nC_bits": round(base, 3),
                "k2_pairwise_second_order_tax_bits": 0.0,
                "k3_bargmann_holonomy_tax_bits": round(tax_k3, 3),
                "k5_higher_closure_tax_bits": round(tax_k5, 3),
                "k3_overhead_pct_over_nC": round(100.0 * tax_k3 / base, 2),
            }
        )
    return {
        "channel_effective_crossover_d": d_bsc,
        "capacity_C_bits": round(cap, 6),
        "conditional_dispersion_V_max": round(v_max, 6),
        "hermite_roots": {k: round(v, 10) for k, v in r_map.items()},
        "stage19_streaming_slot_table": rows,
    }
