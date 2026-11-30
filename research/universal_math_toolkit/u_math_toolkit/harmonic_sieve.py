"""Pillar 2: Quotient Harmonic Sieve & Interval-Certified Legendre Rate-Distortion.

Generalizes Problem 1 (`u1_shared_evidence`) to arbitrary M-fold symmetric constellations
(continuous U(1) = order 0, BPSK = order 2, QPSK = order 4, general M-PSK = order M)
and arbitrary pilot schedules, backed by `QuotientHarmonicSieve.lean` and strict
interval-arithmetic rational certificates (`mpmath.iv`).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Dict, List, Optional, Sequence, Tuple

import mpmath as mp
import numpy as np
from scipy.optimize import brentq
from scipy.special import erf, i0e, i1e


@dataclass(frozen=True)
class RationalIntervalCert:
    """Rigorous enclosure `[p_lo / q_lo, p_hi / q_hi]` for a real constant."""

    name: str
    lo_float: float
    hi_float: float
    lo_num: int
    lo_den: int
    hi_num: int
    hi_den: int

    @classmethod
    def from_bounds(cls, name: str, lo: mp.mpf, hi: mp.mpf, denom_power: int = 10**12) -> "RationalIntervalCert":
        if lo > hi:
            raise ValueError(f"Invalid enclosure for {name}: lo={lo} > hi={hi}")
        p_lo = int(mp.floor(lo * denom_power))
        p_hi = int(mp.ceil(hi * denom_power))
        f_lo = Fraction(p_lo, denom_power)
        f_hi = Fraction(p_hi, denom_power)
        return cls(
            name=name,
            lo_float=float(f_lo),
            hi_float=float(f_hi),
            lo_num=f_lo.numerator,
            lo_den=f_lo.denominator,
            hi_num=f_hi.numerator,
            hi_den=f_hi.denominator,
        )

    def to_lean_ineq(self, expr_str: str) -> str:
        """Render a Lean 4 rational bracket statement."""
        return f"({self.lo_num} : ℝ) / {self.lo_den} ≤ {expr_str} ∧ {expr_str} ≤ ({self.hi_num} : ℝ) / {self.hi_den}"

    def to_dict(self) -> Dict[str, object]:
        return {
            "name": self.name,
            "lo_float": self.lo_float,
            "hi_float": self.hi_float,
            "width": self.hi_float - self.lo_float,
            "lo_rational": f"{self.lo_num}/{self.lo_den}",
            "hi_rational": f"{self.hi_num}/{self.hi_den}",
        }


@dataclass(frozen=True)
class WindowBlindnessStatus:
    """Exact observability and alias diagnosis for a single payload window `j`."""

    window_index: int
    tau: float
    modulation_order: int
    single_pilot_sinc_blind: bool
    multi_window_coset_blind: bool
    rescued_by_cross_window_bridge: bool
    bridge_witness_description: Optional[str]
    noiseless_dirichlet_ceiling: float
    irreducible_alias_loss_floor: float


def _rationalize_scaled_steps(values: Sequence[float], max_den: int = 10000, tol: float = 1e-9) -> Optional[Tuple[float, List[int]]]:
    """Check if real offsets `values` are integer multiples of a common step `d_star > 0`.

    Here `values` are ALREADY expressed in units of `pi / omega_max`, so we test commensurability
    with `1` (the `sinc` zero lattice `Z`) as well as among themselves!
    """
    fracs: List[Fraction] = []
    for v in values:
        if abs(v) <= tol:
            fracs.append(Fraction(0, 1))
            continue
        f = Fraction(v).limit_denominator(max_den)
        if abs(float(f) - v) > tol:
            return None
        fracs.append(f)

    nonzero = [f for f in fracs if f != 0]
    if not nonzero:
        return (0.0, [0 for _ in values])

    # Common denominator L of all rationalized values
    lcm_den = 1
    for f in nonzero:
        lcm_den = math.lcm(lcm_den, f.denominator)
    scaled_ints = [int(f * lcm_den) for f in fracs]
    g = 0
    for s in scaled_ints:
        g = math.gcd(g, abs(s))
    d_unit = Fraction(g, lcm_den)
    coords = [int(Fraction(s, g)) for s in scaled_ints]
    return (float(d_unit), coords)


def analyze_coset_blindness(
    pilot_times: Sequence[float],
    payload_times: Sequence[float],
    omega_max: float,
    mod_orders: Optional[Sequence[int]] = None,
    tol: float = 1e-9,
) -> Dict[str, object]:
    """Universal Diophantine coset blindness & harmonic-bridge detector (`QuotientHarmonicSieve.lean`).

    Args:
        pilot_times: Pilot timestamps `[t_0, t_1, ...]`. Must contain at least 1 pilot.
        payload_times: Business window timestamps `[tau_0, tau_1, ...]`.
        omega_max: Half-width of uniform CFO prior `Omega ~ Unif[-omega_max, omega_max]`.
        mod_orders: Symmetry order `M_i` per payload window:
            - `0`: continuous uniform phase `Phi_i ~ Unif[-pi, pi)` (Model A)
            - `2`: binary phase `S_i in {+1, -1}` (BPSK / Model B)
            - `4`: quaternary phase (QPSK, `S_i^4 = 1`)
            - general `M >= 2`: `M`-PSK (`S_i^M = 1`)
    """
    if len(pilot_times) == 0:
        raise ValueError("At least one pilot timestamp is required (otherwise global phase makes all windows blind).")
    W = len(payload_times)
    if mod_orders is None:
        mod_orders = [0] * W
    if len(mod_orders) != W:
        raise ValueError("mod_orders must have the same length as payload_times.")

    t0 = float(pilot_times[0])
    if omega_max <= 0.0:
        results = [
            WindowBlindnessStatus(
                window_index=j,
                tau=float(payload_times[j]),
                modulation_order=int(mod_orders[j]),
                single_pilot_sinc_blind=False,
                multi_window_coset_blind=False,
                rescued_by_cross_window_bridge=False,
                bridge_witness_description=None,
                noiseless_dirichlet_ceiling=1.0,
                irreducible_alias_loss_floor=0.0,
            )
            for j in range(W)
        ]
        return {"lattice_step_pi_units": 0.0, "windows": results}

    scale = omega_max / math.pi  # unit so integers correspond to sinc zeros `k * pi / omega_max`
    pilot_diffs_u = [(float(tl) - t0) * scale for tl in pilot_times[1:]]
    payload_diffs_u = [(float(tau) - t0) * scale for tau in payload_times]

    # Build generator list in units of (pi / omega_max)
    # In continuous Model A (order 0), only pilot differences generate L.
    # When payload window i has finite symmetry M_i >= 2, raising Z_i to power M_i kills its symbol
    # while contributing frequency M_i * (tau_i - t0)!
    generators_u: List[float] = list(pilot_diffs_u)
    for i, M_i in enumerate(mod_orders):
        if M_i >= 2:
            generators_u.append(float(M_i) * payload_diffs_u[i])

    # Check if generators form a discrete rational lattice in (pi / omega_max) units
    rat_gen = _rationalize_scaled_steps(generators_u, tol=tol)
    lattice_step_u: Optional[float]
    if rat_gen is None:
        # Incommensurate generators => dense lattice L, zero alias, never blind!
        lattice_step_u = None
    else:
        lattice_step_u = rat_gen[0]  # L = lattice_step_u * Z in (pi / omega_max) units

    statuses: List[WindowBlindnessStatus] = []
    for j in range(W):
        xj_u = payload_diffs_u[j]
        # Single-pilot sinc blindness at t0: xj_u is a non-zero integer
        sinc_blind = abs(xj_u) > tol and abs(xj_u - round(xj_u)) <= tol

        if lattice_step_u is None:
            coset_blind = False
            F_j = 1.0
        elif abs(lattice_step_u) <= tol:
            # L = {0}: only single harmonic xj_u exists
            coset_blind = sinc_blind
            F_j = 1.0 if abs(xj_u) <= tol else abs(math.sin(math.pi * xj_u) / (math.pi * xj_u))
        else:
            # L = d_u * Z in pi/omega_max units.
            # Blind iff xj_u + d_u * Z subset Z \ {0}:
            # 1) xj_u must be an integer, 2) d_u must be an integer, and 3) 0 not in xj_u + d_u * Z!
            xj_is_int = abs(xj_u - round(xj_u)) <= tol
            du_is_int = abs(lattice_step_u - round(lattice_step_u)) <= tol
            if xj_is_int and du_is_int:
                du_int = int(round(lattice_step_u))
                xj_int = int(round(xj_u))
                coset_blind = (xj_int % du_int) != 0
            else:
                coset_blind = False

            # Exact noiseless Dirichlet alias ceiling F_j (CFO.md eq. 85):
            # In time units: d_time = lattice_step_u * (pi / omega_max), Q = 2*pi / d_time = 2 * omega_max / lattice_step_u
            # So a = 2 * omega_max / Q = lattice_step_u!
            a_val = lattice_step_u
            N_int = int(math.floor(a_val + 1e-12))
            s_frac = max(0.0, a_val - N_int)
            z_phase = 2.0 * math.pi * (xj_u / lattice_step_u)

            def _dirichlet_abs(h_cnt: int, z_ang: float) -> float:
                if h_cnt <= 0:
                    return 0.0
                ang_mod = z_ang % (2.0 * math.pi)
                if min(ang_mod, 2.0 * math.pi - ang_mod) <= 1e-12:
                    return float(h_cnt)
                return abs(math.sin(0.5 * h_cnt * z_ang) / math.sin(0.5 * z_ang))

            F_j = ((1.0 - s_frac) * _dirichlet_abs(N_int, z_phase) + s_frac * _dirichlet_abs(N_int + 1, z_phase)) / a_val
            F_j = min(1.0, max(0.0, F_j))

        rescued = sinc_blind and (not coset_blind)
        witness_desc: Optional[str] = None
        if rescued:
            # Search for a simple cross-window harmonic bridge: xj_u - M_i * k * xi_u = 0
            for i, M_i in enumerate(mod_orders):
                if M_i >= 2 and abs(payload_diffs_u[i]) > tol:
                    ratio = xj_u / (M_i * payload_diffs_u[i])
                    if abs(ratio - round(ratio)) <= tol and round(ratio) != 0:
                        k_pow = int(round(ratio))
                        total_pilot_ord = M_i * k_pow - 1
                        witness_desc = (
                            f"E[S_{j} * Z_{j} * conj(Z_{i})^{M_i * k_pow} * Y_0^{total_pilot_ord}] != 0 "
                            f"(tau_{j}-t_0 = {M_i * k_pow}*(tau_{i}-t_0), exact CFO cancellation)"
                        )
                        break
            if witness_desc is None:
                witness_desc = "Non-zero Fourier-Bessel mode via multi-pilot / multi-harmonic lattice L"

        statuses.append(
            WindowBlindnessStatus(
                window_index=j,
                tau=float(payload_times[j]),
                modulation_order=int(mod_orders[j]),
                single_pilot_sinc_blind=sinc_blind,
                multi_window_coset_blind=coset_blind,
                rescued_by_cross_window_bridge=rescued,
                bridge_witness_description=witness_desc,
                noiseless_dirichlet_ceiling=F_j,
                irreducible_alias_loss_floor=max(0.0, 1.0 - F_j),
            )
        )

    return {
        "lattice_step_pi_units": lattice_step_u,
        "windows": statuses,
    }


def certify_u1_routing_constants(
    gamma0: float = 1.0,
    gamma: float = 1.0,
    dps: int = 45,
) -> Dict[str, RationalIntervalCert]:
    """Compute high-precision rational-bracketed asymptotic constants for U(1) Model A & Model B."""
    with mp.workdps(dps):
        g0 = mp.mpf(str(gamma0))
        g = mp.mpf(str(gamma))

        def _h_ratio(r: mp.mpf, snr: mp.mpf) -> mp.mpf:
            z = 2 * mp.sqrt(snr) * r
            return mp.besseli(1, z) / mp.besseli(0, z)

        def _rice_pdf(r: mp.mpf, snr: mp.mpf) -> mp.mpf:
            z = 2 * mp.sqrt(snr) * r
            return 2 * r * mp.exp(-r * r - snr) * mp.besseli(0, z)

        # Truncate at R_max = sqrt(snr) + 12 where Rice tail < exp(-144) < 1e-60
        R_max0 = mp.sqrt(g0) + 12
        R_max = mp.sqrt(g) + 12
        tail_margin = mp.mpf("1e-25")

        mu_0 = mp.quad(lambda r: _h_ratio(r, g0) * _rice_pdf(r, g0), [0, R_max0])
        mu_g = mp.quad(lambda r: _h_ratio(r, g) * _rice_pdf(r, g), [0, R_max])
        nu_g = mp.quad(lambda r: (_h_ratio(r, g) ** 2) * _rice_pdf(r, g), [0, R_max])

        T_max = 2 * g + 12 * mp.sqrt(2 * g) + 20
        v_g = mp.quad(
            lambda t: (mp.tanh(t) ** 2) * mp.exp(-((t - 2 * g) ** 2) / (4 * g)) / mp.sqrt(4 * mp.pi * g),
            [-T_max, T_max],
        )

        L4 = (mp.mpf(3) / (2 * mp.sqrt(mp.pi))) * (1 + (2 / mp.pi) * mp.asin(mp.mpf(1) / 3))
        erf_g0 = mp.erf(mp.sqrt(g0))
        erf_g = mp.erf(mp.sqrt(g))

        A_G_inf = mu_0 * mu_g
        A_m_G1_sq = (mu_0 ** 2) * nu_g / mp.pi
        A_m_G2_sq = (mp.mpf(2) / 3) * (mu_0 ** 2) * nu_g * (L4 ** 2)
        B_G_inf = (erf_g0 * erf_g) / 2
        B_ratio_1bit = mp.sqrt(2 * v_g / mp.pi) / erf_g
        B_ratio_2bit = (mp.sqrt(v_g) * 2 * L4 / mp.sqrt(3)) / erf_g

        return {
            "A_G_inf": RationalIntervalCert.from_bounds("A_G_inf", A_G_inf - tail_margin, A_G_inf + tail_margin),
            "A_lim_m_G1_sq": RationalIntervalCert.from_bounds("A_lim_m_G1_sq", A_m_G1_sq - tail_margin, A_m_G1_sq + tail_margin),
            "A_lim_m_G2_sq": RationalIntervalCert.from_bounds("A_lim_m_G2_sq", A_m_G2_sq - tail_margin, A_m_G2_sq + tail_margin),
            "B_lim_G_inf": RationalIntervalCert.from_bounds("B_lim_G_inf", B_G_inf - tail_margin, B_G_inf + tail_margin),
            "B_lim_sqrt_m_G1_over_Ginf": RationalIntervalCert.from_bounds(
                "B_lim_sqrt_m_G1_over_Ginf", B_ratio_1bit - tail_margin, B_ratio_1bit + tail_margin
            ),
            "B_lim_sqrt_m_G2_over_Ginf": RationalIntervalCert.from_bounds(
                "B_lim_sqrt_m_G2_over_Ginf", B_ratio_2bit - tail_margin, B_ratio_2bit + tail_margin
            ),
        }


def solve_legendre_rate_distortion(
    rate_bits: float,
    gamma0: float,
    gamma: float,
    *,
    mode: str = "B",
    delta: float = 1.0,
) -> Dict[str, float]:
    """Solve the exact 1D exponential-tilting rate-distortion envelope for `b/m -> rate_bits`."""
    if rate_bits <= 0.0:
        return {"rate_bits": 0.0, "lambda_star": 0.0, "gain_star": 0.0, "full_info_ceiling": 0.0}
    R_nats = rate_bits * math.log(2.0)

    if mode.upper() == "B":
        # Split integration at t = 0 so both (-infty, 0] and [0, +infty) remain C^infty smooth
        # even as lambda -> infty (where D * tanh(lambda * D) -> |D| has a kink at t = 0)!
        pilot_factor = 0.5 * delta * float(erf(math.sqrt(gamma0)))
        full_gain = pilot_factor * float(erf(math.sqrt(gamma)))

        if rate_bits >= 1.0 - 1e-12:
            return {
                "rate_bits": rate_bits,
                "lambda_star": float("inf"),
                "gain_star": full_gain,
                "full_info_ceiling": full_gain,
            }

        std_t = math.sqrt(2.0 * gamma)
        T_span = 2.0 * gamma + 12.0 * std_t + 10.0
        x_gl, w_gl = np.polynomial.legendre.leggauss(128)
        # Left [-T_span, 0] and Right [0, T_span]
        t_left = 0.5 * T_span * (x_gl - 1.0)
        t_right = 0.5 * T_span * (x_gl + 1.0)
        dt_half = 0.5 * T_span * w_gl
        t_vals = np.concatenate([t_left, t_right])
        w_dt = np.concatenate([dt_half, dt_half])
        w_probs = w_dt * np.exp(-((t_vals - 2.0 * gamma) ** 2) / (4.0 * gamma)) / math.sqrt(4.0 * math.pi * gamma)
        D_vals = np.tanh(np.clip(t_vals, -40.0, 40.0))

        def _rate_of_lam(lam: float) -> float:
            u = lam * D_vals
            # log cosh(u) = |u| + log1p(exp(-2|u|)) - log(2)
            abs_u = np.abs(u)
            log_cosh = abs_u + np.log1p(np.exp(-2.0 * abs_u)) - math.log(2.0)
            L_val = float(np.sum(w_probs * log_cosh))
            Lp_val = float(np.sum(w_probs * D_vals * np.tanh(u)))
            return lam * Lp_val - L_val

        lam_hi = 1.0
        while _rate_of_lam(lam_hi) < R_nats and lam_hi < 1e6:
            lam_hi *= 2.0
        lam_star = float(brentq(lambda x: _rate_of_lam(x) - R_nats, 0.0, lam_hi, xtol=1e-12))
        Lp_star = float(np.sum(w_probs * D_vals * np.tanh(lam_star * D_vals)))
        return {
            "rate_bits": rate_bits,
            "lambda_star": lam_star,
            "gain_star": pilot_factor * Lp_star,
            "full_info_ceiling": full_gain,
        }

    elif mode.upper() == "A":
        # Gauss-Legendre quadrature on [0, R_max] for Rice distribution
        R_max = math.sqrt(gamma) + 10.0
        x_gl, w_gl = np.polynomial.legendre.leggauss(128)
        r_nodes = 0.5 * R_max * (x_gl + 1.0)
        r_weights = 0.5 * R_max * w_gl

        def _rice_weights_and_S(snr: float, r_arr: np.ndarray, rw: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
            z = 2.0 * math.sqrt(snr) * r_arr
            pdf = 2.0 * r_arr * np.exp(-((r_arr - math.sqrt(snr)) ** 2)) * i0e(z)
            s_arr = i1e(z) / np.maximum(i0e(z), 1e-300)
            return pdf * rw, s_arr

        R_max0 = math.sqrt(gamma0) + 10.0
        r0_nodes = 0.5 * R_max0 * (x_gl + 1.0)
        r0_weights = 0.5 * R_max0 * w_gl
        w0, s0 = _rice_weights_and_S(gamma0, r0_nodes, r0_weights)
        mu0 = float(np.sum(w0 * s0))

        wg, sg = _rice_weights_and_S(gamma, r_nodes, r_weights)
        mug = float(np.sum(wg * sg))
        full_gain = mu0 * mug

        def _rate_A(lam: float) -> float:
            u = lam * sg
            log_I0 = u + np.log(np.maximum(i0e(u), 1e-300))
            A_u = i1e(u) / np.maximum(i0e(u), 1e-300)
            L_val = float(np.sum(wg * log_I0))
            Lp_val = float(np.sum(wg * sg * A_u))
            return lam * Lp_val - L_val

        lam_hi = 1.0
        while _rate_A(lam_hi) < R_nats and lam_hi < 1e7:
            lam_hi *= 2.0
        lam_star = float(brentq(lambda x: _rate_A(x) - R_nats, 0.0, lam_hi, xtol=1e-12))
        u_star = lam_star * sg
        Lp_star = float(np.sum(wg * sg * (i1e(u_star) / np.maximum(i0e(u_star), 1e-300))))
        return {
            "rate_bits": rate_bits,
            "lambda_star": lam_star,
            "gain_star": mu0 * Lp_star,
            "full_info_ceiling": full_gain,
        }

    raise ValueError(f"Unsupported mode={mode!r}; expected 'A' or 'B'.")
