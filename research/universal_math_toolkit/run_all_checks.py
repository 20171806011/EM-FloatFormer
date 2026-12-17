"""Generate formal rational certificates and run end-to-end toolkit verification."""

from __future__ import annotations

import json
import math
import os
import sys
import unittest

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if THIS_DIR not in sys.path:
    sys.path.insert(0, THIS_DIR)

from u_math_toolkit import (
    analyze_coset_blindness,
    certify_gaussian_bayes_kernel,
    certify_u1_routing_constants,
    compute_adaptive_sensing_phase_diagram,
    solve_legendre_rate_distortion,
)


def main() -> int:
    # 1. Run full unit test suite
    loader = unittest.TestLoader()
    suite = loader.discover(os.path.join(THIS_DIR, "tests"))
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    if not result.wasSuccessful():
        return 1

    # 2. Export certified rational brackets & benchmark summaries
    u1_certs = certify_u1_routing_constants(gamma0=1.0, gamma=1.0, dps=45)
    bayes_opt = certify_gaussian_bayes_kernel(c_val=2.45628308, num_bins=10000, trunc_G=10.0, dps=40)
    bayes_rat = certify_gaussian_bayes_kernel(c_val=2.5, num_bins=10000, trunc_G=10.0, dps=40)
    a2_phase = compute_adaptive_sensing_phase_diagram(
        deriv_fn=lambda s: 1.0 + math.exp(s),
        s_pdf_fn=lambda s: math.exp(s),
        s_bounds=(0.0, math.log(2.0)),
        has_curvature=True,
    )

    qpsk_sieve = analyze_coset_blindness([0.0], [1.0, 2.0, 4.0], omega_max=math.pi, mod_orders=[4, 4, 4])

    payload = {
        "u1_0dB_rational_certificates": {k: v.to_dict() for k, v in u1_certs.items()},
        "u1_0dB_lean_brackets": {k: v.to_lean_ineq(k) for k, v in u1_certs.items()},
        "gaussian_two_point_bayes_optimal": {k: v.to_dict() for k, v in bayes_opt.items()},
        "gaussian_two_point_bayes_c_5_over_2": {k: v.to_dict() for k, v in bayes_rat.items()},
        "a2_canonical_phase_diagram": a2_phase,
        "legendre_rate_distortion_0dB_samples": {
            "mode_A_half_bit": solve_legendre_rate_distortion(0.5, 1.0, 1.0, mode="A"),
            "mode_B_half_bit": solve_legendre_rate_distortion(0.5, 1.0, 1.0, mode="B"),
        },
        "qpsk_harmonic_bridge_demo": {
            "lattice_step_pi_units": qpsk_sieve["lattice_step_pi_units"],
            "windows": [w.__dict__ for w in qpsk_sieve["windows"]],
        },
    }

    cert_dir = os.path.join(THIS_DIR, "certificates")
    os.makedirs(cert_dir, exist_ok=True)
    out_path = os.path.join(cert_dir, "certified_constants.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(payload, fh, indent=2, ensure_ascii=False)
        fh.write("\n")

    print(f"\n[OK] Exported certified rational brackets to {os.path.relpath(out_path, THIS_DIR)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
