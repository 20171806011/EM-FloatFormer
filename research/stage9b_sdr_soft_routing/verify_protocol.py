"""Stage 9B SDR Soft-Routing CPU protocol self-checks & deterministic SHA256SUMS writer.

Runs cleanly without raw SDR files (e.g. in GitHub Actions):
1. Verifies Q1 continuous-modulus Model A (i1e/i0e, sinc blind spot at omega_max*tau=pi)
   and Model B (i0e Gauss-Legendre quadrature, Target 1 blind spot vs Target 2 tau2=2*tau1
   4th-moment recovery E[S_2 Z_2 conj(Z_1)^2 Z_0] = sqrt(gamma2)*gamma1*sqrt(gamma0)).
2. Verifies frozen Stage 9B directory isolation (zero static table/codebooks/truth leaks),
   bit-budget cardinality (<= 2^b distinct soft vectors per stratum/regime), Q2 independence,
   and exact POSIX-sorted SHA256SUMS integrity.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import defaultdict
from pathlib import Path
from typing import Any

import numpy as np
from numpy.polynomial.legendre import leggauss

from blind_score import score_stage9b_directory
from soft_features import a_posterior, b_axis_projected, b_posterior, fit_m2m4_train

STAGE9B_DIR = Path(__file__).resolve().parent


def write_sha256sums(directory: Path) -> int:
    """Write deterministic POSIX-sorted LF SHA256SUMS excluding itself and __pycache__."""
    rels = sorted(
        p.relative_to(directory).as_posix()
        for p in directory.rglob("*")
        if p.is_file()
        and p.name != "SHA256SUMS"
        and "__pycache__" not in p.parts
        and p.suffix != ".pyc"
    )
    lines = [
        f"{hashlib.sha256((directory / rel).read_bytes()).hexdigest()}  {rel}\n"
        for rel in rels
    ]
    (directory / "SHA256SUMS").write_bytes("".join(lines).encode("utf-8"))
    return len(lines)


def verify_sha256sums(directory: Path) -> int:
    manifest = directory / "SHA256SUMS"
    if not manifest.is_file():
        raise FileNotFoundError(f"Missing SHA256SUMS in {directory}")
    expected: dict[str, str] = {}
    for line_no, line in enumerate(manifest.read_text(encoding="utf-8").splitlines(), start=1):
        if not line.strip():
            continue
        parts = line.split("  ", 1)
        if len(parts) != 2:
            raise ValueError(f"Malformed SHA256SUMS line {line_no}")
        expected[parts[1]] = parts[0]
    actual = {
        p.relative_to(directory).as_posix()
        for p in directory.rglob("*")
        if p.is_file()
        and p.name != "SHA256SUMS"
        and "__pycache__" not in p.parts
        and p.suffix != ".pyc"
    }
    if actual != set(expected):
        raise ValueError(
            f"SHA256SUMS inventory mismatch: missing={sorted(set(expected) - actual)}, extra={sorted(actual - set(expected))}"
        )
    for rel, exp_sha in expected.items():
        got = hashlib.sha256((directory / rel).read_bytes()).hexdigest()
        if got != exp_sha:
            raise ValueError(f"SHA256SUMS mismatch for {rel}: expected {exp_sha}, got {got}")
    return len(expected)


def _direct_a_integral(z0: complex, z1: complex, g0: float, g1: float, tau: float, bw: float) -> complex:
    angles = np.linspace(-np.pi, np.pi, 72, endpoint=False)
    nodes, weights = leggauss(44)
    theta, phi = angles[:, None, None], angles[None, :, None]
    omega = (bw * nodes)[None, None, :]
    pilot = math.sqrt(g0) * np.conj(z0) * np.exp(1j * theta)
    data = math.sqrt(g1) * np.conj(z1) * np.exp(1j * (theta + phi + tau * omega))
    density = np.exp(2.0 * (pilot + data).real) * weights
    return complex(np.sum(np.exp(1j * phi) * density) / np.sum(density))


def verify_q1_theory_identities() -> dict[str, Any]:
    z = np.array([[0.94 - 0.31j, 1.27 + 0.68j, -0.32 + 1.37j, 0.51 - 0.88j, -0.77 - 0.24j]])
    times = np.array([1.0, 2.0, 1.0, 2.0])
    g0, g = 1.0, 0.65

    # 1. Model A vs direct 3D integration
    qa_0 = a_posterior(z, g0, g, times, 0.75 * math.pi)[0]
    da_0 = np.array([_direct_a_integral(z[0, 0], z[0, j + 1], g0, g, times[j], 0.75 * math.pi) for j in range(4)])
    err_a = float(np.max(np.abs(qa_0 - da_0)))
    assert err_a < 1e-12, f"Model A direct error {err_a}"

    # 2. Exact blind spot at omega_max * tau_1 = pi (Model A collapses; Model B tau1 blind, tau2 recovered)
    qa_pi = a_posterior(z, g0, g, times, math.pi)[0]
    mub_pi = b_posterior(z, g0, g, times, math.pi, order=64)[0]
    assert float(np.max(np.abs(qa_pi))) < 1e-14
    assert float(np.max(np.abs(mub_pi[[0, 2]]))) < 1e-12
    assert float(np.min(np.abs(mub_pi[[1, 3]]))) > 0.01

    # 3. Zero-CFO Model B vs axis-projected tanh correlation check
    rng = np.random.default_rng(20260911)
    n_mc = 4000
    theta = rng.uniform(-math.pi, math.pi, size=n_mc)
    s_b = rng.choice((-1.0, 1.0), size=(n_mc, 4))
    w = (rng.normal(size=(n_mc, 5)) + 1j * rng.normal(size=(n_mc, 5))) / math.sqrt(2.0)
    z_mc = np.column_stack(
        [math.sqrt(1.2) * np.exp(1j * theta), math.sqrt(0.75) * s_b * np.exp(1j * theta[:, None])]
    ) + w
    sig_hat, g0_hat, g_hat = fit_m2m4_train(z_mc[:1000])
    assert abs(g0_hat - 1.2) < 0.25 and abs(float(np.mean(g_hat)) - 0.75) < 0.2

    mu_exact = b_posterior(z_mc[1000:1200] / sig_hat, g0_hat, g_hat, times, 0.0, order=1)
    mu_ax = b_axis_projected(z_mc[1000:1200] / sig_hat, g0_hat, g_hat)
    assert float(np.mean(np.sign(mu_exact) == np.sign(mu_ax))) > 0.90

    # 4. Empirical 4th-moment check at omega_max = pi
    omega = math.pi * rng.uniform(-1.0, 1.0, size=n_mc)
    z_pi = np.column_stack(
        [
            math.sqrt(g0) * np.exp(1j * theta),
            math.sqrt(g) * s_b * np.exp(1j * (theta[:, None] + omega[:, None] * times[None, :])),
        ]
    ) + w
    m4_emp = float(np.mean((s_b[:, 1] * z_pi[:, 2] * (z_pi[:, 1].conj() ** 2) * z_pi[:, 0]).real))
    m4_th = g * math.sqrt(g) * math.sqrt(g0)
    assert abs(m4_emp - m4_th) < 0.15, f"M4 mismatch: {m4_emp} vs {m4_th}"

    return {
        "model_a_direct_max_err": err_a,
        "model_a_pi_max_abs": float(np.max(np.abs(qa_pi))),
        "model_b_pi_tau1_max_abs": float(np.max(np.abs(mub_pi[[0, 2]]))),
        "model_b_pi_tau2_min_abs": float(np.min(np.abs(mub_pi[[1, 3]]))),
        "m4_empirical": m4_emp,
        "m4_theory": m4_th,
    }


def verify_bundle_bit_budgets(directory: Path) -> dict[str, int]:
    """Verify each b-bit policy emits at most 2^b distinct soft vectors per stratum."""
    host_obj = json.loads((directory / "routing_host.json").read_text(encoding="utf-8"))
    by_stratum_pol: dict[tuple[str, str], set[tuple[float, ...]]] = defaultdict(set)
    for row in host_obj["rows"]:
        st = str(row["stratum"])
        for pol, vec in row["soft_by_policy"].items():
            by_stratum_pol[(st, pol)].add(tuple(float(x) for x in vec))
    max_observed: dict[str, int] = defaultdict(int)
    for (_, pol), uniq in by_stratum_pol.items():
        cnt = len(uniq)
        max_observed[pol] = max(max_observed[pol], cnt)
        if pol.startswith("0bit"):
            cap = 1
        elif pol.startswith("1bit"):
            cap = 2
        elif pol.startswith("2bit"):
            cap = 4
        elif pol.startswith("4bit"):
            cap = 16
        else:
            raise ValueError(f"Unknown policy prefix {pol}")
        if cnt > cap:
            raise ValueError(f"Policy {pol} exceeded bit budget {cap}: observed {cnt} distinct vectors")
    return dict(max_observed)


def verify_q2_independence(directory: Path) -> bool:
    for py_file in directory.glob("*.py"):
        if py_file.name == "verify_protocol.py":
            continue
        text = py_file.read_text(encoding="utf-8")
        if "m2_m3_exact_frontier" in text:
            raise ValueError(f"Q2 coupling detected in {py_file.name}")
        for line in text.splitlines():
            if line.strip().startswith(("import ", "from ")) and "stage9a" in line:
                raise ValueError(f"stage9a import detected in {py_file.name}: {line}")
    return True


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--dir", type=Path, default=STAGE9B_DIR)
    ap.add_argument("--write-manifest", action="store_true")
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()

    target = args.dir.resolve()
    if args.write_manifest:
        cnt = write_sha256sums(target)
        print(f"Wrote SHA256SUMS ({cnt} entries) in {target.name}")
        return 0

    sha_count = verify_sha256sums(target)
    q1_report = verify_q1_theory_identities()
    q2_ok = verify_q2_independence(target)
    bit_caps = verify_bundle_bit_budgets(target)
    blind_report = score_stage9b_directory(target)

    summary = {
        "status": "ok",
        "sha256sums_entries": sha_count,
        "q1_theory_checks": q1_report,
        "q2_independent": q2_ok,
        "bit_budget_max_distinct_per_stratum": bit_caps,
        "arm1_cttc_verdict": blind_report["arm1_natural"]["cttc_overall_verdict"],
        "arm2_blind_spot_pi_model_b_4bit_tau2_acc": blind_report["arm2_cfo_ramp"]["4bit_model_b"][
            "alpha_1p00_blind_spot_pi"
        ]["target2_tau2_accuracy"],
        "arm2_blind_spot_pi_model_a_4bit_acc": blind_report["arm2_cfo_ramp"]["4bit_model_a"][
            "alpha_1p00_blind_spot_pi"
        ]["overall_accuracy"],
    }
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes(
            (json.dumps(summary, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
        )
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
