# Approximate terminal equivalence: decisions versus posterior fidelity

This extends the [exact terminal-settlement quotient](../ADAPTIVE-OBSERVERS-AND-SELECTED-NULLS.md) to quantitative comparisons of finite binary experiments at the same prior. It does not treat a per-task accurate agent as necessarily retaining the full posterior at the same accuracy.

- Posterior Wasserstein-1 distance is bounded by a square root of the maximum two-action terminal risk discrepancy. A shared, strictly positive noisy settlement device, same budget cap, and same marginal spend realize finite extremizers (or rational approximations) with this order. The proof also sharpens the finite-scale bound and identifies settings with equality.
- A finite-loss envelope gives a two-constraint exact optimization for the worst bounded Bayes-risk difference, with a stronger stability coefficient when the prior is fair. Optimal decisions may be separately chosen for the two experiments; this is not a guarantee for one policy with common transcript labels.
- A finite prechosen grid of two-action losses at spacing h and discrepancy eta guarantees posterior error at most h + sqrt(2 L eta) for support span L. There are positive-noise families indistinguishable by *all* tested grid losses but with transport error nearly h.

Sources and detailed proofs are in [PROOF.md](PROOF.md), [POSITIVE-METER.md](POSITIVE-METER.md), and [GRID-AUDIT.md](GRID-AUDIT.md). The exact rational independent oracles cover 384 positive-meter settings, 5,494 same-prior pairs, and 144 grid-blind pairs. Each count is a deterministic test count, not statistical evidence. The formal spine uses a finite integer scan (rational weights and widths by clearing denominators); the analytic run-decomposition sharpness, statistical interpretation, physics abstraction, and metric conversion are written proofs, not one end-to-end formal theorem.

## Reproduction

Use Lean 4.36.0, Std and Python 3. Run `sha256sum -c SHA256SUMS`, `sh verify.sh`, and optionally the separate exact self-checks:

    cd experiments
    python3 -B replay.py | cmp - EXACT.json
    python3 -B loss_lp.py | cmp - LOSS-EXACT.json
    python3 -B grid_replay.py | cmp - GRID-EXACT.json

No host model, real acquisition, externally calibrated noise, physical energy measurement, or universal finite-agent sufficiency claim.
