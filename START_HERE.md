# Start Here: A 5-Minute Tour of EM-FloatFormer

Whether you are a mathematical reviewer, a frontier-model benchmark evaluator, or an ML systems engineer, start with these four stops:

1. **Understand the Core Architecture (2 min):** Read [`foundations/master_object.md`](./foundations/master_object.md) and [`foundations/verification_taxonomy.md`](./foundations/verification_taxonomy.md). We separate Level 1 foundations, Level 2 original quantitative theorems, and Level 3 open problems—and never allow "CI green" to disguise a supporting lemma as a full-paper proof.
2. **Inspect the Cross-Pillar Proof That Connects Everything (1 min):** Read [`bridges/theorem_xt1_four_pillar_transfer.md`](./bridges/theorem_xt1_four_pillar_transfer.md) and run:
   ```bash
   python certificates/independent_checkers/verify_theorem_xt1_cross_pillar.py
   ```
   This verifies the sharp Haar discretization constant $\frac{\pi^2}{8M^2}L_{\mathrm{lip}}$, the exact adaptive conditional-TC peeling conservation law (to $10^{-16}$), and **Theorem XT-1** with all three Removal Tests proving no single pillar suffices.
3. **Visit the Negative Results & Counterexamples Museum (1 min):** Browse [`museum/INDEX.md`](./museum/INDEX.md). We document our own refuted conjectures, failed proof routes, non-tightness witnesses, and necessary assumptions with the same prominence as positive theorems.
4. **Evaluate Frontier Reasoning Models (`OC01–OC05`, 1 min):** See [`open_challenges/README.md`](./open_challenges/README.md) and [`open_challenges/PROTOCOL.md`](./open_challenges/PROTOCOL.md) for five concrete, machine-checkable open challenges with frozen definitions, known bounds, dead-end warnings, and Lean/Python acceptance harnesses.

### Reproducing Local Integrity Checks (Zero GPU, Zero Local Lean Required)
```bash
python theorem_graph/verify_dependencies.py
python certificates/independent_checkers/verify_theorem_xt1_cross_pillar.py
```
