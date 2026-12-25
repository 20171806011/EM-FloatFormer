# Direct physical reasoning — Bridge #68 initial research package

2026-12-25. Two independent research workers A (P1–P4) and B (P5–P8) launched using GPT-6.2 Astra / ultra dispatch configuration; successful launches confirmed, actual back-end reasoning telemetry not exposed. No additional workers. No device measurements, GPU, model training, or proof-assistant certification. This is a mathematical and synthetic general scientific-computing study, not an assertion of real hardware advantage.

## Files

- [P1–P4: operator semantics, abstract physical primitives, equivalence and embedding](P1-P4.md)
- [P5–P6: error stability and conditional resource bounds](P5-P6-error-and-resource-bounds.md)
- [P7–P8: hybrid allocation and reference compiler](P7-P8-hybrid-compiler.md)
- [P5–P8 exact status ledger](P5-P8-status.json)
- Tests and executable synthetic model: `research/direct-physical-reasoning/{code,tests}/`.

## Integrated results

A's common interface names a task transition, input labels, physical state, encoder/decoder, full reachable invariant tube, local decoded defect, norm/readout gains and cost vector. B's resource compiler consumes those contracts and prices conversion, setup, state and fallback. Exact one-step agreement is not necessarily composition; state retention and initialization are part of the semantics.

1. With identity coding and bounded scalar flow Lipschitz constant K, the exact minimax error for x↦−a x on [−R,R] over time h is R(a+exp(−Kh)). For a>0 an additional real dimension allows exact reusable embedding, with generator norm sqrt(log²a+π²)/h. In the explicitly matched example a=.6,h=R=1,K=4, scalar lower bound .6183156389, 2D generator norm3.18285206. No latency or energy advantage follows by itself.
2. For scalar linear readout, sensitivities a_i and local noise standard deviations s_i with pairwise absolute correlations ≤ρ, sharp variance envelope is (1−ρ)Σa_i²s_i²+ρ(Σa_i s_i)². Under the stated holding-energy model Σb_i/s_i², independent and arbitrary-correlation optimal costs respectively (Σa_i√b_i)²/ε² and (Σa_i^(2/3)b_i^(1/3))³/ε². Equal stages scale n² vs n³ for fixed tolerance under this model; stored holding energy is not measured dissipation.
3. The bounded reference compiler implements a six-operation 2D toy chain with synthetic tariffs, not hardware. 64 placements ×4225 points =270400 whole-output error checks, 25350 primitive-lowering comparisons, 5076 budget pairs against exhaustive enumeration, 4225 digital fusion comparisons. Root separately executed the final JS reference and matched the JSON fixture exactly. Worker A executed its standard-library Python regression with exit 0. Node launcher is supplied, not independently run in the root's environment.
4. Under the first toy tariff system the tolerance-constrained hybrid costs (E,T,r)=(30,23,60/1024), digital=(41,30,0). A conservative gate gives 3005 accepted/1220 clean digital recomputes, zero wrong accepted on that grid. Full expected E=41.839 (above digital41); optional legal stronger fused digital baseline=(23,15,0), which dominates hybrid in enlarged library. All E,T quantities are dimensionless tariff examples, **not joules/seconds**. This counterexample illustrates why optimized digital baselines matter.

## 48-item first-pass status

All 48 requested items have a scoped deliverable, definition, theorem, counterexample or executable model; not all general research questions are solved.

| Group | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| P1 | task defined | operator class | group equivariance | locality/delay bounds | task congruence | benchmark definitions/partial regression |
| P2 | passive contraction/dilation | SPD equilibrium | memory ambiguity model | relaxation theorem | bistability counterexample | conditional resource ledger |
| P3 | equivalence definition | conditional iff | perturbation bound | compact-group average | impossibility examples | finite behavioral model iff/packing |
| P4 | real matrix log iff | nonlinear embedding obstruction | exact augmented/time-dependent construction | iteration/fixed point | sharp scalar separation | conditional convergence/baseline |
| P5 | Lipschitz bound | correlation envelope | nonnormal counterexample | invariant tube | rounding/readout bounds | abstention/fallback |
| P6 | equilibrium noise model | sharp conditional allocation | information/causal cut | setup/reset bound | interface packing | finite Pareto model |
| P7 | finite graph partition | tariff model | DAG error weights | selective routing | exact chain DP | baseline ablations |
| P8 | typed IR subset | abstract primitive lowering | restricted expression bounds | hand proof+regression | rewrite counterexamples | executable simulated compiler |

Open work: nonlinear global embeddability and automatic optimal encoders, scalable robust finite-state minimization, nonlinear/adaptive covariance propagation, calibrated device-specific noise/drift/overhead models, graph-level joint search with representations, fusion and shared setup, actual physical/digital end-to-end measurement, formal proof assistant verification. None is declared complete. The 48-row ledger is a completed initial bounded scope, not a universal theory.

## Reproduce

From repository root:
```
python3 research/direct-physical-reasoning/tests/test_p1_p4.py
node research/direct-physical-reasoning/code/p68_reference.js
node research/direct-physical-reasoning/tests/test_p68_reference.mjs research/direct-physical-reasoning/code/p68_reference.js research/direct-physical-reasoning/tests/p68_benchmark.json
```
No external dependencies for the examples. The source reports contain exact assumptions, proofs and references. No existing research lines modified, no claim of novelty over classical matrix-log, approximation, scheduling, or resource theory.
