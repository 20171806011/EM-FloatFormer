# Cache, observation and computation research

Fixed remote baseline: [`351a81fa0d52368e49cdbe429cf47b0cb2b4d0f4`](https://github.com/20171806011/EM-FloatFormer/commit/351a81fa0d52368e49cdbe429cf47b0cb2b4d0f4).
Independent branch: `research/phase2-cache-observation-computation`.
The inherited A2 audit is under `../a2_curvature_gaussian`; A1/A2 common
sources are `../late_query_cache/{PHASE2_NOISY_INDEX,PHASE2_MATRICES,
PHASE2_FIBERS}.md`. Scope: `../../docs/LONG_TERM_RESEARCH_PLAN.md`.
This is a staged research record, not a paper or a full formalization.

## New results and their limits

| Question | New result | Excluded explanation | Next unresolved issue |
|---|---|---|---|
| One read, delta=1, sigma=epsilon^(1/4) | [Joint bound](JOINT_NOISE_CURVATURE.md): `7/8 <= liminf <= limsup <= 1` | The 3/4 critical slope; taking the maximum of the old separate lower bounds is not sharp | Achieve 7/8 or strengthen the converse; existence of the single-read slope is not established |
| Whole-cell distinguishability | [Cell experiments](CELL_EXPERIMENTS.md): finite seed and connected smooth circle example; one bit is exactly optimal below risk 1/2 in the latter vector-target model | Pair-specific separating actions suffice for one common action | Matching rates for broad scalar nonlinear/noisy classes |
| Two fixed versus adaptive reads | [Two reads](TWO_READS.md): both have coefficient 3/4 in the original critical A2 experiment | Adaptation of the second read improves that coefficient here | Is their bit difference O(1)? Only O(log log(1/epsilon)) is established |
| Noisy encoder | Same note: a specified noisy initial state channel leaves positive z-risk floor even with unlimited cache and later A2 readings | More cache or more z-insensitive readings can recover information absent from the encoder | Different initial waveform channels and genuinely z-sensitive new observations |
| Computation and probe feedback | [Feedback](FEEDBACK_AND_COMPUTATION.md): exact SiLU product, affine-reader product floor, identical probes requiring opposite updates | Expressibility plus fitting a few probes guarantees unseen-task benefit | A probe design and identifiable model class for actual host updates |

The second independent reading reduces cache cost by at least
`(1/8)log2(1/epsilon)-O(log log(1/epsilon))` relative to any one-read
protocol at the critical path. This is a comparison of written theorems
under identical source/noise/encoder timing, not of real-recording scores.
Neither lower bound requires separate cache bit fields for curvature and
noise; joint encoders remain allowed.

## Source audit and evidence

[SOURCE_AUDIT.md](SOURCE_AUDIT.md) locates Antigravity W1–W4/N1–N4 work,
transport, filtering and restricted readout; records exact models and
corrections; and explicitly lists the absent N2/N3/N4 raw result JSONs.
The original transport and readout scripts were rerun successfully. The
4B/9B/27B recording/active-window reports were located and inspected;
no host inference or new GPU training was performed.

[VERIFICATION.md](VERIFICATION.md) contains actual commands, pinned Lean
and dependency versions, all successful/failed build records, and a table
of the unformalized analytic steps. Current Lean sources contain 43 new
checked declarations (plus an unchanged 14-declaration dependency).
No operational bit theorem is mislabeled as end-to-end kernel verified.

## Reproduce

With Lean 4.24.0 and Mathlib at
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```bash
bash research/cache_observation_computation/check.sh /path/to/mathlib4
python3 -B research/cache_observation_computation/check_research.py
python3 -B research/stage3b_math/C/check_c.py
python3 -B research/stage3b_math/B/check_b.py --repo-root .
(cd research/cache_observation_computation && sha256sum -c SHA256SUMS)
```

The new Python check uses the standard library; the original transport
check uses NumPy (2.3.5 in this run) and the pinned S17 weights. Its seeded
finite samples check constructed decoders and counterexamples, not optimal
rates. In particular finite-precision bit ratios include sizeable constants
and should not be fitted as the asymptotic 3/4 coefficient.

The first checkpoint was independently published as
[`65ef48a38abdbcfe70727b3e72a4e4adfc3db7b1`](https://github.com/20171806011/EM-FloatFormer/commit/65ef48a38abdbcfe70727b3e72a4e4adfc3db7b1)
before the remaining directions. [Publication record](PUBLICATION.md).
