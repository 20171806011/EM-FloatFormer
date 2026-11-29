# One-read continuum continuation

Fixed remote baseline: [`c1cac030e44977b923accfd86cb7fd83c2b573c2`](https://github.com/20171806011/EM-FloatFormer/commit/c1cac030e44977b923accfd86cb7fd83c2b573c2).
Independent branch: `research/phase2-one-read-continuum`.
The A2 audit and 7/8 one-read lower bound are inherited, not reproved.
This is a staged research record, not a paper or a complete formalization.
All coefficients below normalize by log2(1/epsilon), with delta=1 and
sigma=epsilon^(1/4), unless a wider parameter range is stated.

## What is now known

| Result | What it excludes | What remains to rethink |
|---|---|---|
| [Rational grids](RATIONAL_GRID.md): fixed grids have matching coefficient 7/8; explicit uniform bound with an added log2 Q for growing grids | A fixed rational grid can force an unrestricted coefficient above 7/8 | How a genuinely larger query family changes the rate |
| [Affine readers](AFFINE_OBSTRUCTION.md): coefficient 1, uniformly in delta in [0,1] for sigma>=16r | Linear use of the new measurement closes the gap | Which nonlinear computations are essential |
| [At most K affine formulas](BOUNDED_PIECES.md): b>=2log2(1/r)-4log2 K-C for sigma>=512Kr | Clipping, arbitrary switching among fixed K formulas, or a fixed finite ReLU reader achieves 7/8 | Necessary growth of observation-dependent reader complexity |
| [Three real queries](THREE_AND_FOUR_QUERIES.md): every fixed {0,tau,1}, even irrational tau, has coefficient 7/8 | Irrationality of one extra query alone increases the rate | A fourth incompatible mixing coefficient |
| Same note: an irrational fourth query has no exact common alias period for the specified two-coordinate code | Extending that particular decoder by assuming every real linear combination remains one separated coset | Whether bounded feasible aliases actually cause positive-mass risk |

These are **written proofs with checked Lean kernels**. The unrestricted
full-continuum problem still has only

    7/8 <= liminf b/log2(1/epsilon) <= limsup b/log2(1/epsilon) <= 1.

Existence of that limit and its value remain open. The bounded-formula
result restricts readers; the fourth-query lemma restricts a coding rule.
Neither is an unrestricted continuous-query converse above 7/8.

[Verification](VERIFICATION.md) records 33 new actually compiled
declarations, the 36 inherited dependencies, full axiom output, exact
commands, numerical construction checks and every unformalized assembly.
[Next experiment](NEXT_EXPERIMENT.md) states a deliberately unproved
four-question conjecture and a finite-alias test with a stopping condition.
It also specifies the matched cache/observation/weight comparison: any
sample-dependent weights count as storage, while shared weights are operators.

## Reproduce through the actual entry points

With Lean 4.24.0 and Mathlib at
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```bash
bash research/one_read_continuum/check.sh /path/to/pinned/mathlib4
python3 -B research/one_read_continuum/check_grid.py
python3 -B research/one_read_continuum/check_three_queries.py
(cd research/one_read_continuum && sha256sum -c SHA256SUMS)
```

The Python programs use only the standard library. Their finite checks
are not proofs of an asymptotic rate or the four-query conjecture.
The build rejects compiler errors and sorryAx, prints all axiom lists,
and builds .olean files from the source copied into an isolated directory.

Stage 1 was published before Stage 2 as
[`e4e057ad4c6039553322b74312703419ccdb8542`](https://github.com/20171806011/EM-FloatFormer/commit/e4e057ad4c6039553322b74312703419ccdb8542).
[Publication record](PUBLICATION.md).

## Inherited sources

[A2 model and audit](../a2_curvature_gaussian/README.md),
[joint 7/8 lower bound](../cache_observation_computation/JOINT_NOISE_CURVATURE.md),
[A1 graph](../late_query_cache/PHASE2_NOISY_INDEX.md),
[matrix extension](../late_query_cache/PHASE2_MATRICES.md),
[A2 fibers](../late_query_cache/PHASE2_FIBERS.md), and
[long-term plan](../../docs/LONG_TERM_RESEARCH_PLAN.md).
The parent's [source audit](../cache_observation_computation/SOURCE_AUDIT.md)
locates Antigravity, transport, exact multiplication, filtering, restricted
readout and the 4B/9B/27B recording reports, including its recorded missing
raw artifacts. Those findings are inherited; no host inference or new
real-recording replay was performed in this continuation.
