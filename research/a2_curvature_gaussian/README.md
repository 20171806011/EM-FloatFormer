# A2: vanishing curvature and Gaussian observation noise

The question this stage adds is: how much cache is needed to answer a
continuous family of late questions when the target becomes nearly affine?

Base: [`97017ee62ab93e4910fa0b2fc934fc60224d752f`](https://github.com/20171806011/EM-FloatFormer/commit/97017ee62ab93e4910fa0b2fc934fc60224d752f),
remote `research/phase2-noisy-index`. Work is isolated on
`research/phase2-a2-curvature-gaussian`; main and the baseline branch are
not modified. [Baseline receipt](BASELINE.json).

## Stage 1 — uniform curvature crossover

[Written theorem and full proof](CURVATURE_PROOF.md): for the original A2
state, timing and measurable-code model, F_delta(s)=s+delta exp(s),
0<=delta<=1, r=sqrt(epsilon),

    b_act(epsilon,delta) = log2(1/r) + 1/2 log2(1+delta/r) + O(1),

with the additive constant uniform in delta. The proof treats delta=0,
delta comparable to r, identical actions and arbitrary nonzero action
gaps. The path delta=epsilon^(1/4) has slope 5/8 relative to
log2(1/epsilon). This is a written continuous theorem with partial Lean
coverage, **not an end-to-end formal theorem**.

[Curvature.lean](Curvature.lean) contains 14 compiled declarations,
including the actual exponential remainder, continuous reconstruction,
equal-action diameter, curvature-scaled four-corner bound for every
positive action gap, Lebesgue slice conversion and the logarithmic 5/8
identity. [Verification and limits](VERIFICATION.md).

The first stage was published independently as
[`e7efadf44edb`](https://github.com/20171806011/EM-FloatFormer/commit/e7efadf44edbeb4931859decf608432a3a6baf2d)
before the Gaussian extension.

## Stage 2 — one fresh Gaussian observation

[Model, written proofs and remaining gap](GAUSSIAN_STAGE.md) adds
Y_a=v-a s+sigma Z after the cache and action, with fresh independent
standard-normal Z. The encoder still knows the exact source.

* For 0<=sigma<=r/6, the same uniform curvature formula holds.
* For each fixed positive sigma, b_sigma=log2(1/epsilon)+O_sigma(1).
* For all sigma>0, b_sigma is at least the maximum of the noiseless
  curvature main term and 2 log2(1/r)+log2(min(sigma,1)), up to an absolute
  constant; direct two-target coding gives an upper bound 2 log2(1/r)+C.
* The intermediate r<<sigma<<1 regime, and some large-constant sigma~r
  regimes, remain unresolved. No interpolated formula is asserted.
* There is no cache-independent positive error floor in this exact-state
  encoder model. The noise cost of the tangent decoder is separated from
  its deterministic cache error by an exact Gaussian expectation identity.

[Gaussian.lean](Gaussian.lean) adds 10 compiled declarations. The combined
entry point compiles all 24 new declarations, prints their full axiom
lists, and produces `.olean` objects. The full continuum coding theorems
remain written proofs with these checked kernels, not complete formalizations.

## Reproduce

With Lean 4.24.0 installed and Mathlib checked out at the pinned commit:

```bash
bash research/a2_curvature_gaussian/check.sh /path/to/mathlib4
python3 research/a2_curvature_gaussian/check_numeric.py
python3 research/a2_curvature_gaussian/check_gaussian.py
sha256sum -c research/a2_curvature_gaussian/SHA256SUMS
```

The first command actually compiles `.olean` objects and prints axiom
requirements; it exits nonzero on compiler failure or `sorryAx`. The second
uses only Python's standard library and produces deterministic JSON.
It checks 384,475 state/question pairs and 10,000 stable mixed increments.
It does not prove a continuum lower bound. The Gaussian check uses 16,000
seeded continuous sources and 60 parameter/question configurations.
[Publication transport and remote verification](PUBLICATION.md).

## Prior-work map at the baseline

All paths below refer to files already present at the fixed baseline.

* Long-term scope: [LONG_TERM_RESEARCH_PLAN.md](../../docs/LONG_TERM_RESEARCH_PLAN.md).
* A1 general graph main theorem and protocol:
  [PHASE2_NOISY_INDEX.md](../late_query_cache/PHASE2_NOISY_INDEX.md).
* Rational matrices, arbitrary-real finite-scale reduction and open strict
  noiseless endpoint: [PHASE2_MATRICES.md](../late_query_cache/PHASE2_MATRICES.md).
* A2 curvature dichotomy and proof:
  [PHASE2_FIBERS.md](../late_query_cache/PHASE2_FIBERS.md).
* Previous successful Lean build at `6c0ba3fc1332508551c9dc8091d3a6f4b597dfe8`,
  versions, 30 axiom outputs and historical failures:
  [PHASE2_VERIFICATION.md](../late_query_cache/PHASE2_VERIFICATION.md).
  We also reran its unchanged `check_phase2.sh` successfully in this stage.
* 4B real recordings, 9B/27B scale comparisons and active-window report:
  [STAGE5_6_COLAB_SCALING_REPORT.md](../stage4_real_and_surgical/STAGE5_6_COLAB_SCALING_REPORT.md).
* Earlier 4B CN-SFT report:
  [ROUTE_A_CN_SFT_REPORT.md](../stage4_real_and_surgical/ROUTE_A_CN_SFT_REPORT.md).
* Actual result JSONs:
  [4B real SDR](../stage4_real_and_surgical/results/stage4_real_sdr_4b_results.json),
  [4B CN-SFT real SDR](../stage4_real_and_surgical/results/stage4_real_sdr_4b_cnsft_results.json),
  [4B active windows](../stage4_real_and_surgical/results/stage6_active_eig_4b_results.json),
  [4B CN-SFT active windows](../stage4_real_and_surgical/results/stage6_active_eig_4b_cnsft_results.json),
  [9B](../stage4_real_and_surgical/results/stage6_scaling_9b_results.json),
  [27B](../stage4_real_and_surgical/results/stage6_scaling_27b_results.json).

Those empirical reports distinguish a portable compiled physical circuit
from native host reasoning; their active-window outcomes include
4B/9B reversals and a 27B near-uniform-prior failure. They do not establish
the continuous curvature law. They were located and read, not rerun here.

Success example: one code works simultaneously for all t and remains
uniform as delta tends to zero. Failure example: inserting a shrinking
delta into the old fixed-nonaffine 3/4 law misses the crossover. Research
decision: retain explicit curvature and noise scales instead of classifying
all positive curvatures under one fixed-F asymptotic constant.
