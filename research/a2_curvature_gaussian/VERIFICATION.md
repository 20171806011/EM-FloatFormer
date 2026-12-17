# Build receipts and precise coverage

## Environment and actual commands

Isolated checkout: `/workspace/scratch/942faac06ec6/em-floatformer-a2`.
Tooling: `/workspace/scratch/942faac06ec6/tooling`.
Lean `4.24.0`, compiler commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`.
Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` (v4.24.0).
Transitive dependency revisions are in
[evidence/lake-manifest.json](evidence/lake-manifest.json), also printed by
the new build entry point. No Mathlib source was patched.

Commands actually used, starting from an empty independent workspace:

```bash
git ls-remote https://github.com/20171806011/EM-FloatFormer.git
git clone --filter=blob:none --single-branch --branch research/phase2-noisy-index \
  https://github.com/20171806011/EM-FloatFormer.git \
  /workspace/scratch/942faac06ec6/em-floatformer-a2
git -C /workspace/scratch/942faac06ec6/em-floatformer-a2 checkout \
  -b research/phase2-a2-curvature-gaussian 97017ee62ab93e4910fa0b2fc934fc60224d752f
curl -fL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  -o /workspace/scratch/942faac06ec6/tooling/elan-init.sh
ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan \
  sh /workspace/scratch/942faac06ec6/tooling/elan-init.sh \
  -y --no-modify-path --default-toolchain leanprover/lean4:v4.24.0
git clone --depth 1 --branch v4.24.0 \
  https://github.com/leanprover-community/mathlib4.git \
  /workspace/scratch/942faac06ec6/tooling/mathlib4
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
cd /workspace/scratch/942faac06ec6/em-floatformer-a2
bash research/late_query_cache/check_phase2.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4
bash research/a2_curvature_gaussian/check.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4
python3 research/a2_curvature_gaussian/check_numeric.py
```

The unpinned installer was only a bootstrap; the compiler and all proof
dependencies above are pinned. Installer hash and runtime versions are in
[evidence/runtime.txt](evidence/runtime.txt). On a fresh reproduction, the
baseline's v4.1.2 elan installer is also suitable.

A public cache download initially failed with HTTP 429, exit 1. A local
`tooling/bin/curl` wrapper containing the following line limited parallelism;
all already downloaded cache entries were retained:

```bash
exec /usr/bin/curl --parallel-max 4 --retry-delay 2 "$@"
```

This only changes transport concurrency, not cache hashes or mathematical
sources. The unchanged baseline entry point then completed with exit 0.

Build transcripts preserve all output text; carriage-return progress updates are
expanded to lines for review.

## Results, including failures

| Entry point / attempt | Result | Evidence |
|---|---|---|
| Original `check_phase2.sh`, initial cache acquisition | exit 1; 1523 HTTP-429 downloads failed, no successful build claim | [failed cache log](evidence/baseline-cache-failed.log) |
| Original `check_phase2.sh`, four-transfer retry | exit 0; all six source files, 30 axiom outputs, no `sorryAx` | [baseline rerun](evidence/baseline-build.log) |
| New `check.sh`, curvature attempt 1 | exit 1; nonlinear inequality tactic lacked an explicit product bound; a subsequent tactic ran after the goal was closed | [failed development compile](evidence/curvature-attempt1-failed.log) |
| New `check.sh`, curvature attempt 2 | exit 0; 14 declarations, no `sorryAx`, `.olean` produced | [successful compile and all axioms](evidence/curvature-build.log) |
| `check_numeric.py` | exit 0; 384,475 source/question pairs plus 10,000 mixed-increment checks | [JSON](evidence/curvature_numeric.json) |

The failed compiler transcript includes `sorryAx` in Lean's error recovery.
It is retained only as failed-development evidence and is superseded by the
successful full-file build; no result from that failed run is certified.
All 14 declarations in the successful file depend only on
`[propext, Classical.choice, Quot.sound]`. No extra axiom, `sorry`,
`admit`, external oracle, or native-decision shortcut was added.

## Kernel coverage

| Conclusion | Checked declarations | What remains outside Lean |
|---|---|---|
| Uniform upper reconstruction for all t in [0,1] | `remainder_identity`, `decode_error`, `remainder_bound`, `reconstruction_bound`, `affine_decoder` | Finite anchor/quantizer construction and message cardinality; the end-to-end measurable encoder definition |
| Equal-action and nearly equal-action converse kernels | `expanding`, `equal_action_diameter`, `exp_mixed_lower`, `mixed_lower`, `endpoint_diameter`, `slice_volume` | Change of variables, support bookkeeping, probability assembly and operational minimum |
| Uniform O(1) lower bound | Four-corner and Lebesgue slice kernels only | Oscillatory integral estimate, Gaussian Fourier inversion, Plancherel multiplier argument and their uniform assembly; this is essential, not optional |
| 5/8 path | `five_eighths_identity` | Applying the written operational bounds and taking the limit |
| Failure of the fixed-F simplification | `affine_is_not_curved`, `diagonal_gap` | Divergence of the displayed logarithmic gap as r tends to zero |

The numerical maximum absolute error/r was `0.6926053542993031` on the
fixed test grid. Constructed bit overhead over the proposed main term was
between 2.5 and 3 bits there. The normalized formula at k=256 was 0.625.
These are finite floating-point checks, not proofs of a lower bound or a
limit. `endpoint_diameter` is a theorem over actual real numbers for every
D>0; the numeric small-gap check uses a stable factorization and is not a
replacement for it.

The full new curvature theorem is therefore a **written proof with checked
kernels**, not a fully formalized theorem. The original A1 graph/matrix
and A2 all-code theorems have analogous documented formalization boundaries.
No new GPU experiment, raw-I/Q replay, or empirical validation of the
Gaussian extension is claimed by the stage-1 receipt.


## Stage 2: actual Gaussian builds

The same pinned Lean/Mathlib environment and unmodified dependency tree
were used. The final command was:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
cd /workspace/scratch/942faac06ec6/em-floatformer-a2
bash research/a2_curvature_gaussian/check.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4
python3 research/a2_curvature_gaussian/check_gaussian.py
```

The final full entry-point build exited **0** and compiled both new files,
14 curvature plus 10 Gaussian declarations. All 24 printed axiom lists
are exactly `[propext, Classical.choice, Quot.sound]`; no `sorryAx` occurs
in that successful log. `Gaussian.lean` uses a deterministic 20,000-heartbeat
tactic limit, not an untrusted solver or an added axiom.

| Attempt | Observed result | Transcript |
|---|---|---|
| Gaussian 1, full entry point | slow elaboration; explicitly interrupted, exit 130; no Gaussian certification | [interrupted build](evidence/gaussian-attempt1-interrupted.log) |
| Diagnostic, 20,000 heartbeats and `timeout 90 lake env lean .../Gaussian.lean` | exit 124; not a proof | [timeout](evidence/gaussian-diagnostic-timeout.log) |
| Isolated first declaration | exit 1; revealed missing `open scoped NNReal`, so `ℝ≥0` had parsed as an order expression on types | [first diagnostic](evidence/gaussian-prefix-failed.log) |
| Gaussian 2, full entry point | exit 1; notation fixed; three remaining errors in integral function elaboration, triangle-inequality selection and density-bound simplification | [compile errors](evidence/gaussian-attempt2-failed.log) |
| Corrected-notation prefix probes | moment exit 0; conditional/risk prefixes exit 1, isolating the integral rewrite | [moment](evidence/probe-moment.log), [conditional](evidence/probe-conditional.log), [risk](evidence/probe-risk.log) |
| Gaussian 3, full entry point | exit 1; only the centered first-moment integral remained | [remaining goal](evidence/gaussian-attempt3-failed.log) |
| Gaussian 4, full entry point | exit 0; all 24 declarations; two `.olean` objects; no `sorryAx` | [complete successful output](evidence/gaussian-build.log) |
| `check_gaussian.py` | exit 0; deterministic seed 20261130 | [numeric JSON](evidence/gaussian_numeric.json) |

The isolated prefix probes used `timeout 20 lake env lean Probe_NAME.lean`
with the same imports and the original file prefix through the named
lemma. They were diagnostics, not substitutes for the final full build.
Failed transcripts may contain Lean's error-recovery `sorryAx`; only the
last successful full build certifies this source state. Source grep also
found no `sorry`, `admit`, custom `axiom` or `native_decide` in either new
Lean source file.

### Gaussian formalization coverage

| Mathematical result | Actually checked declarations | Remaining written steps |
|---|---|---|
| True Gaussian moments and cache/noise decomposition | `normal_second_moment`, `conditional_mse`, `risk_decomposition` | Instantiation with the fully defined finite A2 encoder and all questions |
| Small-noise regime | `small_noise_budget`, curvature reconstruction lemmas | Anchor/quantizer cardinality and comparison to the operational optimum |
| Decoder noise cost versus a universal error floor | `tangent_noise_cost`, `ignore_sensor_error` | Explicit finite two-target quantizer cardinality; no claim of Bayes optimality for the tangent decoder |
| Continuous noisy lower-bound kernels | `gaussian_pdf_bound`, `likelihood_overlap`, `demand_band_area`, `noisy_cover_budget` | Endpoint Markov coupling, clipping/noise monotonicity, source and likelihood Tonelli assembly, randomized protocol quantifiers and minimum code length |
| Fixed-positive-noise slope | The above density, area and direct-code kernels | Full end-to-end operational asymptotic theorem |

The Gaussian checks used 16,000 independent continuously sampled source
points, with four curvature values, five sigma/r values and three queries
(960,000 source/parameter/query evaluations). The maximum discrepancy in
the exact signed error decomposition was `7.554720737878995e-16`.
For the tested sigma/r<=1/6 cases, the maximum conditional risk/epsilon
was `0.19629489528777896`; the proved upper budget is 1/2. The direct
sensor-ignoring quantizer's maximum error/r was `0.9984272276757622`.
Finite simulations do not certify any rate converse or resolve the
intermediate-noise gap.

Successful object SHA256s (from the final log):

```text
Curvature.olean 5b5fa5bc6d80722ea81146e7aff60fbe11735c076aac5ee1d40394ae3f90a8c6
Gaussian.olean  8ed7797d65d62beaa0d7675bc4eb012f823dc191a582e9929f8e7fe9b1a97bad
```

The build script deletes its temporary object directory after checking;
these hashes are receipts, and the objects can be rebuilt through the
same entry point. The uploaded source tree is compared byte-for-byte by
Git tree SHA with the locally checked tree. No remote CI run is claimed.
