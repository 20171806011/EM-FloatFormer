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
