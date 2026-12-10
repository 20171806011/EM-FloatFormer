# C5 intervention: swap only h through the native CPU frontend

**Result:** the four-cell crossing really changes the relational component that reaches the reader, without changing the raw IQ lane, the metadata lane, or the base spectral features produced from the recipient. In BF16 the *inferred* base spectrum is not bitwise invariant because the mixed vector is rounded before inversion. This is a route verification on actual native Torch tensors, not a trained model or a blind C5 accuracy result.

## Checkpoint decision

- The [native branch](https://github.com/20171806011/EM-FloatFormer/tree/research/stage10-obs-to-operator-v2) resolved to [eff5d5f](https://github.com/20171806011/EM-FloatFormer/commit/eff5d5f08f3f39185478efd8acab157f76599fcd). The prior [control audit / operator bridge](https://github.com/20171806011/EM-FloatFormer/commit/66e0fde2b5a08fe8061a71329b4749d36a8b65c1) supplied the crossing helper. The two non-truncated GitHub commit trees (4,251 and 4,276 entries, respectively) contained no Phase 2A/Stage 14 weight files or matching checkpoint manifests. The sole push CI run for eff5d5f had no artifacts; the published Stage 4 release is unrelated. The [Phase 2 launcher](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/launch_colab_phase2.py#L693-L731) expects candidate and seed-2 weights and a hash-pinned Stage 14B frontend in an external cache.
- No readable, provenance-verified Phase 2A checkpoint was found in the permitted workspaces. This does not assert that external or private copies cannot exist. No sealed evaluation outputs, private directories, GPU compute or downloaded weights were used.
- Fallback: exact native frontend sources, checked against upstream Git blob IDs before importing; full 2560-hidden legacy frontend, native global four-block encoder, complex/real widths 64, relational width 192, four heads, joint orthogonal projection, `rho=0.5`. Both frontend and encoder are deterministically **randomly initialized**, CPU-only Torch 2.8.0. No optimization step or trained weight load.

## Intervention and test controls

A and B are factual twins `(L0,H0)` and `(L1,H1)`; C and D are `(L0,H1)` and `(L1,H0)`. Here L is the legacy raw, base spectral and metadata content. The helper overrides only the summary value returned to the native projector, then uses the *same* frontend mixing, concatenation and final dtype cast. A/B are each encoded once with native h. Two additional identity transplants must replay the factual tokens exactly; two opposite transplants make the crossing. Calls were 2 actual relational forwards and 6 spectral mixes per dtype. Newly generated 16 antipodal two-pulse pairs (8 have reversed query order) use no archived or archived-derived predictions. The query intervals and metadata stay fixed within a pair.

Two hand-built controls are frozen before scoring the token arrays. They answer different questions:

- **H route canary:** invert the projected spectral rows into h, then identify the closer of the two factual h tensors of that pair. This is a per-pair origin fingerprint, with access to the two factual prototypes and **no physical phase labels**. It cannot be called an ordinary test-set reader, a trained C5 readout or evidence of generalization.
- **Raw-only bypass:** use the native inverse on protected raw token rows, then estimate phase from the recovered IQ and the two query intervals. Inside each interval use the lag-one carrier phase estimate; derotate, coherently sum, and take the relative angle. This reader is not given the true phase or carrier. Target labels enter only the scorer, with native ±π/4 tolerance. In C/D the recipient's and donor's target phases differ by π, so following one is not following the other.

| Check | FP32 | BF16 |
|---|---:|---:|
| All pre-mix raw/spectral/meta inputs identical in both fixed-L crossings | bitwise | bitwise |
| Raw and metadata output rows identical in both fixed-L crossings | bitwise | bitwise |
| Mixed spectral rows changed, per crossing | 384/384 | 384/384 |
| H route canary follows factual or transplanted h (A–D) | 64/64 | 64/64 |
| Raw DSP follows recipient phase, crossed cells (C,D) | 32/32 | 32/32 |
| Raw DSP follows donor phase, crossed cells (C,D) | 0/32 | 0/32 |
| Max change in recovered base spectral coordinate at fixed input | 8.94×10⁻⁸ | 2.682×10⁻⁴ |
| Max absolute error recovering the selected h coordinate | 1.49×10⁻⁷ | 3.209×10⁻⁴ |

The raw reader's angles themselves matched bitwise between A/C and B/D. Its worst BF16 angular error against the recipient was 0.001425 rad. The base spectral **feature going into the mix** was byte-identical, while the projection-based estimate after rounding was not. Quantization therefore matters in tightly set tolerance tests: attribute a BF16 output change to the *upstream h intervention*, but do not claim it proves the reader isolated U's coordinates. In the real checkpoint audit, report FP32 and BF16 separately and keep an isolated raw-only reader and a true pre-mix-h-only reader.

## Remaining question

A ready-to-use treatment manipulation is not evidence that training put the wanted statistic in h. To answer that once both verified checkpoints are available, fix the externally fitted full-token probe for each arm, score its actual angle on A–D against both possible targets, and fit a separate h-only probe without pair fingerprints. Compare recon-only, +op and same-initialization untrained controls. Keep the official external holdout sealed until this validation protocol is frozen. Unexpected or degraded crossed predictions are not donor following.

## Reproduction

Run with the sibling `dec10_phase2a_operator_blind_audit` folder from [66e0fde2](https://github.com/20171806011/EM-FloatFormer/tree/66e0fde2b5a08fe8061a71329b4749d36a8b65c1/research/dec10_phase2a_operator_blind_audit) present, or add it to PYTHONPATH. The expected native modules are `iq_frontend.py`, `phase2_relational_encoder.py` and `public_datasets.py` at eff5d5f. The test is synthetic, with no folder or credentials from an existing run.

```sh
python -m pip install --index-url https://download.pytorch.org/whl/cpu 'torch==2.8.0+cpu'
python -m pip install 'numpy==2.3.5'
mkdir -p /tmp/c5-native-src
git archive eff5d5f research/stage14_open_signal | tar -x -C /tmp/c5-native-src
OMP_NUM_THREADS=2 MKL_NUM_THREADS=2 python research/dec10_phase2a_native_crossover/verify_native.py \
  --source-dir /tmp/c5-native-src/research/stage14_open_signal > reproduced.json
diff -u research/dec10_phase2a_native_crossover/cpu-result.json reproduced.json
```

Last digits of reductions can vary between CPU kernels; categorical invariants and counts are the main replay targets. This study adds engineering assertions/measurements, not new mathematical claims; it does not extend the five prior Lean theorems about donor ordering.
