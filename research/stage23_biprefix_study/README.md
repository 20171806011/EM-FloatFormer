# Stage 23 BiPrefix-GDN & Symplectic Attention Study (`research/stage23_biprefix_study`)

Deterministic CPU PyTorch/NumPy empirical and theoretical deep-dive tagged **`STAGE23_SYNTHETIC_MICROBENCH_NOT_STAGE22_CLAIM`**. Strictly isolated from frozen Stage 8–22 directories, Lean proofs, `research/stage22_waveb_glue/`, and sealed `blind64`.

## Files

- [`__init__.py`](__init__.py): Lazy package exports and locked tags (`STUDY_TAG`, `STUDY_SCHEMA_VERSION`).
- [`symplectic_chirality_bench.py`](symplectic_chirality_bench.py): Single-thread (`torch.set_num_threads(1)`) deterministic micro-benchmark implementing:
  - **Task A**: 3-block QPSK `CURVED(+)` vs `CURVED(-)` chirality (`|W_c| = 5/27`) with exact FP64 symplectic identities (`J = -J_proto` via read-only import from [`research/stage23_nextgen_proto`](../stage23_nextgen_proto/README.md)) and 1-layer probes (`sym_dot_equivariant`, `sym_dot_tied`, `unconstrained_dot`, `symplectic_skew`).
  - **Task B**: 3-node strict derangement 2-hop indirect addressing + Mod-4 sum under continuous CFO (`U[0, 2*pi)`), comparing tightly parameter-matched `d_model = 64` models (`std_real_attn`, `real_linear_gdn`, `biprefix_symplectic_gdn`) across 3 seeds with exact parallel unitriangular DeltaNet solve, gradient SNR, conjugation odd-parity flip rate, and parameter parity table.
- [`study_results.json`](study_results.json): Committed deterministic, strictly finite, pure-LF JSON output from the full 3-seed run (`150.18s` wall time).
- [`STUDY_REPORT.md`](STUDY_REPORT.md): Honest scientific report including positive Task A chirality results, negative Task B matched-budget hybrid results, runtime disclosure (`150.18s` full vs `8.31s` `--fast`), and architectural next steps.
- [`tests/test_biprefix_study.py`](tests/test_biprefix_study.py): 7 unit tests verifying symplectic skew-symmetry, `J = -J_proto`, conjugation sign-flip invariance, parallel-vs-sequential DeltaNet equivalence, Task A/B invariants, reproducibility against `study_results.json`, finite JSON, pure-LF hygiene, and `SHA256SUMS`.
- [`tests/__init__.py`](tests/__init__.py): Test package initializer.
- [`SHA256SUMS`](SHA256SUMS): Pure-LF, POSIX-sorted SHA-256 manifest covering all package files except `SHA256SUMS`.

## Verification Commands

```bash
python -B -m unittest -v research.stage23_biprefix_study.tests.test_biprefix_study
python -u -B -m research.stage23_biprefix_study.symplectic_chirality_bench --fast --out fast_smoke.json
python -B scripts/ci/verify_manifests_and_hygiene.py
```

Note: uses `torch.linalg.qr` and `torch.linalg.solve_triangular` rather than `np.linalg` to avoid Windows dual-OpenMP (`libiomp5md.dll`) conflicts.
