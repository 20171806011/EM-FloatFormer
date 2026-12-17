# Published milestones and reproducible evidence

Repository: https://github.com/20171806011/EM-FloatFormer

- Fixed starting commit: [e835381d3d012ca1179c471c65778d40841b7f26](https://github.com/20171806011/EM-FloatFormer/commit/e835381d3d012ca1179c471c65778d40841b7f26).
- Independent branch: `research/phase2-polynomial-address-degree`.
- First upper milestone: [7d33f8454083c996d727430b4202b43741ec0e8c](https://github.com/20171806011/EM-FloatFormer/commit/7d33f8454083c996d727430b4202b43741ec0e8c).
- Matching fixed-cache exponent milestone: [7a1fb101e2896098c50ada64f276c9064a254529](https://github.com/20171806011/EM-FloatFormer/commit/7a1fb101e2896098c50ada64f276c9064a254529).

The latter commit's tree is 6f8bb4dc87426803c6ca3d1d1d8d9e83a1c6395a;
its parent is the first upper milestone. Both were published in order.
GitHub API and CLI fetch independently agreed with the locally executed
Git trees. evidence/remote-verification.json records every changed blob
in the lower follow-up. All nine inventoried inherited sources are byte-
identical to the baseline, and all 14 protected main/prior phase-2 refs
match the before snapshot. Only this new research branch was updated.
A metadata-only follow-up publishes this document, the remote receipt and
SHA256SUMS; it does not change any theorem, source or numerical result.

The isolated worktree was
`/workspace/scratch/942faac06ec6/em-floatformer-polynomial-degree` on the
same cloud environment. No main checkout, prior research worktree or
existing branch was overwritten. No paper was written. No environment or
write-permission blocker remains.

## Executed reproduction entry points

From the isolated repository root, the exact successful commands were:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/polynomial_address_degree/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4
python3 research/polynomial_address_degree/check_reader.py --bits 14 --dps 900 --sources 3
python3 research/polynomial_address_degree/check_reader.py --bits 14 --dps 1100 --sources 3 --case 6
python3 research/polynomial_address_degree/check_moment_identity.py
python3 research/polynomial_address_degree/check_orbits.py --bits 32 40 --dps 100
sha256sum -c research/polynomial_address_degree/SHA256SUMS
```

On another machine, change only the toolchain and Mathlib paths, using
Lean 4.24.0 (797c613eb9b6d4ec95db23e3e00af9ac6657f24b) and Mathlib
f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The checker pins Mathlib and
prints the complete dependency manifest. Numerical execution used Python
3.12.14 and mpmath as recorded in the JSON output. The reader test's 900
and 1100 digits are deliberate; binary64 is not an equivalent risk check.

The final full build contains 92 axiom outputs: 29 new this turn and 63
inherited, with only propext, Classical.choice and Quot.sound. Complete
success logs, all rejected attempts, source/olean hashes, exact integer
certificate digests and numerical receipts are preserved. SHA256SUMS
covers all delivered files except itself, including the rejected logs;
those logs are NOT promoted to accepted proof evidence.

## What was and was not verified

The written result is a fixed-cache degree law
D_cache(epsilon)=epsilon^(-1/4+o(1)), with explicit log-factor bounds. Core
Gaussian, arithmetic, density, floor, MVT/IVT and root-count lemmas were
actually kernel checked. The entire protocol and analytic/measure-theoretic
assembly is not one end-to-end Lean theorem; VERIFICATION.md and both
proof documents itemize precisely what remains written.

The actual one-read raw-polynomial interface was exercised. Full Gaussian
conditional risk includes every Hermite energy: nine source/query cases
at degree 4191 gave maximum MSE/epsilon about 0.05603288885; a harder mean
was recomputed at 1100 digits. These finite diagnostics do not prove the
uniform theorem. The separate exact integer certificate, written uniform
risk argument and formal core have distinct roles. Cache-orbit diagnostics
checked 37,152 aliases in 185,760 separate one-read runs, not extra reads
inside one protocol.

Still open: matching logarithmic factors, the optimal degree for JOINTLY
redesigned 7/8 encoders, coefficient precision/stability, unrestricted
continuous-query cache cost, and general neural/probe-transfer guarantees.
The new 1/4 lower does not replace the inherited arbitrary-encoder 1/8
lower. The next bold conjecture and its concrete stop conditions are in
NEXT_TASK.md; the information/computation/probe map is in PROBLEM_MAP.md.
