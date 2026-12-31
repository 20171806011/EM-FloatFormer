## Sources, versions and boundaries

The following is a provenance ledger, not a list of lemmas the reader must import. The proofs use the models specified here and in the relevant chapters. We do not re-run old experiments, infer a hardware result from a bit model, certify upstream repositories wholesale, or claim a priority search. Hashes in this ledger identify the versions inspected; the offline replay does not require access to them.

| Reference | Version or SHA-256 | Boundary used |
|---|---|---|
| EM-FloatFormer, `research/u1_shared_evidence` | checkout `29905aab834f52d7680eabde162506a642a15b67`; README `631fda2e06d123e2099e65e343db857fa8480109264c5ea26b0be7985abe0079` | Unknown common phase, CFO, delayed service; not a measured radio gain. |
| `research/universal_math_toolkit`; `research/uncut_iq_discovery` | Git objects `9e48fc2b7c95837bbd35fd7396503068f3213fe2` and `3b43e7d46a92cad49659cb1dd7f275ad02b5db10` (not checked out on the inspected HEAD) | Harmonic visibility and raw-window distinctions. No transfer of Lean status to this manuscript. |
| `emff_dec26_28_theory_digest.md` | `70fb596b8456a1204ef8aa84ab981599d9a3fa4d286685904415038f00810bbc` | Index of A, A72, B, B73 and model boundaries. |
| [Theory A](https://github.com/20171806011/EM-FloatFormer/tree/55aa37bb23cc89b21564b813efc8e8e6d6e1a251/research/theory-a-minimum-memory) | `55aa37bb23cc89b21564b813efc8e8e6d6e1a251`, EMFA_A.typ | Hard per-row feasibility, deterministic labels, randomized decisions. |
| [Dec 26 collection](https://github.com/20171806011/EM-FloatFormer/tree/98b0ef70d2dda70592dccd243d0cd8d4d02cda92/research) | `98b0ef70d2dda70592dccd243d0cd8d4d02cda92` | A72 main input; B source; B73 frozen table. No Checkpoint-1780 dependency. |
| R304-L2, `closure_work/ACCEPTANCE_MATRIX.md` | `255daa17c233bf9ac5cb454f8f3426276fe0508156202b70464a54e56e732656` | Scope filter, not an axiom. |
| `R304_L2_FINAL_CLOSURE.md`; `stages/M1_interrupt.md` in that work | `00428f5a6f7289817d6635a200f8efc33623a7d0ef37b828ca0e28e9de72a391`; `a9898b9ebdbd13ba3be309cf06a5639c9d2df111fc5f9c8a432adf81ea0776cd` | Only the unconditional tree band, proved general brackets, finite-length order and interruption. No unrestricted sharp constant, missing critical logarithm or limiting remainder assumed. |
| M01, `m01_audit/manuscript.md` | `8ba3b6770282c29ca2d5f663be42145a2627ab721806bc7dd78ae85978e7f65d` | Common real edit versus per-model retuning; linear protected subspace and derivative uncertainty. No extrapolation from the s17 experiment. |

Three traps shape the problem. **First**, R304's $\varepsilon$ is an endpoint distortion allowance at a fixed label budget, not a number of free bits. **Second**, the B73 H summary reports a *decrease* of wrong-and-answered mass from 25.375% to 10.619% with increased refusal, not a general increase in conditional error. The separation results here are proved separately. **Third**, matching protected averages, matching actions on each reference input and preserving stored bytes are different constraints. Throughout, a byte condition means zero differing bytes of a specified frozen serialization; a boolean named `byte_equal` is not, by its name alone, a count of differences.

No result uses the open parts labelled T1.2b, T2.1b/T2.2c or T3.2b. In particular, improving on a construction does not settle the optimal constant for unrestricted trees. The numerical examples are finite mathematical experiments. No archive search, neural training, external deployment or equipment claim is part of the verification.


**Version drift during the run.** A later read-only SHA-256 check at approximately 06:36 UTC on 2026-12-29 returned `b246d11538b33fc015afe8e3c8bd4dc11106f644d0230550ada9eadeaff63530` for the live R304 acceptance matrix and `8910d0a746703e512b0f6942b0ec89badc796fc059690137836f6e958bf1a05b` for its live closure manuscript. The interrupt note, local digest, M01 and local U(1) README hashes still matched the table. The R304 work was being edited elsewhere. The table records the **initial** versions, not a claim of an immutable live checkout. No later tail, status change or uninspected result is imported into these proofs.
