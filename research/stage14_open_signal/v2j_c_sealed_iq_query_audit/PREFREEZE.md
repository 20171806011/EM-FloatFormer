# Independent E4 freeze · sealed civil I/Q and late questions

Baseline [46d21a26](https://github.com/20171806011/EM-FloatFormer/commit/46d21a261cf10f2b3d80c20e078e7a027296a6f7).
Frozen 2026-12-14 UTC before any new E1/B implementation or results were
reviewed. The known genuine C-LINUX-G2-CPU-v1 front end is a separately named
Linux-only CPU reference, not historical Windows G2, a loaded 4B host or
Stage A. No GPU, external research job, training, fit, optimizer, Fresh, policy
or baseline changes. No numerical minimum sample count or score is imposed.

## Inputs and raw truth

1. Use civil, explicit **synthetic** I/Q unless an independently documented
   public campaign and source usage are expressly in scope. Check exact
   generator/source bytes, sampling convention, visible mask and metadata,
   labels, acquisition group, and overlap with prior source windows or rows.
   Fix evidence windows before reading any candidate output. Do not claim
   over-the-air data, statistical independence or group-generalization from
   closely related deterministic twins. Do not append new cases just to find
   a favorable result after the committed set is tested.
2. An independent raw oracle (not the encoder or a decoder-assisted
   classifier) must recover each claimed answer, its evidence window where
   applicable, and what the answer should be after each of two admissible
   late references. Record sign/ambiguity/tie criteria and put indeterminate
   cases outside deterministic claims. Make equal-pointwise-power and equal
   acquisition metadata/order-window controls exact in the intended
   representation, and audit `power_only` and `metadata_only` cut outputs
   separately. Keep tracks for same-power controls that genuinely produce
   different raw answers, and safe negative controls that do not.
3. A query and reference can supply public task semantics or physical
   side information but not the hidden answer, actual target/window index,
   per-world identity or a disguised precomputed feature. Raw-truth labels,
   stimulus ordering/paths, generator seed, source waveform/sample/metadata,
   oracle outputs, and encounter IDs must never be inputs accessible to
   the decoder for a decision. References used in a collision comparison
   must have exactly identical bytes on both compared sides under the
   same question. Distinguish independent physical reference acquisition
   from alternate encoding of the original I/Q.

## Encoder/decoder boundary

4. One real full116 `full` encode of each eligible raw input; record calls
   and exact final BF16 tensor bytes in their canonical shape/byte order,
   not a pre-rounding precursor, local path, power output, hash-as-feature, or
   a classification score. Record input/source key provenance privately
   and public redacted counts. Diagnostic cut encodes/controls must not
   substitute for the retained full prefix or secretly populate an input
   readout model. No disk-dependent lookup or raw recovery fallback.
5. At least one cold decoder process sees **only** the sealed stored BF16
   prefix, late query and admitted reference, plus identified common code/
   constants. Sanitize environment, file descriptors/imports and working
   directory; attest actual read paths or capability guard, not just a
   convenient CLI signature. No weights/extra learned state in this CPU
   diagnostic unless separately and explicitly supplied later. Read-only
   encodes, evidence of exact prefix preservation across queries/references.
   Expose ordinary deterministic result, abstention, fixed prior/default
   (or any other fallback) per case; never count a fallback named by the
   truth or an answer selected after inspection as independent success.
6. Test AB and BA against the same prefix and report each question's
   initial answer, evidence window (or not obtained), late A/B reference
   answers, raw-oracle change/no-change decisions, actual changes, explicit
   fallback and match booleans. Where no side reference exists record it
   explicitly. Late references for each question are applied to the **same**
   sealed prefix and initial decision independently, not a question-dependent
   rewrite or a second RF encoding. Record AB/BA equality for aligned
   question/reference pairs. If only reporting an order check on an abstention,
   say so. Keep negatives. Resource ledger separates one full one-page
   prefix 593,920 B, actual question bytes, each reference bytes and any
   extra common constants; passing no user-stated numerical cap is not a
   compression or memory-generalization claim.

## What the result can certify

| Evidence | Decision |
|---|---|
| Same final BF16 bytes, same late question and reference bytes, different unambiguous raw truth, with verified same-provenance seal | One exact non-identifiability witness for the specified input pair/task and representation; a deterministic reader must fail one side and any randomized reader under equal pair prior has average success at most 1/2. Does not prove universal loss across all inputs or other model/side inputs. |
| Different full116 final bytes, probe wrong/abstains | Unresolved readout, not certification of lost information. Equal/close power/metadata or equal approximate projections do not make a full-prefix collision. |
| Different full116 bytes, probe correctly separates and revises in the declared cases | Finite witnessed scoped readout, no all-cases guarantee. Check AB/BA and independently scored should-change / should-not-change, including overlap/no-op controls. |
| Equal prefix bytes and same raw truth; or query/reference/metadata/side inputs differ | Not a collision witness for that task, even if observations differ elsewhere. |
| Unverified encoder, transport, source, side input, independent oracle, or observer scope | Report incomplete, neither positive nor negative scientific certificate. |

First reproduce the shortest available decisive case or a predeclared
bounded negative. Do not exhaustively rerun a pilot whose further runs
would not change the decision. Keep raw waveforms, private original
checkpoint paths, weights, full retained activation payloads and raw log files
out of publication; publish only verified code, provenance and redacted
witness/decision summaries on a new research branch.
