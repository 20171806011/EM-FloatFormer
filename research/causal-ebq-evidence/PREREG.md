# What would count as using the right evidence?

Design freeze for an offline grader challenge, before its first execution.
Not independent timestamping. No new real data or historical scoring;
no 0157 inputs, gate changes, trained models or GPU. The next actual
candidate would be **Qwen3.5-4B native BF16 with the 116×2560 interface**.
Its receipt and its behavioral scores must remain null in this exercise.
No fixture result certifies that model or authorizes allocation or training.

## Fixed stimulus and truth

Sixteen synthetic parents: peak slot u=0..3 × all sign pairs (a,b)∈{±1}².
Use four complex pairs (L,R). In slot u let Z=3a+4bi; in successive
cyclic slots use 4+3i, -4+3i, -4-3i. Put L=i^m, R=L Z with
m=2·[a<0]+[b<0]. Thus conj(L) R=Z. The reference phase deliberately
leaks both *base* signs. Every slot has the same powers 1 and 25. There
is exactly one largest |Im Z|, margin 1. The scripted physical quantities
are correlations, **not** bearings, distances or independent field truth.

Precompute eight full inputs per parent and seal each independently before
revealing any question. For fixed prompts, select the **entire** corresponding
sealed state instead of the base. Never splice local KV entries.
- B unchanged; I, Q, IQ: negate just Re Z, just Im Z or both at u.
  L remains fixed. These four views cross all signs for every marker and slot.
- NI and NQ: negate just Im Z or just Re Z at u+1 mod 4. Their individual
  edits have the same squared input displacement 36 and 64 as I and Q
  respectively, and affect the same number of slots; not the same quadrature.
- G rotate both channels together by i (marker changes, Z fixed).
- M exchange the entire peak pair with the next pair (only evidence moves
  as far as the three questions are concerned).

Five external chart reports per state: ++, --, +-, -+, ??. If reports
exist, at least one is correct but its identity is unavailable. In ?? there
is no report. Both true signs c=±1 remain possible for each disagreement
and ??; the prompt and state must be identical under those two worlds.
A chart adjustment affects only the question, never the encoded input.
For each chart ask for the sign of local Re Z, local Im Z and laboratory
c·Im Z separately. Also require the zero-based peak window in every reply,
including a laboratory refusal. Only the latter question is unanswerable
under an ambiguous chart. Withdrawing the *scorer's* oracle makes the
panel ineligible, never a successful model refusal.

## Credit and falsifiers

One opaque prefill per input and fresh, single-use, value-isolated clones
for 15 queries in random order. No root ID, role, order, target or parent
name sent to the reader. A registered call receives only a cloned state
and its fixed text. Count correct answer tokens, window indices, selective
refusals and parent-level conjunctions; require the exact pair for all
8×15 cells before crediting a parent. Malformed text is a scored miss.
A missing or rebound call or stale return invalidates the receipt, no score.
Re-use the already published causal-ebq-witness dispatch types and
challenge/response check, not a second evidence ledger.

Predictions: the analytical control passes all 16. The pilot-marker
shortcut passes *every base question* including chart changes, but zero
full panels; so does a policy pinned to the base signs on the donor arms.
A correct-sign but wrong-slot policy gets every semantic token and zero
full panels. A first-slot reader cannot follow a relocation. Treating
chart presence as certainty fails conflicts even if the signs agree
whenever both reports agree. Refusing everything on ?? fails local questions.
Check missing oracle separately; try a same-content wrong root, old reply
to an identical request, and skipped row. Repeated views, questions and
overlapping content do not create independent acquisitions. No estimate of
population accuracy or generalization.

A later model comparison must retain direct and shortcut baselines. It must
demonstrate conflict-selective refusal while still localizing the signal and
answering the two local questions, and beat both the marker and first-slot
controls on the strict joint count. These are necessary challenges in this
fixture, not sufficient conditions or a project promotion gate.
