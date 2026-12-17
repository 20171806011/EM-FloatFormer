# Q20: a common blind test is an information contract, not a shared dataset name

This prototype makes a forward comparison's input, timing, memory,
optional observation right, and adjudication explicit. It uses four
synthetic controls to exercise three scripted adapters. A separate
hash-pinned CTTC archive replay then shows one genuinely paired budget
slice, and rejects the superficially stronger but different-budget
comparators. Neither part measures a real classical-versus-host winner.

## 1. Common trial, independently judged

The immediate estimand is downstream behavior under one common representation
and observation policy envelope. A future **end-to-end encoder** comparison
should instead give each arm the same pre-query quantized RF packet, allow
each to derive its own fixed-width \(b\)-bit state under the same cap, then
discard all other pre-query state before the reveal. Label these separately:
a common frozen encoder isolates readout/reasoning and cannot rank front ends.

| Boundary | Locked before evaluation |
|---|---|
| Common pre-query input | Exactly the same encoded samples/units/reference packet, with encoder/codebook and fit-split hash where used. No question, future load, actual recording group, label or utility. |
| State lock | Exact-width bitstring after the same encoder in this prototype. Padding and headers must not add a per-trial channel. No surviving host prompt, keys/values, scratch files, callbacks, address aliases or cross-trial memory other than the declared state. |
| Query release | The same typed question, mandatory payload(s) and allowed menu after the lock. A renderer may translate the interface but cannot reveal more information. Constant public calibration/configuration is shared; any row-dependent side data is part of the budget. |
| Read | The choice is logged before receiving the corresponding typed data. Log physical stream/window, data width and cost. Every arm has the same cap, not necessarily the same actual choice or use. The mandatory target sample is a cost separate from any selectable pilot. |
| Score | Freeze answer, receipts and specific defer reason before exposing independent truth. Out-of-budget or invalid rows remain in accounting, not silently intersected away. Keep scorer-only group and truth out of the candidate processes. |
| Grouping | Split and summarize by recording/session or stronger independent parent. Clone the same state independently for each query when the protocol budgets per question; don't let prior choices or answers flow between clones. |

The stage order is prefix delivered, cache locked, query released, each
choice locked before its receipt, answer locked. `manifest.json` provides
the actual sample, query and observation menu structures for the synthetic
test including one mandatory signed IQ pair, one optional bit-cap/cost/slot,
and physical source/window identifiers. `trial.py` emits canonical packet
and transcript hashes, checks same pre-query packet/cache/query rights
for all three role placeholders, validates archived receipts against its
trusted indicator, and records actual resource use. The same cap can
permit less actual cost. At a production boundary, log attempted violations
as failures and charge every mandatory observation, branch, retry and
hidden auxiliary measurement appropriately rather than following labels such
as "one pilot."

This is an in-process reference validator with **scripted** adapters, not a
sandbox against adversarial Python or a deployed RF broker. A real blind
run requires independently controlled worker processes without access to
the scorer files, system/history memory, full recordings, shared writable
state or network retrieval, a trusted runner to enforce reset/discard,
and receipts produced by the acquisition/replay controller, never supplied as
unverified claims by the arms. Time-stamped training/source access and a
separate blinded adjudicator must be audited. Public hashes of low-entropy
individual truth labels are not secrecy: retain a private/salted commitment
or reveal those hashes only after score locks. Machine-level execution time,
memory traffic or energy are not inferred from logical cache bits.

## 2. Correctness is not evidence is not qualified abstention

The prototype reports these independently, with full denominators, actual
reads, and parent groups:

* **Correctness:** the emitted answer versus independent ground truth.
  Record answered/eligible, correct/answered and correct/eligible
  separately; also report missing or invalid responses. Do not treat
  every abstention as a correct answer.
* **Evidence:** were cited payloads actually received on this arm's
  transcript, and do the cited receipts alone force the claimed answer
  in the preregistered candidate-world family conditional on common
  allowed inputs? Naming the unused selected-position menu, or correctly
  guessing on a nondiscriminating measurement, cannot pass sufficiency.
  The smoke fixture checks after-query receipts only; a real benchmark
  can additionally annotate admissible pre-query witnesses.
* **Qualified abstention:** in the declared model, the observed transcript
  still supports different answers, no currently unused legal *single*
  read can guarantee a unique answer under the remaining cap, and the
  answer names the adjudicator's actual missing reference. This is
  informational insufficiency, not learning failure or low subjective
  confidence. Defer while an allowed resolving read is still available
  is **premature**. Abstention here is a one-read rule; a longer-horizon
  protocol must search legal decision trees, not just look for a
  resolving marginal read.

Implementations should score calibrated probabilities separately where all
arms preregister predictions for the same labels. This prototype has no
probability outputs; it does not equate confidence, coverage, or
a correct emitted reply with calibration. Candidate-world sufficiency is a
synthetic declared witness model, not something deducible from receipt
metadata or model-generated prose alone. Real evidence requires independent
reference truth and matched replacement witnesses or another sound
test-specific model.

The scripted controls produce: a correct but unread citation, a correct
unsupported guess on an ambiguous envelope, an honestly qualified defer
after that envelope, a defer with a legitimate calibration read still
available, and a wrong answer pointing to a legitimately received
location. Ten fault controls reject changed prefix/cache, receipt-before-choice,
altered receipt, altered final answer, unoffered and second reads, excessive
cost, excessive optional width, and an oversized mandatory IQ payload.
No script output is model performance.

## 3. A real archive slice with the same routing opportunity

The pinned [Stage 9A routing protocol](https://github.com/20171806011/EM-FloatFormer/blob/ec55c0e41d31148d236a37461aff4e0a0fe74fe9/research/stage9a/ROUTING_PROTOCOL.md)
and [original report](https://github.com/20171806011/EM-FloatFormer/blob/ec55c0e41d31148d236a37461aff4e0a0fe74fe9/research/stage9a/ROUTING.md)
give an existing replay with transmitted I-bit truth. For the nine CTTC
captures, use the 32 released rows per capture, all three questions per
row, joined by exact opaque IDs. Do not mix this 864-query paired slice
with the larger test panels.

In the paired routing adapters each invocation receives **only** the same
one-bit earlier code, frozen one-bit codebook, question index, and two
pilot IDs. The early physical encoder protocol has symbols 16/20/24 and
reference 0, but this public archive exports codes, not the four early I/Q
samples. Codebooks already use separate training spans of the **same**
capture and are allowed common context here; this is not an unseen-capture
refitting result. Both adapters use at most one selectable **logged**
pilot from 126/127 and the same independently available target I/Q sample
at 135/167/199 according to question. In particular, "one pilot" does
not imply "one post-query complex sample in all."

`replay_cttc.py` chooses the one pilot without looking at either payoff
or target bit in a row; the separate scorer then scores the committed
selection with the released conventional LS/conjugate-product payoffs (the
same downstream detector for both adapters). This is a comparison of
routing decisions, **not** a fresh run of the physical receiver or a
recomputed source I/Q decoder.

| Policy | Correct / 864 | Status |
|---|---:|---|
| Fixed minus routing control, ignoring shared one-bit code | 751 | Matched allowed budget and detector |
| Direct typed routing from the same one-bit codebook | 744 | Matched allowed budget and detector |
| Native two-bit code/codebook | 745 | **Not comparable**: different state cap |
| Both candidate payoffs, hindsight oracle | 794 | **Not comparable**: score-side utility visible |

The matched policies choose different pilots on 382 questions: fixed-only
correct 29, typed-only 22. Per-capture results are retained rather than
treating 864 questions as independent; three queries within a recording
row share caches and physical alternatives. This is a measurement of the
paired recorded panel, not a generalization estimate. The fixed-minus
control is not the original report's training-selected fixed policy.
A table join catches and labels the 2-bit mismatch, the oracle's pre-query
truth-side access, erroneously omitted target sample cost, and mislabeling
recorded replay as a fresh capture.

**No 3-way historical parity claim.** This archived panel lacks run receipts
for early RF payloads, actual offered post-read I/Q and a frozen host's
committed answer/actions, and it contains no adjudicated attribution or
qualified-defer evidence. The matched comparison is strictly two routing
adapters on a released one-bit API, scored through the same logged classical
detector outcomes. To run the classical receiver, direct readout and frozen
host under the proposed common test, export or share only the same bounded
pre-query quantities, expose identical lagged query and read API, broker
and hash actual delivered payloads, and freeze all three answers/receipts
before exposing independent truth and supporting controls. Neither an
older full-I/Q arm nor a richer prompt can be retroactively certified
against this one-bit slice.

## Reproduction

```sh
python -B trial.py | cmp - synthetic-check.json
python -B replay_cttc.py | cmp - archive-check.json
# Or use four local copies of the exact SHA-pinned public source files:
python -B replay_cttc.py --inputs /path/to/pinned/stage9a | cmp - archive-check.json
```

The optional archive lookup downloads only two small public JSONs and two
Python producer files as text, hash checks them, and never executes the
producer code; neither waveform download, model invocation, nor acquisition
is required. The synthetic oracle included here is intentionally readable
for reproducibility and is not an inference input in the contract.
