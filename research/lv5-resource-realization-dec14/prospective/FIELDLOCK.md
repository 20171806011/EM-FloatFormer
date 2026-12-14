# Frozen prospective discriminator v1 | W / R

**Status: proposed protocol, not enrolled; zero field rows.** This file and
the scorer are to be locked before enrollment. No simulated pass, repeated
window, fitted output or noise generated from the template counts as evidence.

## The externally testable claim

A legitimate site has a source producing 3 independent fair pairs of signed
physical record entries, with a sealed record, an independent late selector
among 6 local questions and a hidden, subsequently revealed verifier bit B
with values -1 and +1. A test bench could use independently randomized
bipolar input packets and a separate physical sign comparator. Its output
law, coupling and noise must be measured, not programmed from our formulas.
The nominal templates are predictions:

* W: row 0 in a packet has mean 13X/20 and row 1 has mean 13Z/20.
* R: row 0 has mean (12X+5Z)/20 and row 1 has mean (12Z-5X)/20.

R is not W with a different signal-to-noise ratio. Every question-blind
archive summary has the same **optimal average score** at both templates.
The same is false for an access budget enforced after the question.
For each deployment row select the arm before the record is processed.
Old memory is a physical cut communicated to a freshly reset decoder.
No shared process, timestamp, ID, order, opaque pointer, raw record, model
update or random-tape state may carry old inputs across that cut. An
independent trainer/observer handles enrollment, verifiers and audit logs;
neither decoder nor archive service sees B before the forecast.

| Arm | Receipt | Old state | Predicted **excess**, W | Predicted **excess**, R |
|---|---|---|---:|---:|
| PRE | X0 latched before the question | 0 | 169/480 | 169/480 |
| POST0 | addressed primary sign after question | 0 | 0 | 1/16 |
| POST1 | as above | 1 bit | 0 | 1/24 |
| POST2 | as above | 2 bits | 0 | 1/48 |
| POST3 | as above | 3 bits | 0 | 0 |

Scale: squared loss on signed verifier B. Add the full-record Bayes risk
231/400 to obtain each nominal raw loss. PRE receives the same dedicated
one-bit reply register (retained until use), no other old state, no later
read. The integrated nominal gap between PRE and POST0 is 169/480 at W,
139/480 at R. Device losses are diagnostic; a poor implementation alone
cannot prove a lower bound. The primary claim is **minimum POST old bits**
at excess risk <= 1/192, not a guarantee on the raw empirical mean loss.

## New observations and admission requirements

* **Before calibration:** externally register the code/protocol digests, site,
  audited source/distribution, candidate hardware and question menu, identity
  of the independent verifier, enrollment and exclusion rules (none after
  starting), arm permutations, causal isolation evidence, independent clocks
  and root-session provenance. Freeze the protocol before seeing any rows.
  A commitment to the randomization method is not permission to reveal late
  questions. Do not expose hidden answers or future arms to a running decoder.
* **Calibration:** exactly 2,048 actually independent fresh sessions. Uniform
  record on 0..63; draw question uniformly after the record is sealed; reveal
  B once only. Choose W if the sum of B(g_W-g_R) is strictly positive, R
  otherwise. Record the lock in external append-only custody before sampling
  deployment; the scorer's declared issuance time and hash are not a timestamp
  authority. No template fitting, second attempt or shopping among sites.
* **Deployment:** a distinct set of 131,072 independent sessions with the same
  randomized input and question distributions. Independently permute the fixed
  balanced assignment: 65,536 PRE, 16,384 per POST arm. Memory cap is known
  to the agent. Require deployment means invariant to cap and actions, arbitrarily different
  from calibration. The primary model has common f(Y,Q). For the hidden-time
  pooled extension in PROOF.md the means may instead vary by independent
  session, if order/date/context are genuinely hidden from both policies and
  comparator and **the pooled target is specified before enrollment**. The
  calibrated template selects a fixed controller, never updated in deployment.
  Instrument the write, actual sign echo, question order and forecast before B.
  Audit that the read was real and charged, not inferred from an ID.
* **Custody:** no clipping, failed acquisition replacement, pooling windows,
  retroactive repair or survivor filtering. If enrollment, independence,
  uniform randomization, verifier ordering, arm invariance or nonleakage cannot
  be established, report **NOT IDENTIFIED** even when the arithmetic passes.
  Duplicate IDs detect some mistakes; distinct IDs cannot establish independence.
  A carried-over latent across many physical captures is not many replications.
  This experiment can be expensive in independent sessions; no run is authorized
  by a successful parser.

## Scoring and the single decision

For A=(record,question), S=384, signed residual R_i=B_i-g(A_i), use

    U = S sum_{i != j} 1[A_i=A_j] R_i R_j / (N(N-1)).

Only independent deployments contribute, and only cross-session products
within matched strata are used. The unbiased value may be negative; do not
truncate. The scorer computes the identical integer expression from cell
sums and squared residuals. Select the frozen candidate **only if U < 1/1000**;
otherwise abstain, without retesting another candidate. Subject to the
admission requirements, output W:0 or R:3 for the number of old bits.
The risk bound, unconditional on which candidate was selected, is in PROOF.md.
Every printed mean loss by arm is secondary and must not be used for selection.

## Canonical row contract

All files are ASCII JSON without whitespace, keys sorted, exactly LF after
each record, no duplicate keys, empty lines or unregistered fields. Decimal
integers (not Booleans) except two pseudonymous unique lowercase 64-hex IDs.
Do not include names, credentials, raw equipment IDs or private captures.
The schema is a compact audit export, not a license to destroy primary logs.

* Shared keys: i (0-based, reset within each split), id (new session digest),
  parent (independent root digest in its own namespace), start, seal, query,
  outcome (integer time stamps, 0..2^63-1), y in 0..63, q in 0..5, b in {-1,1}.
  No digest reuse anywhere in either split. Sessions are serialized, with
  strictly increasing times including over split boundaries. Calibration order:
  start < seal < query < outcome. Lock strictly after C and before D.
* y bit 2j is X_j and bit 2j+1 is Z_j; little endian, 1 means +1. q=2j+t,
  t in {0,1}. Deployment adds cap_time, reply, forecast (times), m (PRE=-1;
  POST=0..3), paid=1, addr (PRE=0 else q), echo (signed archive bit), tag
  (nonnegative integer), pred20 (20 times actual signed forecast).
  Order: start < cap_time < seal; then reply < query in PRE and query < reply
  in POST; both events precede forecast < outcome.
* W uses tag=0. R POST stores 0/1 discrepancy bits [X_j != Z_j] for the
  LAST m packets at positions j-(3-m), j=3-m,...,2. PRE tag=0. W POST
  pred20=13*echo. R POST pred20=12*echo plus 5 times the reconstructed other
  sign for t=0 or minus 5 times that sign for t=1 **only** on stored packets.
  PRE predicts the X0 contribution if j=0 and 0 elsewhere. A packet is one
  incoming pair. If serialized, a one-bit transient scratch is separately
  needed for the pair parity update. Total hardware peak is not the old-cut cost.

Reproduction on enrolled rows, if any (none in this archive):

    python3 -B field.py seal C.jsonl LOCK_NS > lock.json
    # Externally verify/authenticate and pin lock.json BEFORE deployment.
    python3 -B field.py score C.jsonl lock.json D.jsonl

Replace LOCK_NS by the declared integer issuance time. Reject changed source,
missing, reordered or overlapping rows, reused parents, malformed labels,
incorrect policies, wrong addresses or phase leakage. External custody must
also check the frozen root list and code digests; no local parser verifies that
someone did not fabricate logs. A schema error is not a scientific refutation.

## Negative and undecidable alternatives

* A PRE-only aggregate backtest cannot identify the POST law. The same
  offline risk at all summary capacities does not estimate the gain of a
  post-question receipt. A raw signed record-verifier interaction in
  calibration can distinguish the templates; it is *new information*.
* Drift from W to R after the lock yields expected U=13/200, not a pass.
  Even calibration from an unrelated law does not invalidate the test if
  deployment alone is independent with the stipulated common f. Independent drift within deployment is allowed for a predeclared pooled
  hidden-time target only. Unmodeled visible strata, cross-session dependence
  or arm-dependent response need a reset, a new unit or a different theorem.
* A single source-level coin choosing W or R for all sessions can fool the
  arithmetic despite distinct IDs. Conditional on that coin each run mimics
  an admissible exact template. The unconditional mean is (W+R)/2 with
  squared distance 13/800 from either. One capture split into windows cannot
  discriminate those alternatives without new independent root draws.
* No instrumenting an already known answer as the read, no use of
  calibration as deployment, and no simulated data promoted to hardware.
