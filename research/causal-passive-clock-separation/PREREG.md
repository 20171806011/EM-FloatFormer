# P4 | four-symbol passive tie | independent preregistration | 2026-12-13

This is a new small test, NOT the missing historical signal-bridge package, not a reconstruction and not a check of its class-wide claim. No action selection or active probe. No parameter tuning after a run. Predictions below were designed analytically before computation.

## Frozen model and order
At t=0 the posterior x=P(X_t=1|history)=1/2. On symbols A,B,L,H the next-visible probabilities and successor posterior are
A ((1+2x)/8,0), B ((3-2x)/8,1), L (1/4,x/2), H (1/4,(1+x)/2).
The joint next-hidden-state kernel is obtained by multiplying each symbol probability by (1-x',x'); it is affine in x. Only the next-symbol A probability is predicted. All words; pathwise absolute probability error, before the next symbol. Reports are deterministic functions of the current label alone, except where public time is explicitly free. Update reads only the current label and next symbol (and public time in the clocked relaxation). No delayed raw symbol, randomness or side history. Unknown read length; t=0 included.

## Falsifiable claims
* Stationary prior, every word positive, sharp all-word hidden-start likelihood ratio 3; sum of contraction factors 1. The kernel can have zero individual entries.
* Two fixed labels suffice permanently with error 1/16 without report consistency. Even with a public clock no pair of labels can do better. At error 1/16 every two-label controller assigns next-A reports 3/16 and 5/16 in some order to the two histories BL and AH (posterior 1/2) at t=2; there is no collision at t=1. More generally at e<5/64 same-time consistency already fails by t=2.
* Three stationary labels suffice for all times for equal-posterior equal-report, at error 1/24. At error 1/16 the corresponding exact minima in names are 2 (free) and 3 (consistent).
* Further separation to test, not an assumption: with two names and consistency within each time, if the public clock may control reports AND updates, permanent optimum 1/12. If the reports at the same posterior must agree even across times (clock allowed) or if the decoder and update are stationary (same-time equality enough), permanent optimum 1/8. Proposed upper uses alternating thresholds 1/3 and 2/3; lower uses pure L,H words approaching x=1/3 and x=2/3. Constant output 1/4 suffices for 1/8.
* The exercise does not establish smallest possible alphabet, strict positivity of every joint transition, nor any active two-read result.

## Locked computational protocol
Use standard-library Python exact rationals. Check the 2x2 kernels, enumerate every length<=7 word from each pure start and the stationary mixed start, matching kernel vs update, likelihood, reports and invariants. At horizon 2, enumerate all time-indexed deterministic transitions on two labels (fixed initial name; only four first-step bits reachable, then eight second-step bits). For each schedule the exact optimum readout radius is half the maximum within-name diameter, merging colliding names for same-time consistency; count violations and archive negative results. Check strict short thresholds exactly. Probe deterministic dyadic witnesses to the limiting lower bound at depths 1..96, documenting whether they certify 1/12; do not infer the infinite result from finite enumeration. Lean 4.36.0 trust=0 plus leanchecker on algebra/finite proof kernels with explicit scope, no sorry, assumptions labelled. Mathematical steps not verified by Lean remain written. No historical package edits, uploads, training, cloud resources or contact with other agents.
