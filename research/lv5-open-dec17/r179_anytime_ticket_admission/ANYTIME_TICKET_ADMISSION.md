# Buying the next ticket without knowing the decision margin (R179)

The task is to choose between one and two digital storage bits in the calibrated R176–178 bounded continuous model **before** sealing. A staged confidence policy can discover how much to spend on ordinary paired evidence and true-label calibration, rather than preallocating both to the smallest possible margin. Exact classification at a true threshold requires an option to withhold.

## Experiment and confidence

Write s=g⁻¹(π), with g(p)=2p(1-p), and d=s−p≥0. The exact one-bit risk is \(r=s-d^2/(1-2p)\); two-bit risk is p. The independent matched production-pair stream yields Bernoulli(π); the separately paid trusted local anchor stream yields Bernoulli(p). A verified equal-input reference with local p transfer and independent errors can replace the latter using inverse g. Bounded interior p,s away from 1/2 is known, with the feasible θ range from R176. For a conservative two-bit fallback the caller must separately certify p≤ε. Choose a known tolerance ε; the true gap \(\gamma=|r-\varepsilon|\) and d are unknown. Roots identified by their trusted context and source must reset independently; replaying the same root, rotating unverified clocks, or using guessed signs as truth is not a new ticket. Transient ADC and counters, late output and cold payload memory are separate costs.

For each stream predefine a nested sample schedule at h_j=2^-j with counts at most O(h_j^-2[log(1/δ)+log(j+2)]), chosen by Hoeffding so each Bernoulli parameter interval fails with probability at most δ/[2(j+1)(j+2)]. Invert g when needed, and calibrate the constants so radii of s and p are at most h_j. By telescoping sum across stages and streams, all reported intervals simultaneously cover with probability ≥1−δ, even if purchases and stopping are adaptive. Holding old reports reuses already paid roots but doesn't reset the clock. The policy does not infer p from the same pair alone.

## A staged hard-cap policy and rate on the coverage event

At decreasing paired precision h, obtain the s interval.
- If upper s<ε, admit one bit immediately, since r≤s throughout the feasible domain. Optionally begin by measuring **only** production pairs down to a declared h_gate; if certified during this preflight, no nuisance tickets have been bought. This optional phase has a real fixed O(h_gate^-2 adjusted-log) overhead if it does not certify, and is not needed for the following base adaptive rate.
- Otherwise buy enough nuisance precision to reach radius b≤√h, then reduce b dyadically until \(b[(s_U-p_L)_++b]\le h\) (fixed constants can be rescaled). Use old nuisance data when its interval is already fine enough. The enlarged feasible confidence rectangle has r width O(h): ∂r/∂s=O(1), and the absolute derivative in p is O((s_U−p_L)_++b+h) near the covered feasible rectangle. Intersection with the true parameter domain prevents false confidence from invalid estimated pairs. Evaluate the minimum and maximum of r on that intersection, accepting one bit if wholly below ε and declaring two required if wholly above ε. If intervals are empty because provenance or model validation fails, do not treat it as success.
- At an external hard budget, unresolved means NO COVERAGE for minimum-format selection. A caller with independently safe two-bit reserve may still be served conservatively; record that as extra retention, not proof that one bit fails. Early success is a result of the observed evidence and all paid counts remain in the ledger.

To see the rate, on the coverage event the upper gap obeys \(d_U\le d+2h+2b\) up to precision constants. Once b is a sufficiently small constant times min(√h,h/(d+√h)), the test certainly passes; halving overshoots this by at most a constant. So each level needs at most O((d²h^-2+h^-1)L(h,δ)) nuisance samples. A level h comparable to sufficiently small constant times γ must classify, because its r rectangle has width O(h). With nested retained counts, total paid counts up to that level are bounded by
\[
 N_\pi=O(\gamma^{-2}L(\gamma,\delta)),\quad
 N_N=O((d^2\gamma^{-2}+\gamma^{-1})L(\gamma,\delta)),
 \quad L=\log(1/\delta)+\log\log(e^e/\gamma).
\]
The guarantee is **on the simultaneous coverage event**, not an unconditional expected count without a cap; in the finite budget version payment never exceeds cap, and outside the event it may be spent without classification. At fixed d>0 the nuisance order is inverse-square (R177), while d=O(√γ) gives inverse-linear as in R178. Always budgeting a fixed nuisance precision O(γ_min) for an entire interior-mixed family pays inverse-square in the boundary regime as well; the same nonadaptive counts cannot achieve both instance-wise orders under that mixed specification. This compares fixed whole-run allocation, not an omniscient allocation with an oracle. Optional one-sided preflight can save all nuisance purchases on clearly s-safe cases but waiting indefinitely for s alone would miss compliant cases whose safety is due to the quadratic reduction. Unknown ε is not grounds for autonomous format choice, and the fixed public cap is not a margin promise.

## No affordable forced exact verdict at the threshold

Take an interior θ,p point on r=ε with arbitrarily close compliant and noncompliant neighbors changing r continuously through ε. Any rule with probability of wrong one-/two-bit declaration ≤δ on **both** sides, even with adaptive ticket choices, satisfies at the threshold
\[
 \Pr(\text{any finite exact declaration})\le2\delta.
\]
For any finite N, the event of declaring one bit by N depends on finite ticket prefixes and independent controller randomness; its probability is continuous in the Bernoulli laws (there are finitely many admissible binary outcome/offer histories, also after integrating tapes). Approaching from the side where one bit is inadequate gives probability ≤δ at the boundary. Let N increase and use continuity from below; repeat with the other decision by approaching from the side where two is not minimal. Sum. At both sides false minimality declarations count; conservative two-bit delivery without a claim of minimality is not one of those events. So a uniform finite cap inherently needs a no-coverage or conservative-release outcome near unresolved cases, even though exact conditional risk can be well defined.

## Replay and limits

Run python3 audit.py | cmp - audit.json. The finite fixture feeds exact rational, coverage-consistent interval centers into the staged **planner**, not true parameters into a deployed encoder; radii and increments are charged as precision proxy counts, not claimed actual stochastic sample counts. It checks early/late decisions, no-coverage at exact threshold, and precise variance versus derivative targeting. The confidence and testing statements are analytic. No hardware, real RF, capture, actual labels, or native inference were used.
