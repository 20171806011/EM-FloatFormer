# Can feedback save pilot energy?

Yes for sufficiently many registered channels with a shared unknown zero. Not for two channels. The distinction is about pilot energy in a specified bounded-error readout model, not about receiver electricity or measured hardware performance.

## Model and results

Follow the [fixed-schedule baseline](https://github.com/20171806011/EM-FloatFormer/blob/3d3e7ec5ac8a48a70611f47da30023db0d3620be/research/dec10_joint_pilot_budget/README.md). There are n fixed registered outputs, one per independently hidden bit sᵢ∈{−1,+1}, n≥2. Each shot chooses signed amplitudes tᵢ and reports Yᵢ=sᵢtᵢ+b+eᵢ, with |eᵢ|≤η and |b|≤B (or B=∞). The outputs are simultaneous, and both b and local errors can reset at each shot. Even a dark channel is read. A shot costs Σ |tᵢ|/κᵢ, κᵢ>0, and a controller must recover every sign under every allowed noise sequence and obey its energy budget on all those paths. Actions may depend on previous reports. “Fixed” means amplitudes do not depend on reports. Neither hardware overhead, analog mixing, nor assumed probability distributions enter the model.

Set T=η+min(B,η), with min(∞,η)=η.

| Model | Pilot-energy infimum |
|---|---|
| Fixed, arbitrary number of shots | T Σ 1/κᵢ, exactly |
| Adaptive, two channels (unequal gains allowed) | T(1/κ₁+1/κ₂), exactly |
| Adaptive, all n and common gain κ | At least nη/κ, at most min(nT, nη+T ceil(log₂(n+1)))/κ |

Consequently at n=7, equal gain, and B≥η>0, a feedback policy uses **13.5η/κ** with explicit margins, below the fixed lower boundary **14η/κ**. The adaptive infimum is at most 13η/κ, not claimed equal to it. At large n, optimal adaptive energy per channel tends to η/κ versus T/κ for fixed designs. With B≥η>0, the ratio of fixed to adaptive infima tends to two. For any B>0 and η>0 with common gains, the upper bound is strictly below the fixed lower bound at sufficiently large n. For n=3 through 6 this result does not decide whether there is a gap.

## Proof

**One flip.** Two worlds differing in bit i alone can share a full report iff |tᵢ|≤T. Write dᵢ=(sᵢ−s'ᵢ)tᵢ/2. A common report is feasible iff some u∈[−B,B] satisfies |u−dⱼ|≤η for each j. Necessity uses half the difference between the two biases; sufficiency gives the worlds biases −u,+u and errors u−dⱼ,dⱼ−u. The unchanged channels impose |u|≤η, so this intersection exists exactly in the stated range. Closed errors mean touching endpoints count. Every fixed schedule must break every singleton flip in some shot. Thus each coordinate incurs strictly more than T/κᵢ in some shot. In the other direction, excite one bit at a time above T, with a simultaneous dark reference. If B≤η, the sign of the illuminated output already works; if B≥η, take the sign of the illuminated-minus-dark output, whose local error is bounded by 2η.

**Two-channel adaptive lower bound.** Relabel the gains so κ₁≥κ₂, and write Cᵢ=T/κᵢ. Assume a pathwise budget C₁+C₂. Until an action with |t₁|+|t₂|>T, reply (0,0). This is legal in all four worlds: for any s, the intervals for b centered at −sᵢtᵢ with radius η intersect each other (their centers are at most T≤2η apart) and the allowed bias interval (|tᵢ|≤T≤η+B). Pairwise intersection of these intervals implies total intersection. If the controller stops here, at least two worlds still agree on the transcript. Otherwise the crossing shot costs >C₁. If |t₂|≤T, retain two worlds differing only in bit 2. Their report sets intersect on this shot, and the residual budget is <C₂, so subsequent shots cannot separate this pair. If |t₂|>T, the shot costs >C₂ and must have |t₁|≤T, because having both above T costs >C₁+C₂. Retain a pair differing only in bit 1, and similarly use the residual bound <C₁. In both cases choose a shared report on the crossing shot and at each subsequent shot; feedback picks the same action in both worlds along that shared history. The argument also applies to a controller with no preset shot limit provided its recovery guarantee requires eventual termination. At η=0 the lower boundary is zero, when every action must be dark. The two-shot upper bound has strictly positive margins above T.

**Many channels: let the bias cancel in the ordering.** Start with a common positive amplitude t>η on all n channels. Every negative channel reports strictly below every positive one, since the per-channel signal gap is 2t and any local-error difference is ≤2η; the common zero cancels. Hence sorting the reports leaves only n+1 possible thresholds, regardless of tie breaking within either sign class. Use median-ranked single-bit probes with amplitude above T to binary-search this threshold. Every probe has a dark reference and costs arbitrarily close to T/κ. The search takes at most ceil(log₂(n+1)) probes. In the explicit seven-channel example choose t=1.05η and subsequent amplitudes 2.05η, for at most 7·1.05+3·2.05=13.5 normalized units. The first shot uses rank, not an estimate of absolute zero. Adaptivity comes from choosing which ranked physical channel to probe after observing its rank (and updating the interval after a binary answer).

**Universal adaptive lower bound.** Fix a reference sign vector and always use b=0. Return zero whenever |tᵢ|≤η and exact sᵢtᵢ otherwise. The output is legal. If any coordinate is never driven above η along this transcript, flipping its sign admits the identical transcript, action choices and stopping time while leaving all other coordinates unchanged. Thus along this single feasible transcript each coordinate needs some |tᵢ|>η, so Σ η/κᵢ is a strict lower boundary (at η=0 the all-dark transcript suffices). This proof allows unequal gains. The matching asymptotic conclusion in the table takes common gain; the median-by-rank upper bound for heterogeneous gains must price actual probed coordinates.

## Reproduction and scope

- Run `python3 verify_grid.py | diff - grid.tsv`. This tests two-channel exact integer-amplitude minimax decisions, retaining continuous outputs, with finite and unbounded bias, both pilot signs and unequal integer costs. The checker enumerates all nonempty possible successor sign sets using exact arrangement cells, including boundaries. The 39 rows are diagnostics, not the continuous proof and not hardware data.
- See `COVERAGE.md` for the kernel replay and exact boundary between Lean and the written analytical proof.
- There is no measurement-count or hardware-energy claim. An instrument with a phase mixer, different scan menu, stochastic average-risk loss, output read cost, or time-correlated bias requires a different comparison.

