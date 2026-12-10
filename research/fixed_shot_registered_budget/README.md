# Exact fixed-shot pilot cost with a simultaneous-output cap

**Result.** In the declared independent-sign, ordinary-register model, requiring a dark reference to occupy a simultaneous output produces an exact intermediate frontier. Fewer fixed rounds force an uneven-amplitude surcharge on a known number of disjoint groups. With unequal known gains the surcharge belongs on the strongest-gain blocks, one per full group. More fixed rounds can remove the surcharge entirely. These are strict mathematical pilot-budget thresholds, not adaptive optima, real measurements, wall-plug energy, or a claim about the number of scalars needed by a different readout menu.

## Model and formula

There are n≥2 hidden, stable, independent signs sᵢ∈{−1,+1}. All assignments are permitted. A shot preselects a set J of **at most M distinct registered outputs**, 2≤M≤n, at most the ordinary output of each block, and signed amplitudes aᵢ for those outputs. Its exact report menu is

    yᵢ = sᵢ aᵢ + b + eᵢ,    |eᵢ| ≤ η,    |b| ≤ B.

Here η≥0 is the same for every registered output, B≥0 or B=∞, the local errors are separately freely selectable inside their closed intervals, and the shared bias is common within a single shot but can be chosen afresh in each shot. No measurement from a different shot is assumed to see the same bias. Known gains κᵢ>0 give minimum charge |aᵢ|/κᵢ, attained by the declared physical amplitude model. No acquired output may combine several blocks, no complementary output is counted as the same block's ordinary output, and no external noiseless reference is assumed. One ordinary unexcited observed block is a dark reference **with its own local error radius η** and consumes one of the M slots. Driving unregistered outputs cannot help here; no other registered channel senses those drives.

Let wᵢ=1/κᵢ and sort w₍₁₎≤…≤w₍ₙ₎. For fixed k shots, if kM<n the target is impossible (some sign can never be observed). Otherwise set

    q = max(0, n − k(M−1))
    T = η + min(B,η)
    A = min(max(B−η,0), 2η)
    Eₖ = T Σᵢ wᵢ + A Σ_{j=1}^q w₍ⱼ₎ .

For B=∞ use T=2η and A=2η. **Every exact fixed design costs strictly more than Eₖ; every budget strictly greater than Eₖ is feasible.** Thus Eₖ is an infimum, not an attainable energy. This result also covers η=0; if Eₖ=0 strictly positive arbitrarily small drives still separate.

- For **exactly k executed rounds**, allow an empty or all-dark redundant round if one needs padding. With setup charge h≥0 per executed round, the total infimum is Eₖ+kh. An all-dark round still incurs h.
- For **at most k rounds with no setup charge**, the pilot infimum is also Eₖ. This is not a requirement to use all k rounds.
- For **at most k rounds with setup charge**, minimize Eₛ+sh over feasible actual s≤k. Do not automatically charge kh to a plan using fewer than k rounds. Feasibility on a closed budget at that minimum still fails. Once q=0, extra rounds cannot further reduce pilot charge; they are harmless padding only if h=0.
- Successive allowable extra rounds save a nonincreasing amount of pilot charge: at each step up to M−1 largest remaining terms fall off the prefix of smallest sorted weights, with a possibly shorter last batch. Hence the equal-charge comparison checks simple adjacent thresholds, permitting ties between infima.

Example η/κ=1, n=19, M=4, equal gains, B≥3η. Allowing 5, 6, 7 fixed rounds gives pilot infima 46, 40, 38. With h=3 the totals are 61, 58, 59, so six rounds minimize total infimum; later rounds cannot improve it. T and A are continuous at B=η and B=3η, but strict feasibility is not lost at either breakpoint.

## Collision criterion

For two sign assignments, put dᵢ=(sᵢ−sᵢ′)aᵢ/2 ∈{0,±|aᵢ|}. A shot can return exactly the same reports in both worlds iff

    [-B,B] ∩ ⋂_{i∈J} [dᵢ−η, dᵢ+η]

is nonempty. Necessity follows by taking half the difference of the allowed biases. For u in the intersection, biases −u,+u and local errors u−dᵢ,dᵢ−u give equality. A pair aliases across the fixed schedule exactly when it can alias in **each** shot: because bias and local choices reset, witnesses can be put together. No inference about one feedback transcript or correlated/persistent bias should use this step. An endpoint in the intersection is a collision, not a safe separation.

## Lower bound: fully owned groups need surplus

**Each bit needs an owner.** Flipping just i gives dᵢ=±|aᵢ| and other differences zero. If in every shot measuring i its magnitude is at most T, choose u with that sign and magnitude max(0,|aᵢ|−η)≤min(B,η); all intervals contain it. Unmeasured shots also admit a collision. Hence for each i select one shot whose amplitude is strictly greater than T and call it the owner. Each owner consumes one registered place. Just their thresholds contribute strictly more than TΣwᵢ. For B≤η this is already the entire formula, since A=0.

**Count groups.** For B>η, T=2η. Put each i only in the group of its chosen owner shot. These groups are disjoint even if the panel repeatedly drives the same block. A shot can have at most M owners. If f shots have M owners, then n≤(k−f)(M−1)+fM, so f≥q. Select any q of those complete groups G; nothing in the proof assumes other shots are dark, disjoint or reshuffle-free.

**A different pair of worlds is allowed for each fixed-panel charge.** For one complete G, consider a pair flipping exactly its M members, choosing each sign orientation so dᵢ=|aᵢ| in its owner shot. That shot has no unchanged output and no spare reference. Write t_min and t_max for the owned amplitudes. If the owner shot separates this pair, then t_max>B+η (only meaningful for finite B) or t_max−t_min>2η; otherwise u=t_max−η is common and legal. Thus at least one G-owner magnitude exceeds 2η+A. Its **excess above the already booked 2η** costs strictly more than A·min_{i∈G}wᵢ.

Otherwise some nonowner shot must separate this same pair. If in every such shot the sum of magnitudes on registered G members were ≤2η, define L=min(0,all the differences of this shot) and U=max(0,all the differences). Then U−L≤2η: opposite-sign extremes are from different members, and single-sign or zero cases only help. The midpoint u=(L+U)/2 lies in [−η,η]⊂[−B,B] and all differences lie within η of it. So that shot could not separate the pair. It follows that one other shot spends total registered magnitude >2η within G, costing strictly more than 2η·min_{i∈G}wᵢ ≥ A·min_{i∈G}wᵢ. **All these are nonowner expenditures for members of G**, because their owner was the same complete shot. They are not booked in the base and are not charged to a different G.

Summing these charges over the q disjoint groups is legitimate for a *fixed predetermined panel*: its amplitudes are the same whichever hypothetical pair was used to prove a group's charge. The group minimum weights come from q different physical blocks, so their sum is no less than that of the q lowest reciprocal gains (the q highest κ). With q>0 every group's surplus is strict above its charged infimum; with q=0 strictness comes from the n owned drives. This gives strict E>Eₖ in all regimes, not just non-attainment for a chosen training example.

## Upper bound: book the strongest blocks one apiece

If q>0, form q full groups of size M, each with one of the q strongest-gain blocks. Pack the remaining n−qM=(k−q)(M−1) blocks into k−q groups of size M−1. If q=0, just make groups of size at most M−1. Any short group can read a free-drive, noisy dark block outside it, which exists because M≤n and each such group has size less than M. No dark block sits in a full group. When B≤η even a full group needs no contrast: drive all measured bits just above T=η+B and the sign of each centered report is correct.

For B>η, every driven amplitude in a short group is 2η+ε. A collision must respect the dark reference, so |u|≤η and any flipped member makes that impossible. In a full group, drive all but its designated strongest block at 2η+ε and its designated block at 2η+A+2ε. A nonempty collision cannot have either an unchanged output (which would force |u|≤η) or mixed flip signs, since every magnitude exceeds 2η. Thus only the aligned flip remains to check. If A=B−η the high amplitude is above B+η. If A=2η the amplitude spread is above 2η. At B=3η either proof works with positive margins; at B=η the small-bias branch already applies. This rules out every surviving pair in each group, giving all signs after the fixed schedule. Let ε decrease to zero.

For clarity on closure: at B=η, a singleton difference of 2η, with any unchanged output, still admits u=η. At B=3η, aligned amplitudes with minimum 2η and maximum 4η admit u=3η, where the extreme intervals touch. These are explicit contacts; the panel-wide lower bound is what excludes all alternative designs at Eₖ.

## Provenance and verification

The pinned [joint ordinary-register result](https://github.com/20171806011/EM-FloatFormer/tree/3d3e7ec5ac8a48a70611f47da30023db0d3620be/research/dec10_joint_pilot_budget) gave the single full shot formula and the all-dark sufficient round threshold, as well as distinct complementary and analog-sum interfaces. This note closes the intervening **fixed** rounds at homogeneous local precision and arbitrary known positive gain; it does not extend to heterogeneous local radii or arbitrary common-mode dynamics. The [six-block adaptive separation](https://github.com/20171806011/EM-FloatFormer/tree/3eb3017b3066957f32478b59b41e86395ccd314a/research/dec10_adaptive_pilot_six) uses feedback and a different read allowance; none of the group charges here can be attributed to a single adaptive worst path by default.

```sh
export MATHLIB_DIR=/absolute/path/to/built/mathlib4
bash verify.sh | cmp - LEAN_CHECK.txt
```

Lean 4.36.0, mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Thirteen declarations check singleton alias witness, mixed-sign midpoint, closed aligned intersection, strict amplitude surcharge, dark threshold, strict upper margins, weighted-group sum, disjoint ledger identity, full-group count, the numerical setup example and the two contacts. Exact manuscript-level bridges are the physical reduction, assigning owners and distinct weights, lifting the per-shot pair witnesses into a whole fixed panel, partition of the finite groups, and the optimization/infimum over continuous panels. They are not claimed as one exported end-to-end Lean theorem. No custom axioms or native solver.

The independent integer-grid Python program enumerates signed ordinary amplitudes, possible registered subsets including zero-amplitude outputs, and all sign pairs. It deduplicates same-collision-mask/greater-cost shots and runs exact dynamic programming on surviving pair sets through each fixed round budget. It verifies no tested integral design at or below its analytical infimum (unequal gains; subcritical, critical, intermediate and unbounded B; η=0; q=0,1,2), together with feasible strict tick constructions from the general grouping recipe. The finite grid is an adversarial sanity sweep, not the proof for continuous amplitudes. No hardware is contacted.
