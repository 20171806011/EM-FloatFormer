# Six registered pilot blocks can gain energy from feedback

**Six, not just seven.** In the same independent-sign additive model as the [seven-block separation](https://github.com/20171806011/EM-FloatFormer/commit/c1b25b2c809143ffa9a73f6d135fb35db8428e5d), with equal gains and local error radius η, six blocks can be decoded at worst-case pilot energy **11.58η/κ** even with an unrestricted common meter zero. Any fixed schedule needs **strictly more than 12η/κ**. This construction takes one simultaneous six-channel first shot and at most **one** feedback-triggered follow-up. Its infimum 11.5η/κ is **optimal in the subclass that starts with all six amplitudes strictly above η**, under unbounded zero, even allowing arbitrary later adaptive actions. It is not the proved unrestricted six-block optimum.

[Four or fewer blocks cannot benefit from feedback](https://github.com/20171806011/EM-FloatFormer/tree/c3df9162dc68e21cd881a3390feb8c30ee510e1a/research/dec10_adaptive_pilot_small_n) in this menu, so the smallest dimension with a gap is **five or six**. The same rank-first subclass cannot save energy at five. This does not rule out other five-block policies.

## Model and exact decoder

Each stable hidden sign is s_i∈{−1,+1}. One shot drives half-gaps a_i, and reports all six registered scalars y_i=s_i a_i+b+e_i, |e_i|≤η. The additive b is shared within a shot and may reset adversarially between shots; allow B=∞ or |b|≤B. Pilot cost is ∑|a_i|/κ, with equal κ>0. A dark channel still gives its ordinary registered scalar; no mixing, complementary rerouting, or extra noise-free reference. A hard total budget and deterministic exact recovery are required for every feasible history. No claim about total readout energy, range saturation, thermal noise, latency, or actual radio measurements. Take η>0 and normalize η=κ=1 when giving dimensionless examples.

For a first shot with all amplitudes a_i>η, every positive report lies above the bias b and every negative report below it. Sort the six reports; the labels of every possible world are a cutoff (all minus, then all plus, with no mixed-sign ties). Enumerate seven cutoffs and retain exactly those for which the following intersection is nonempty:
```
intersection_i [ y_i − s_i a_i − η, y_i − s_i a_i + η ] .
```
Intersect also with [-B,B] when a smaller certified bound is known (not necessary for the two protocols). The true cutoff is never discarded. If there are at most 2^r survivors, bisect the **survivor list**, not the entire rank interval. A channel between its two median candidates has a label that distinguishes the two sides. Drive just that channel at amplitude >2η and compare it to any of the five dark reports: the bias cancels, and the signed difference has magnitude bounded away from zero. At most r follow-ups suffice even if candidate cut positions are nonconsecutive.

**Fixed optimum:** for each i a pair of worlds differs at i alone. If |a_i|≤2η at every shot, the two worlds can always share its midpoint report and all other reports. Use opposite biases whose magnitude is at most η and choose bounded local errors; these biases are available when B≥η. Thus any fixed schedule necessarily exceeds 2η at least once on every coordinate. Sequentially comparing to a dark output reaches the strict 12η/κ infimum.

## One-feedback, two-shot protocol: 11.58

Drive five lows at 1.51η and one high at 2.01η. Under a common first report, any distinct candidate worlds must have distinct feasible biases. If ordered by increasing chosen feasible biases, each bit moves only from plus to minus; this follows either from the cutoff rule or monotonicity of the defined intervals. When a coordinate i flips between candidates the change of bias is at least 2(a_i−η). When it does not flip the change is at most 2η.

Suppose three worlds survive, so there are two nonempty consecutive flip groups.
- If the high coordinate did not flip, its same-sign bias span is at most 2η, but two nonempty flips give a span at least 2×(2×0.51η)>2η.
- If it flips, that step alone must exceed 2η. Consequently **every** coordinate must flip on that step, since an unchanged coordinate would bound its span by 2η. A second nonempty flip group would require a repeated flip, impossible.

So at most two worlds survive. One follow-up at amplitude 2.02η suffices, and the explicit cost is
```
5×1.51 + 2.01 + 2.02 = 11.58 < 12.
```
Taking the three margins down to zero, always preserving the strict inequalities, approaches 11.5. This upper bound holds for B≥η (indeed the decoder and adversarial guarantee still work if B is smaller; the fixed benchmark then changes).

## Alternative with cheaper first shot: 11.85, at most two follow-ups

Drive five lows at 1.26η and one high at 1.51η. Suppose five distinct worlds survive, ordered by bias. Each of the four transitions has some flip and costs at least 2×0.26η of bias change. If the high coordinate remains fixed, their total exceeds 2η, impossible. Otherwise its flip causes a rise in bias of at least 2×0.51η. Choose the end transition **not** containing that high flip (if the high flips in the first transition, choose the last, and vice versa). A coordinate flipping there is unchanged over the other three transitions. Its same-sign span bounds those three bias changes in total by 2η, but their lower bound is 2×(0.51+0.26+0.26)η>2η. Thus at most four candidates survive. The explicit cost is
```
5×1.26 + 1.51 + 2×2.02 = 11.85 < 12.
```
This first shot costs only 7.81 rather than 9.56. The limiting total of this particular design family is 11.75 (low excess just above η/4, high excess approaching η/2, two followups just above 2η). It does not improve the best worst-case two-shot bound, but the different weighting clarifies what first-shot information buys.

## Matching lower bound in the rank-first subclass (B unbounded)

This section is a written proof. Let S=∑a_i/η be the normalized first cost, a_i/η>1 for every i; normalize gains away. Let δ_1≤…≤δ_n be the first amplitudes minus 1 after relabeling signs/axes. A **disjoint-flip chain** has nonempty changing groups, with each coordinate changing on at most one edge. A possible first report preserving 3 such chain worlds forces follow-up cost strictly >4, and preserving 5 forces cost strictly >6, even with arbitrary many adaptive actions and signed amplitudes. One remaining singleton edge costs >2.

Here is the requisite residual lower argument. Any shot of total varying amplitude ≤2 preserves the entire candidate set by responding zero on varying coordinates and baseline on fixed ones: the per-world signal intervals permit a common offset b∈[-1,1]. For 3 chain worlds (two disjoint flip groups), on the first shot costing in (2,4] one group has amplitude sum ≤2; its edge survives and less than 2 is left from budget 4. For 5 chain worlds, on the first shot in (2,4] one of the two two-edge subchains has amplitude sum ≤2, and less than 4 is left from budget 6. For a first shot in (4,6], some singleton chain edge has its varying-set sum at most 2 because all four changing sets are disjoint; less than 2 is left. If a nominal noisy shooting path never leaves cost-≤2 shots, all chain members remain consistent until it stops, or it fails to terminate. The argument never sums costs across different hypothetical paths.

**First-shot chain witnesses.** Choose disjoint varying groups G_j; for each group let w_j=max_{i∈G_j} δ_i. Put D=∑w_j and use biases starting at −D, increasing by 2w_j as group j flips. For each variable coordinate, choose its report from the intersection of the local intervals over the chain. This intersection is nonempty whenever the possible signal centers have span ≤2.
- If D≤1, any groups work even with fixed channels. For a variable coordinate, equal-sign spans are at most 2; across its flip the center difference between a positive and a negative world is 2a_i/η minus a bias increase at least 2δ_i and at most 2D. Those differences belong to [-2,2]. Fixed coordinates have whole bias span ≤2, so can report their centered baseline.
- If **all** coordinates vary, D≤2 is also allowed if D−w_first≤1 and D−w_last≤1. A coordinate's same-sign runs can include neither the final step (before its flip) nor the first step (after its flip), respectively, so their spans are ≤2. The reverse cross bound is still >=−2 because its amplitude is above 1 and total bias increase is ≤4. This second argument uses a potentially larger common zero and does not assume |b|≤η.

**Six.** For a supposed total budget 11.5, consider the three ranges:
1. S≤7.75. If δ_1+…+δ_4≤1, fix the last two signs and keep a 5-world chain on four singleton axes. Otherwise δ_3+δ_4+δ_5>3/4 by ordering, and ∑δ≤7/4 implies δ_6+δ_1+δ_2<1. Group {4,5,6} at one end, {3} at the other, and {1},{2} inside. After deleting either end, the sum of group maxima is <1, and their total D≤2. This gives a 5-world all-vary chain. Either way, first cost is >6 and remaining budget is <5.5, below the chain bound.
2. 7.75<S≤9.5. If the largest amplitude is at most 2, partition all six axes into two nonempty groups. The two group maxima of δ are each ≤1, and the all-vary criterion above holds; keep a 3-world chain. If the largest exceeds 2, fix it and choose the two weakest of the other five. Their amplitudes each are ≤2 and sum <3 (the other five total <7.5, and the least two total at most two fifths of it). Their summed excess is <1; use the fixed-channel version. In either case the remaining budget is <3.75, below 4.
3. 9.5<S≤11.5. At least one amplitude is below 2 since six such amplitudes cannot all be ≥2 with this first cost. Its singleton edge aliases (ordinary midpoint construction); less than 2 remains.

**Five, same restricted first shot.** At S≤6 all excesses total at most 1, giving a full chain and residual cost >6 (it already contains five chain worlds). At 6<S≤8 and largest amplitude ≤2 use the two-group all-vary chain. If largest >2, fix it; the other four total <6, so their least two total <3 and each ≤2, giving the two-step singleton chain. Its residual cost >4 makes a strict total 10 impossible. At 8<S≤10 retain a singleton edge on an amplitude ≤2, for residual >2. Thus unequal amplitudes rescue six, but not five **within this first-shot class**.

## Reproduction and verification limits

```sh
lean --trust=0 -DwarningAsError=true SixPilot.lean > /tmp/emff-six-axioms && cmp lean-axioms.txt /tmp/emff-six-axioms
python3 verify.py > /tmp/emff-six-replay.json && cmp results.json /tmp/emff-six-replay.json
sha256sum -c SHA256SUMS
```
Lean 4.19.0 passed nine declarations in integer units: order/flip and same-sign span, no five or three distinct bias-ordered compatible assignments under the two proposed thresholds, and the explicit energy comparisons. See [axiom transcript](lean-axioms.txt). Continuous lifting, candidate enumeration and median policy, residual chain argument, and lower-bound optimization over all rank-first amplitudes are written arguments, not end-to-end Lean-verified. The exact CPU replay tests 46,656 first shots **per protocol** and 80,802 dark comparisons; it includes explicit first reports with four and two genuinely possible cutoffs that require the stated number of follow-ups for these strategies. These are diagnostics, not the general proof. No hardware, model training, or claim of exact optimality for arbitrary six-block policies.

The independent check `python3 verify_cutoffs.py | diff - cutoff-checks.tsv` uses exact difference constraints over the real report and bias coordinates. It verifies every subset of the forbidden size and every rank of the heavy channel for both designs, with a uniform-amplitude diagnostic.
