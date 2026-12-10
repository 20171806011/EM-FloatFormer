# Five full-report sign channels: bounded resetting common zero

**Finding.** A deterministic, worst-case, zero-error adaptive procedure can beat the best fixed pilot budget with five equal-gain channels throughout **2/3 < B/η < 3/2**. The [previous up-to-four-channel theorem](https://github.com/20171806011/EM-FloatFormer/tree/c3df916/research/dec10_adaptive_pilot_small_n/four) therefore makes five the minimum dimension on this interval. This result concerns *sum of probe amplitudes*, not number of probes, dissipated electrical energy, or a stochastic receiver model. The formulas below are exact for a specified rank-first subclass in the saving interval, not the unrestricted adaptive optimum.

## Model and the three-world criterion

Divide amplitudes by the independent error radius η>0; write b=B/η ≥0, T=1+min(1,b). A shot with amplitudes a_i≥0 returns every coordinate y_i=s_i a_i+c+e_i for one unknown five-bit sign word s, a single shared offset |c|≤b, and arbitrary |e_i|≤1. Local noises and common offset may reset adversarially each shot; different sign worlds may realize the same report with different offsets. All observations are real-valued; dark channels also report. Gain is equal across axes. Physical probe budget is normalized cost times η/κ. The fixed schedule benchmark is 5T (an infimum; equality need not work).

For a first probe with all a_i=1+u_i, 0<u₁≤⋯≤u₅, some report permits three distinct sign words **if and only if**

    u₁+u₂ ≤ min(1,b)   OR   (u₅ ≤ 1 AND u₁+u₅ ≤ b).

Both boundaries are inclusive. Here is a direct proof. Order three compatible words by their offsets. A sign cannot flip from minus to plus as the offset increases: the centers would differ by more than two. Each successive pair flips some nonempty group from plus to minus. These two flip groups A,C are disjoint. The offset increments h,k obey h≥2 max_A u and k≥2 max_C u. A coordinate flipping on the other step is unchanged on this step, so both h,k≤2. The total h+k≤2b; any coordinate fixed on both steps also gives h+k≤2. If coordinate 5 is fixed throughout, the two distinct flipped coordinates imply u₁+u₂≤min(1,b). Otherwise the step containing 5 gives u₅≤1, and the other group's flip gives u₁+u₅≤b.

Conversely, in case one take A={1}, C={2}, other signs fixed; in case two take A={1}, C={2,3,4,5}. Put P=max_A u, Q=max_C u and choose the three offsets −P−Q,P−Q,P+Q. Each is in [−b,b]. Initially all signs are positive, with the selected groups toggled in order. For any pair of offsets separated by D, an unchanged coordinate has center distance D≤2 (in the all-steps case this follows from the first alternative). For a changed coordinate of excess u, the signed center gap is 2+2u−D, with 2u≤D≤4, hence in [−2,2]. Each coordinate's three radius-one output intervals intersect, producing a common report by choosing their largest center minus one. This also constructs integer outputs in integer units when the inputs are integral. The reasoning works for any n≥3, although the Lean statement and fixtures below are for n=5.

## Optimization within the subclass

Require all first-shot amplitudes >1 and every report to leave ≤2 possible words. A remaining pair is resolved by probing a differing coordinate at T plus an arbitrarily small positive margin. For b≤1 use its absolute reading; for b≥1 compare it with a dark channel. Conversely, unspent total budget ≤T cannot resolve a distinct residual pair, even in many shots. For each shot of total amplitude ≤T the two words' ideal-coordinate differences D_i have |D_i|≤2(1+b), and max D_i−min D_i≤4: when the positive and negative extrema are distinct changed coordinates this follows from twice their summed amplitudes, and a zero or one-sign extremum also satisfies the bound. Thus the intervals [D_i−2,D_i+2] have a common point in [−2b,2b], usable as the difference of two feasible common offsets. The coordinate intervals now intersect; choose a shared report and repeat. This is where *resetting* matters.

* Low bias (0≤b≤1). No triple iff u₁+u₂>b: the second collision alternative implies the first. Twice the sum of the excesses is at least 5(u₁+u₂), and equality is approached with all five excesses b/2+ε. The worst budget infimum for a two-word residual is **6+7b/2**.
* High bias (b≥1). No triple requires u₁+u₂>1 and either u₅>1 or u₁+u₅>b. In the first case the sum of excesses exceeds 3, by pairing the four smallest. In the second u₂,u₃,u₄>1/2, giving a sum greater than b+3/2. Consequently the sharp excess infimum is min(3,b+3/2). Choose four lows 1/2+ε and the high min(1,b−1/2)+ε; these avoid both collision alternatives. With the follow-up the budget infimum is **9+min(1,b−1/2)**.
* Compare with 5T. On the low side strict improvement iff 2/3<b; on the high side iff b<3/2. Near-minimizers within the open saving interval genuinely leave some two-word report: otherwise the first shot itself would be a fixed scheme of cost below 5T. First shots that resolve all cases cost at least 5T and cannot improve these subclass lower bounds in that interval. Outside that interval the calculation only excludes winning via the stated subclass. It must not be taken by itself as a general lower bound, nor to assert those two-word near-minimizers actually leave a pair for all b.

Explicit witnesses (second shot only when necessary; final column is fixed infimum):

| b | First amplitudes | Follow-up | Worst budget | Fixed |
|--:|:--|--:|--:|--:|
| 0.75 | 1.38 on all five | 1.76 | 8.66 | 8.75 |
| 1 | 1.51 on all five | 2.02 | 9.57 | 10 |
| 1.4 | 1.51 on four, 1.91 on fifth | 2.02 | 9.97 | 10 |

## Verification boundary and reproduction

* `FiniteBias.lean` (Lean 4.19.0, Std only) checks `exact_three` in integer units: full raw-output compatibility of three ordered words is equivalent to the two algebraic alternatives, with explicit constructive witnesses. Ordering the offsets is without loss in the written argument; redundant first/third distinctness follows from monotonicity. Also checks the two arithmetic lower bounds, near-minimizer families with positive margins on doubled integer grids, the corresponding costs and both strict threshold comparisons. Scaling permits rational parameter examples. Real-valued observations and real infima, sequential pair reduction, the comparison with fixed or ≤4 schemes and decision-tree composition are written arguments, **not** end-to-end Lean theorems. The supplied axiom output has only propext, Classical.choice and Quot.sound. No mathlib or external solver needed.
* `verify.py` is an independent exact oracle: for each of 4,960 unordered triples of five-bit sign words it eliminates the common offsets via difference constraints, testing all two- and three-cycles (no sign-monotonicity assumption). The three winning first probes have zero collision triples. Lower-bound contact controls have **570** triples for (b=1, all amplitudes 1.50) and **30** for (b=1.4, 1.51 four times plus 1.89). Another 560 exact grid parameters agree with the iff; enumeration is not a substitute for its proof.

```sh
lean --version
lean -DwarningAsError=true FiniteBias.lean
python3 verify.py
```
