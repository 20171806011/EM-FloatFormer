# When a single drifting meter can replace a simultaneous reference

**Exact one-sign answer.** A single scalar output with an unknown initial zero, independently bounded local error η, and bounded zero drift D per shot can recover one sign at worst-case pilot-energy infimum **(2η+D)/κ**. Two adjacent scalar shots suffice, and no adaptive strategy improves that infimum. Equality does not guarantee recovery. With unbounded per-step drift, one scalar output cannot identify a sign regardless of pilot energy or feedback. Persistence substitutes for simultaneity only insofar as the drift is bounded.

**Several signs.** Fixed schedules need exactly `(2η+D)Σ_i 1/κ_i` as an infimum, attained in the limit in n+1 scalar slots with only one initial dark shot. With exactly n slots (n≥2), fixed schedules pay a sharp additional term `(2η+D)/max_i κ_i`. Feedback need not share these fixed limits: in a four-slot two-sign protocol, **bounded drift D<η** permits strict worst-case energy saving. Exact adaptive optima for several signs are not established.

## Declared sensor menu

One registered block is read per time slot. A shot at t chooses known channel j_t with gain κ_j>0 and signed pilot half-gap a_t; its output is
```
y_t = s_{j_t} a_t + b_t + e_t ,   |e_t| ≤ η,   |b_{t+1}−b_t| ≤ D .
```
Signs are arbitrary, independent coordinates of a stable hidden state. The sign of a_t is a known choice of pilot polarity; a_t=0 is a dark read of the ordinary meter, with unchanged error and drift. The initial b is unconstrained; its subsequent evolution and all errors are adversarial. Pilot energy is ∑|a_t|/κ_j; meter operations are not costed in this number. There are no simultaneous outputs, independent reference meters, cross-block mixing, gain drift, power-dependent noise, measurement quantization, or probability model. Deterministic strategies must guarantee exact recovery and finite termination for every feasible history under a hard pathwise energy cap. A randomized rule with a guarantee for every realization of internal choices is covered; expected-energy or probabilistic correctness is not.

## 1. Exact interval geometry

For a proposed ideal signal sequence g_t, a transcript y is feasible iff there is a D-Lipschitz sequence b with
`b_t ∈ [y_t−g_t−η, y_t−g_t+η]`.
A list of equal-radius closed intervals `[z_t−η,z_t+η]` admits such a sequence iff
```
|z_t−z_u| ≤ 2η + D|t−u|     for every pair t,u.
```
Necessity is the triangle inequality; sufficiency is the explicit lower envelope
`d_t = max_u(z_u−η−D|t−u|)`.
It lies above the t-th lower endpoint and below its upper endpoint by the pairwise bound. Every cone is D-Lipschitz, hence their maximum is too. The construction is for finite lists; a bounded infinite list admits the same construction with supremum.

For two ideal sequences g,h with nuisance trajectories allowed to differ, set `z_t=(g_t−h_t)/2`. They can give an identical full transcript iff the same pairwise condition holds for z. Necessity uses half the difference of their two admissible bias sequences. Sufficiency uses opposite biases −d,+d and errors d−z,z−d to obtain the midpoint `y=(g+h)/2`. This separates the bounded-drift inference from the old arbitrary reset model; testing individual adjacent interval intersections alone is not sufficient in general.

## 2. Exact one-sign minimax energy, including feedback

For one block g_t=+a_t and h_t=−a_t, the pairwise criterion is on the chosen a sequence itself. At a hard budget `κE ≤ 2η+D`, every distinct t,u obey
```
|a_t−a_u| ≤ |a_t|+|a_u| ≤ 2η+D ≤ 2η+D|t−u|.
```
Thus respond **zero at each step**. A deterministic policy chooses the same next action in the two worlds. By induction each past zero prefix is feasible, so the next action on it must obey the hard pathwise budget; the enlarged prefix is again feasible in both worlds by the displayed criterion. Stopping never resolves the sign. If the policy does not stop, the infinite bounded-amplitude path uses the same supremum construction and is feasible, violating finite termination. This proves the **adaptive** lower bound, not merely a pair of fixed schedules.

For the upper bound, choose any two adjacent amplitudes with `|a_2−a_1|>2η+D`. The difference of their reports is the signed ideal gap plus residual at most 2η+D. Either one dark plus one driven shot, or two antipodal shots with half the total amplitude each, makes energy approach the same infimum. If the only two permitted informative times are separated by L slots, the same argument gives exact infimum `(2η+DL)/κ` for that two-shot menu. In particular:
- **D=0:** exact 2η/κ, even though the zero offset itself was never calibrated in advance.
- **η=0, finite D:** exact D/κ, still a strict threshold (if D=0 any positive gap works).
- **D unbounded:** each shot's independent zero can absorb the entire signal; choose y_t=0, e_t=0 and b_t=−s a_t on the complete adaptive trajectory. No finite budget, even arbitrarily large, identifies.

## 3. Many signs: exact fixed time–energy tradeoff

Put T=2η+D and assume D finite. Compare two worlds differing only at channel i. Their half-contrast is zero elsewhere and ±a_t on its measured visits. If the **total** amplitude spent on that bit is ≤T, any two distinct contrast values differ by at most T and meet the criterion in Section 1. Every bit therefore needs strictly more than T amplitude under any fixed schedule, at energy infimum `T Σ_i 1/κ_i`.

Use a single dark shot, then measure each of the n bits once with amplitude just above T. Subtract the known ideal signal of the **preceding** sample (zero at the start; its sign was already decoded otherwise) and then take the adjacent difference. This reconstructs the next sign with residual at most T. Equivalently, any pair of worlds has a first changed slot, adjacent to an unchanged one, and violates the collision criterion there. Thus n+1 slots suffice; no new dark exposure is needed for each bit.

With **exactly n slots**, all n must be different bits (an entirely unmeasured sign can flip). For n≥2, every amplitude must exceed T by the singleton argument. Additionally, consider a global flip with the signs chosen to align with the known pilot polarities, so its half-contrast is `z_t=|a_t|`. Some difference in magnitudes must then exceed T, hence some amplitude must exceed 2T. This costs at least another T on one block, optimally at the greatest κ_i. Conversely, place one such high pilot just above 2T and all the others just above T, with high-to-neighbor gap strictly above T. A partial flip has a changed/unchanged adjacent boundary. A full flip is separated by the high and its neighbor whether their contrast signs agree or oppose. This gives exact **fixed** n-shot infimum `T Σ_i 1/κ_i+T/max_i κ_i`, with a strict margin. With fewer than n slots at least one bit is unmeasured; with n=1 a single shot never works because the initial offset is free.

For comparison, a universal adaptive lower bound is `(T/2) Σ_i 1/κ_i`. It suffices for the adversary to choose each bias in [-D/2,D/2], automatically satisfying every adjacent drift constraint. On a fixed all-positive world, return zero at any amplitude ≤η+D/2, and its exact signed signal at any stronger amplitude. An untested-above-threshold bit can flip along the same transcript, with admissible bias and noise. Hence on this one path all bits must cross that half threshold. This is not claimed tight for general D.

## 4. Two signs: feedback is strictly better for 0≤D<η

Equal gains. Take one dark shot at t=0. At t=1 and 2, consecutively read bits 1 and 2 with positive amplitudes A,C. Normalize reports p=y_1−y_0 and q=y_2−y_0. The decoder can find the feasible bit pairs exactly by Section 1. There are at most two if A+C>3η+2D:

1. Any mixed pair requires either `p−q≥A+C−2η−D` or the reverse, according to its signs. This positive lower gap fixes the direction, so the two different mixed worlds cannot coexist.
2. If both ++ and −− fit the first three reports, the pairwise comparisons of each report to the dark one give
   `p∈[A−2η−D,−A+2η+D]` and
   `q∈[C−2η−2D,−C+2η+2D]`.
   These intervals imply `|p−q|≤4η+3D−A−C`, which is strictly smaller than the gap demanded by either mixed world.

If two candidates remain, select a bit on which they differ. At t=3, repeat that bit with reversed polarity, using magnitude v. Its original positive reading at lag 2 (bit 1) or lag 1 (bit 2) yields a reliable signed contrast when `A+v>2η+2D` or `C+v>2η+D` respectively. The same v can cover either choice. Balance the lag with unequal amplitudes:
```
A = 1.5η + 1.5D + ε ,
C = 1.5η + 0.5D + ε ,
v = 0.5η + 0.5D .
```
With ε>0 the total is `3.5η+2.5D+2ε`. Strict saving against the fixed infimum `4η+2D` is possible exactly when D<η **for this comparison of bounds**. This is a sufficient region for adaptive gain, not a claim that feedback cannot help outside it. As an explicit normalized example with D=0.2η, choose A=1.81η, C=1.61η, v=0.60η: total **4.02η/κ** versus fixed infimum **4.40η/κ**. Running the same design on disjoint bit pairs and using a fresh dark start each time yields a linear absolute energy gap for arbitrarily many equal-gain signs in that regime. The first two active pilots are fixed; the choice of their final remeasurement is genuinely transcript-dependent. No claim of minimum adaptive energy or equal slot count against the n+1 fixed optimum.

## Reproduce and scope

```sh
lean --trust=0 -DwarningAsError=true ScalarDrift.lean > /tmp/emff-scalar-axioms && cmp lean-axioms.txt /tmp/emff-scalar-axioms
python3 verify.py > /tmp/emff-scalar-results.json && cmp results.json /tmp/emff-scalar-results.json
sha256sum -c SHA256SUMS
```
Lean 4.19.0 checked 22 declarations in integer units: Lipschitz-envelope necessity and sufficiency, general exact collision construction in **doubled** integer output units (the real midpoint need not lie on the original integer grid), the single-sign zero transcript and energy cap, reverse-sign and dark-reference inequalities, two-bit candidate exclusions and explicit strict budget arithmetic. [Axiom output](lean-axioms.txt) contains only the standard axioms. The continuous extension, hard-budget policy argument, fixed-slot classification and composed adaptive guarantee are written rather than end-to-end Lean formalized. CPU replay independently compares 176,463 interval sequences against stepwise reachable intervals, exactly enumerates 644,809 two-sign grid report pairs (none permit more than two labels), exercises 3,395,790 reverse choices with bounded perturbations, and checks two weighted six-bit fixed schedules against all 2,016 world pairs. These are computational witnesses, not a hardware or performance benchmark.
