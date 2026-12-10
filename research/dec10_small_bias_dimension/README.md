# When the resetting zero is small, the first useful dimension grows as η/B

Consider the [registered independent-sign model](https://github.com/20171806011/EM-FloatFormer/commit/c1b25b2c809143ffa9a73f6d135fb35db8428e5d): in a shot the policy chooses signed half-gaps tᵢ, and receives all labeled outputs yᵢ=sᵢtᵢ+z+eᵢ. The hidden signs are fixed across the run; the offset |z|≤B is shared within a shot and resets arbitrarily between shots; independently bounded local errors satisfy |eᵢ|≤η. A policy must terminate and identify the entire sign word on every legal history. Its hard budget charges Σ|tᵢ|/κ across all shots, with the same κ>0 on every channel. This is not average cost, hardware energy or a statement about Gaussian noise. Assume η>0, 0≤B≤η, and write T=η+B.

**Dimension-uniform lower bound.** In every dimension n≥1 satisfying (n−1)B≤η, the adaptive and fixed energy infima both equal nT/κ. No policy attains this value. For B=0 this holds at every finite dimension.

**Consequence.** For 0<B≤η let N(B) be the first dimension with a strict adaptive saving. Then

    floor(η/B) + 2 ≤ N(B) ≤ floor(2 + 2η/B) + 1.

Thus N(B)=Θ(η/B) as B/η→0. A tiny but nonzero shared bias is qualitatively different from a known zero: for every B>0 in this range some sufficiently wide register can benefit, but **the number of independent channels needed diverges** as the zero uncertainty vanishes. The multiplicative constants in this bracketing do not match and this is not an exact formula for N(B).

## Why a weak shared offset cannot pay for a handful of channels

The adversary retains a **full sign subcube**: k independent coordinates remain free, the rest have fixed signs compatible with one common transcript. Initially k=n. On each shot sort the magnitudes on these k axes: a₁≤⋯≤aₖ. Choose the prefix of the **smallest sorted amplitudes** with **largest cardinality q** satisfying:
- q=0 is always allowed;
- if q≥1 then a_q≤T;
- if q≥2 then a_{q−1}+a_q≤2η.

Fix all r=k−q other previously free signs arbitrarily. Report their signed ideals and the signed ideals on every previously fixed axis; pilots on fixed axes may be arbitrarily large. Report zero simultaneously on all new free axes. This is a *single raw report vector* compatible with each of the 2^q entire sign words, not a collection of different pairwise reports. Indeed, for q≥1 put u=a_q and d=(u−η)₊. For every candidate word choose the offset −d times the normalized sign on the u axis. Its observation is within η of zero, and every other free coordinate has absolute center at most a_{q−1}+d≤η (for q=1 take the next-largest amplitude as zero). Here d≤B≤η, so all fixed-output observations tolerate exactly this offset as well. For q=0 use offset zero. Previous shots are unaffected because their offsets may reset.

**A disappearing dimension costs strictly more than T in amortized accounting.** There is nothing to charge when r=0. For r>0 let u=a_{q+1}. If q=0 then u>T by maximality. Whenever u>T, the r dropped amplitudes alone cost at least r·u>rT. Otherwise q≥1, u≤T, and v=a_q satisfies v+u>2η by maximality. As v≤u this implies u>η. Counting also the shot's amplitude v on the one retained axis gives, for varying-axis spend S,

    S ≥ v + r u = (v+u)+(r−1)u > 2η+(r−1)η = (r+1)η ≥ rT.

The last inequality uses r≤n−1 and (n−1)B≤η; equality at that endpoint causes no difficulty. Amplitudes on all previously fixed coordinates are additional nonnegative expense, so total shot cost can only be larger. This accounting does not permanently charge v to its own bit: it is counted once as part of this particular shot's real spend. It may be probed again later only at further expense.

The sum of r over all shots on the constructed history equals n−k. A terminating correct policy must reach k=0; at k>0 at least two words remain compatible with the entire observed history. Summing the strict per-shot inequalities on the shots that drop coordinates gives total amplitude >nT. Infinite stalling violates guaranteed termination. Conversely, fixed targeted shots of amplitude T+δ read each sign correctly from its absolute output, at total n(T+δ)/κ for arbitrary δ>0. This proves the theorem without a bound on the number of adaptive rounds.

## The matching order upper bound

For n>2+2η/B use an identical first magnitude A=η+B/2+δ on every axis, with δ>0 sufficiently small. For a fixed first report, sort compatible worlds by their possible offsets (select one feasible offset per world). If one coordinate went from − to + as the offset increased, its two noiseless centers would differ by more than 2η, contrary to a common report. Hence the signs are coordinatewise nonincreasing in offset. Two different adjacent worlds must flip some + to − and their offsets must differ by at least 2(A−η)>B. Three distinct worlds would require total offset span >2B and cannot coexist. Any surviving pair differs on a known coordinate; use a single fresh shot of amplitude just above T there, selecting the sign from its absolute output. Worst-case amplitude tends to n(η+B/2)+T<nT. For the fixed baseline nT here, see the independent fixed-schedule characterization: equivalently, any fixed schedule of total amplitude ≤nT has at least one axis with aggregate spend ≤T and therefore magnitude ≤T on every shot. The two words differing only there have overlapping full reports at each shot: choose opposing permissible offsets with magnitude (|tᵢ|−η)₊≤B≤η, all fixed outputs reporting their ideals. Resetting the offset gives a common whole transcript. Thus the displayed adaptive upper truly beats *all fixed schedules*. Choosing the least integer n satisfying the upper criterion and the first integer not ruled out by the lower criterion gives the stated bounds.

## A limit of the proof, not of adaptation

The factor-one side of the dimension bound is sharp for this **one-shot charge to loss of full-subcube dimensions**. If (n−1)B>η, take all current amplitudes η+δ for a small 0<δ<B with nδ<(n−1)B−η. On any report no complete Cartesian square on any two coordinates can survive: the two mixed-sign corners (+,−) and (−,+) require y₁−y₂ to be simultaneously at least 2δ and at most −2δ. Hence at most one coordinate can be left fully free, regardless of the chosen report. But the shot spends n(η+δ)<(n−1)T. No such per-shot full-cube charging proof extends beyond this threshold. This says nothing about alternative adversaries retaining non-Cartesian sets such as corners or prisms. The gap to the constructive factor two is a genuine remaining question.

## Reproducibility and formal scope

```sh
lean --version  # Lean 4.19.0, release 6caaee842e94
lean --trust=0 -DwarningAsError=true SmallZeroDimension.lean > replay.log
cmp small-check.log replay.log
python3 check_prefix.py | diff - prefix-counts.tsv
```

Eight axiom-audited Lean declarations check the common-offset scalar caps, amortized charge in both branches, transfer to smaller remaining dimension, telescoping expense, and the mixed-sign counterexample to an overstrong proof method. They use integers of **unbounded** size, not a finite lattice search. For exact rational amplitudes use a common scale; the corresponding real inequalities (with integer dimension n,r) also follow directly from the displayed identities and order rules. Feasibility of raw transcripts, the arbitrary-depth induction, and the global upper protocol are written rather than end-to-end Lean theorems. The replay enumerates small ordered amplitude profiles, including all retained sign words at each chosen prefix; it supports the written argument but is not needed for its universal scope.

An independent root replay, `python3 verify_cube.py | diff - cube.tsv`, checks another 88,168 sorted amplitude profiles with 56,550 strict drop charges.
