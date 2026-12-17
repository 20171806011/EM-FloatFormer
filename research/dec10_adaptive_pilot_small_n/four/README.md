# Four channels: why a six-world ambiguity survives feedback

All gains equal κ; use normalized energy κ times the physical pilot energy so a shot costs the sum of absolute amplitudes. Let m=min(B,η), with m=η for unbounded B, and T=η+m. The exact minimum-energy infimum is 4T/κ and the boundary is impossible. Any strictly larger budget is achieved by four fixed axial shots just above amplitude T. No assumptions about averaging, correct guesses, or measurement overhead enter this guarantee.

## Local ambiguity moves

When a subset of signs varies, set all its reports to zero and each remaining report to its common ideal signal. If the sum of amplitudes on the varying subset is at most T, this vector is realizable in every candidate world: the bias intervals centered at the negative variable ideal signals have pairwise intersections (their centers differ by at most T≤2η), and each meets the unchanged channels' common interval [−m,m]. Intervals in one dimension then share a point. Call this a *quiet* move.

A one-coordinate edge survives any shot with amplitude at most T on that coordinate, by choosing opposite offsets of magnitude m and evaluating every other output at its known ideal signal. Thus it cannot be resolved on a residual budget at most T.

A 3-world path with two distinct one-coordinate edges cannot be resolved on a budget at most 2T, regardless of the orientations of the flips. Respond quietly until the two variable amplitudes have sum >T; then one of the two amplitudes is at most T, so its edge survives, with less than T total left. Before that crossing all three worlds remain feasible.

For constructing a fresh 3-world path within a full square, orient both flips from negative to positive *after* absorbing the current shot's polarities. For amplitudes x,y the biases can decrease by 2(x−η)₊ and 2(y−η)₊ along the path, with initial bias +m. If H=(x−η)₊+(y−η)₊≤m, their span is at most 2m and all three biases are legal. At an active channel, comparing sign patterns on the same side of its flip uses only the bias span. Comparing opposite signs uses an offset drop of at least 2(amplitude−η)₊ and at most 2m≤2η, so its three centers have width at most 2η. At each output report any point in the intersection of the three η-intervals. A third bit, at amplitude z, can be **free** in all three worlds if z+H≤η: its six centers have width 2z+2H≤2η. Thus the path times bit is a feasible six-world set. This criterion controls width at every channel, not just pairwise collisions.

## The six-world set itself costs more than 3T

Suppose the current sign set contains a 3-world L on coordinates x and y, times a free bit z, with any other coordinates fixed. We write x,y,z for the subsequent shot's absolute amplitudes as well. With at most 3T of budget, respond quietly until a shot has variable total >T (the budget still charges all actual amplitudes).

- If the variable total exceeds 2T, at least one variable coordinate has amplitude ≤T, because all three above T would overrun the entire budget. A singleton edge survives and less than T remains.
- Otherwise the variable total is at most 2T. If z>T, then x+y<T; fix the free bit to retain the original L with a quiet report. If z≤T, take a=min(x,y)≤T; the original L contains an edge on that coordinate, whose product with z gives an intact square. If a≤η or z≤η, the other's excess is at most m. If both exceed η, the other L amplitude is at least a>η and a+z≤2T−η≤2η+m. Therefore the two chosen excesses sum to at most m, and the square gives a common report on the monotone path just constructed. In either case more than T has been charged, leaving less than 2T for the retained 3-world set.

No eventual successful stopping is possible on the resulting common history.

## Four-coordinate first crossing

With original normalized budget at most 4T, respond quietly until a shot with total E>T. If no such shot occurs, all 16 worlds remain. Sort its absolute amplitudes a≤b≤c≤d, after reading the selected action, not in advance.

- **T<E≤2T.** Fix the bit of amplitude d. If c≤η, all three remaining bits are free via b_bias=0 and suitable local errors. Their cube itself needs more than 3T by the three-channel proof; this cube bound also allows extra fixed outputs, since each adversarial construction keeps their centers within the required error width. Otherwise use b,c for the path and a as the free bit. If b≤η, then a+c≤E/2≤T by sorting, so a+(c−η)≤m. If b>η, then a+b+c≤2T−η and a+(b−η)+(c−η)≤2m−η≤m. In either case a+(b−η)₊+(c−η)₊≤m≤η, so the six-world set survives, with less than 3T remaining.
- **2T<E≤3T.** The two smallest amplitudes are each at most T, and their sum is at most E/2≤1.5T≤2η+m. Hence their excesses sum to at most m. A three-world path survives with less than 2T remaining.
- **3T<E≤4T.** Some amplitude is at most T. Keep its singleton edge with less than T remaining.

With T=0 the equality budget gives only zero signals and is ambiguous. For T>0 the same argument applies whether or not the policy uses a fixed shot limit; it needs only guaranteed eventual recovery.

## Evidence scope

`SmallPilot.lean` checks the integer interval, prism, singleton, and residual-cost lemmas used here (17 printed statements). The combination into a full four-channel adaptive decision theorem is written above, not certified end to end in Lean. `verify_shapes.py` exhausts ordered integer amplitude profiles for the stated local constructions and saves the resulting counts; it is not a continuous proof or a real instrument run.

## A reusable chain bound (written)

If a current candidate set is a chain of M+1 worlds and each of its M successive moves flips a nonempty group of coordinates, with groups disjoint, the normalized energy infimum is T ceil(log₂(M+1)) for M≥1. This assumes there are at least two registered outputs and the candidate chain is known to the decoder. The same lower bound applies to any candidate set containing the chain.

For the lower bound put k=ceil(log₂(M+1)), so M≥2^(k−1), and suppose the remaining budget is at most kT. Keep the whole chain via quiet replies until the first shot whose sum of amplitudes on varying coordinates exceeds T. If it never happens, the chain remains ambiguous. Otherwise let j satisfy jT<E≤(j+1)T for that sum. Because E≤kT, 1≤j≤k−1. The original chain has room for 2^j disjoint consecutive groups of subpath edges, each of length 2^(k−j−1). As 2^j≥j+1 and each flipped coordinate occurs in at most one such subpath, one subpath has amplitude sum at most T. It can therefore share a report, while the remaining budget is below (k−j)T. Induct on k; for k=1 no crossing is possible at the boundary. At T=0 the zero-amplitude transcript does not separate even one edge. A median split of the known chain is implemented by reading any one coordinate that changes at that split, at amplitude strictly above T with a dark reference. At most k such splits suffice. This argument proves the cost even allowing signed multi-coordinate probes, not just binary-probe counting.
## Why stronger uniform rankings cannot close n=5 or n=6

Now take unbounded B, η>0. Consider an initial full-panel shot with common absolute amplitude η+d, d>0; the known signs of the pilots can be absorbed into the labels. Partition the n ranked channels into q nonempty successive groups. Use first report y_j=(2j−q−1)d on every channel of group j. For cutoff k=0,…,q, let the first k groups be negative, and choose bias b_k=(2k−q)d. The induced errors belong to [-η,η] whenever `(q−1)d≤η`: a still-positive group j>k has error −η+2(j−k−1)d, while a negative group j≤k has error η−2(k−j)d. Thus *the same first report*, including ties within groups, can preserve a genuine q-edge disjoint-flip chain.

- If 0<d≤η/3, use q=4. The followup cost is >6η, so the first cost n(η+d) plus this exceeds 2nη for n=5 or 6.
- If η/3<d≤η, use q=2. The followup cost is >4η, and n(η+d)+4η>2nη for n=5 or 6.
- If d>η, the first shot alone costs >2nη.

A first equal-amplitude shot at amplitude ≤η has a possible all-zero report (bias zero) preserving the entire cube. It gives no guaranteed progress and cannot be where an adversary is forced to lose candidates. These statements do not rule out unequal-amplitude first shots or arbitrary mixtures of unequal later actions at n=5,6. They explain why merely increasing the strength of the original rank-once step cannot create a five- or six-block separation.

