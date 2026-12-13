# One exact point on the width–write frontier

## Fixed law and score

The state consists of two 12-bit words X,Y, initially zero. Let
R rotate a word right by one bit. Put p(z)=(9+6·(z mod 2))/96.
Sample a letter a from 0,…,7 with probabilities

    P(0)=p(X),   P(1)=p(Y),   P(2)=…=P(7)=(1−p(X)−p(Y))/6.

All entries are at least 9/96. Update X to R X XOR f(a), where f
places the three bits of a at positions 0,4,8 from low to high. Update
Y to R Y XOR g(a), where g(0)=0 and g(1),…,g(7) rotate the word
v=1 XOR R1 XOR R²1 XOR R³1 XOR R⁴1 by 0,1,−1,2,−2,3,−3 respectively.

At time t=0,…,15 the deterministic agent predicts P(0) from its own
12-bit register and t, then sees a and updates. It cannot read X or Y.
Charge the Hamming distances of its first four changes, summed on
each path. Updates after that are unrestricted and unbilled. The
other calls and the computations between calls share no extra mutable
state. Score all 16 reports, averaging under the actual conditional
law. MAE means absolute error against p(X). Excess Brier means binary
Brier risk minus the full-history oracle risk, equivalently squared
error against p(X) by conditioning. The thresholds are 1/20480 and
1/655360, respectively.

## Why eight cannot work

Call the first four letters old. Their 4,096 possible strings give
distinct X at the cut: the four ages of each of the three input bits
occupy disjoint coordinates. For two different old strings let j be
the first differing coordinate of these X words, 0≤j≤11. Along any
common continuation, the XOR of the two states rotates. Thus the first
j post-cut predictions have the same true probability, and at index
j the two probabilities differ by 1/16. This is true for **all**
continuations. The continuation probabilities themselves can differ.

### Common continuation mass

Let P(w),Q(w) be the two conditional probabilities of a j-letter
continuation. We show

    ∑_w min(P(w),Q(w)) > 2/3.

Use integer row numerators p,q over 96. Before disagreement the X
low bit is the same. If the Y low bit also agrees, take a bridge weight
u=1000p per column. Otherwise the possible pairs and weights are:

| Pair, either order | u |
|---|---:|
| Equal | 1000p |
| 9 and 15 | 11618 |
| 12 and 13 | 12489 |
| 11 and 12 | 11489 |

In every row ∑u≥95520 and u²≤1000²pq in each column. For the product
weight W of a common path, iteration gives ∑W≥95520ʲ and
W²≤1000^(2j)·A·B, with A=96ʲP(w), B=96ʲQ(w). No independent sampling
assumption is needed; the two rows can depend on the shared past and
on different old histories.

For A≤B, (2A+B)²≥8AB by the square (2A−B)²≥0; reverse roles otherwise.
Since 113²≤8·40², we obtain

    113 W ≤ 40·1000ʲ (min(A,B)+A+B).

Sum and divide by 40·1000ʲ·96ʲ. This yields the overlap lower bound
(113/40)(199/200)ʲ−2, strictly greater than 2/3 through j=11.
This is an integer surrogate for the affinity argument; in particular
the proof does not multiply one-step total-variation overlaps.

### A collision must cost risk

Scale the loss by 16 for MAE or by 512 for excess Brier. For the
two opposing truths 3/32 and 5/32 and any common report, the two
scaled losses sum to at least one, by the triangle inequality or by
minimization of the sum of two squares at 1/8. If old histories reach
the same register, every common continuation gives the same report at
the first disagreement. Weighting by the smaller of the two path
masses shows that the two conditional expected scaled losses at that
time sum to more than 2/3. Thus at most one old string per endpoint
can have conditional expected scaled loss strictly less than 1/3 at
**each** of its 12 remaining times. Every other string pays at least
1/3 in cumulative expected scaled loss, possibly at a different time.
No representative's loss is charged repeatedly.

Radius eight about the initial word contains 3,797 endpoints. For
the integer old path probabilities Wᵢ over 96⁴, the finite row sum is

    ∑ min(Wᵢ,13068) = 52911117.

Discarding up to 3,797 strings can remove at most 3797·13068 from that
clipped sum. The remaining actual probability is therefore at least
3291921/96⁴ = 40641/1048576. The independent sorted enumeration gives
this same value for the least likely 299 old words. Dividing this mass
by 3, then by all 16 ticks and then by the appropriate loss scale,
gives MAE ≥13547/268435456 and excess Brier ≥13547/8589934592. Each
is above its target. The argument is repeated separately for each
loss; the two sets of inexpensive histories need not coincide.

## A nine-change writer

Use four successive three-bit cells. For t=0,1,2, replay the earlier
cells from zero to reconstruct the current low bits x,y, then write
the following permutation of the new input. Each row can be inverted
from the cells already decoded.

    x y    0 1 2 3 4 5 6 7
    0 0    7 6 5 4 3 2 1 0
    0 1    7 0 5 2 3 4 1 6
    1 0    0 7 2 5 4 3 6 1
    1 1    0 1 2 3 4 5 6 7

Let q be the popcount of these nine wires, exactly the changes already
made. At t=3 compute the row again from this register. In the last cell
write z for the fourth letter a using only the available changes:

* q≤6: z=a, a singleton.
* q=7: let d=2 in row 11 and d=0 otherwise; z=a if a≤d, z=a−1
  otherwise. Only the pair d,d+1 is merged; represent it by d.
  All seven cells 0,…,6 use at most two changes.
* q=8: encode floor(a/2) using the four codes 0,1,2,4 in that order.
  Use the even letter in each pair as its representative.
* q=9: z=0 for all inputs; choose representative 6.

This policy uses at most nine changes on every old word. The first
four reports precede the corresponding writes and are exact. At the
cut t=4, report 1/8 for a merged class and the true probability for
a singleton. Reconstruct X from the saved three letters and the
representative of the last one. On the next **unbilled** update, use
the newly observed letter to advance this reconstructed X, replacing
the register by its ordinary binary word. Continue advancing that
word normally. Replay is combinational; q, the row, the representative
and the merge flag are functions of the register, not separate state.

Let a' be the representative. The difference at t=4 is f(a) XOR
f(a'). Its bit zero will not return after this report within the
remaining window. The total number of wrong-bin reports in the last
11 ticks is therefore the popcount of (a XOR a') shifted right by
one, independently of the value of the shared suffix. This is why
merging the low bit differs from skipping the entire update. The
q=9 exception can also affect later answers.

The true prefix weights and cumulative unnormalized losses are below;
each row sums over the old words, with all suffixes marginalized.
The two right columns use 32 times absolute and 1024 times squared
error before multiplying by the path numerators.

| q | path numerator over 96⁴ | absolute ×32 | squared ×1024 |
|---|---:|---:|---:|
| 0…6 | 79729920 | 0 | 0 |
| 7 | 4268160 | 903960 | 903960 |
| 8 | 866592 | 866592 | 866592 |
| 9 | 69984 | 198288 | 326592 |

Dividing the column sums by 96⁴, by 16 reports and by the loss scale
gives MAE 9115/201326592 and excess Brier 9709/6442450944. Both are
strictly below threshold. The machine uses 4,017 cut registers:
3,944 singletons, 72 pairs and one eight-way class. Its expected fee
is 13496453/2359296, which is not asserted to be minimal.

For exact forecasts the cost is twelve by the preceding package:
all 4,096 cut registers must occur, including the antipode. Using
three independent bits per letter suffices. The nine-change equality
only concerns the stated positive tolerances and the four-update bill.
