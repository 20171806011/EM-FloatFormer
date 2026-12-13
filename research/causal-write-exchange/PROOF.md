# A priced burst of online writes

## 1. Source and accounting

Fix k=5m+4, m≥0 and n=3k. The old and future words are not independent.
We retain the exact near-uniform law of the preceding average-width
problem. Interpret n bits as an integer with low bit at coordinate 0.
Let R be right cyclic rotation by one. Start X=Y=0. Define p(z)=9/96
when z is even and 15/96 when odd. Emit a passive letter a∈{0,…,7}
according to

    Pr(0)=p(X),   Pr(1)=p(Y),   Pr(2)=…=Pr(7)=(1−p(X)−p(Y))/6.

The four possible rows in units of 1/96 are (9,9,13×6), (9,15,12×6),
(15,9,12×6), (15,15,11×6). All letters have probability at least 9/96.
After emitting a, update X to R X XOR f(a), Y to R Y XOR g(a). The
three bits of a go to positions 0,k,2k of f(a). For v equal to the XOR
of the first five rotations of the low unit, g(0)=0 and g(1),…,g(7)
are Rʲv for j=0,1,−1,2,−2,3,−3 respectively. No input is chosen by
the agent. X asks for Pr(0); Y for Pr(1), as separate tasks.

A deterministic controller has a zero-initialized b-bit register,
time-indexed readout and time-indexed update map. Forecast from the
current word and public time, reveal just the next letter, replace the
word by any b-bit word, repeat. No other state can cross a tick. If qᵢ
is the word after i arrivals within the window, let

    C = ∑_{i=1}^k Ham(qᵢ₋₁,qᵢ).

An update is one abstract replacement. Bit changes are charged, including
repeat changes of the same coordinate across ticks. Combinational gates,
activity inside those gates, public time, read-only logic and the last
3k replacements are not charged. This is not a bound on whole-machine
energy, delay or dynamic switching inside a circuit. A **hard** total
budget r means C≤r on every path; an **expected** budget means E[C]≤r
under the genuine path distribution. Neither is a per-tick cap.

Given any fixed preceding history h for the converse, draw 4k letters
and score their 4k preceding predictions, starting immediately after h.
Equivalently evaluate a uniformly sampled tick not revealed in advance.
No reset or special signal is provided. The two costs are absolute
error against the conditional probability and expected excess Brier.
The latter equals squared error against the probability, by expanding
the binary score and subtracting its conditional oracle risk. All
constructions below begin with the empty history, not an arbitrary
unknown h.

## 2. Lower bound on mean toggles, not just a reachable radius

Index the full paths by i and give them integer probability weights wᵢ
with common denominator T=96^(4k). Each row sums to 96 and its squares
sum to at most 1176; iterating the conditional law gives

    ∑wᵢ=T,    ∑wᵢ²≤1176^(4k).

Fix task X. Threshold each prediction at 1/8, high at equality. Count
mistakes eᵢ only on the last n reports, including the one just after the
first k updates. A mistake costs at least 1/32 in absolute error and
1/1024 in excess Brier. Either tolerance in the README, divided over
**all** 4k reports, implies E[e]≤k/160. Let dᵢ=Ham(q₀,qₖ); always
dᵢ≤Cᵢ, including when the agent flips some wires back.

The map sending a path to (actual n-letter suffix, qₖ, n-bit mistake
mask) is injective. For equal suffix and register, deterministic
updates give the same threshold decisions at every common prefix.
The mask recovers the true low bits. Along a common continuation the
XOR of two X states merely rotates, so all n initial XOR bits must
vanish. The old k letters are then unique: they occupied the n distinct
positions jk−t modulo n for j=0,1,2 and ages t=0,…,k−1, plus one fixed
translation from h. The suffix is side information only for a converse
decoder. Neither equal suffix laws across old strings nor an independent
suffix is assumed. No forced rare continuation is used.

Put B=30k+b, Lᵢ=10eᵢ+dᵢ and F(B,z)=3^z 4^(B−z) for 0≤z≤B.
For the square of this weight each changed register bit contributes
9 and each unchanged bit 16; each mistake contributes 9¹⁰ and each
correct position 16¹⁰. Summing over injectively occupied cells gives

    ∑ F(B,Lᵢ)² ≤ 8^(3k) (16¹⁰+9¹⁰)^(3k) 25ᵇ.

This retains each endpoint's actual distance, rather than imposing a
single Hamming ball on every path. For S=∑wᵢ F(B,Lᵢ), Cauchy gives

    S² ≤ Dᵏ 25ᵇ,      D=1176⁴ (16¹⁰+9¹⁰)³ 8³.

Assume now that both a loss tolerance and the contrary write inequality
hold. Write Δ=max(0,b−3k). Then

    32 E[L] ≤ 32·10k/160 + 34k − 25Δ = 36k − 25Δ = A.

In particular 0≤A≤32B. An entirely integral tangent argument yields

    S³² ≥ T³² 3ᴬ 4^(32B−A).

Indeed, expand the 32-fold product of the finite weighted sum. In the
power expansion each tuple has total exponent z and product weight
F(32B,z); its weighted average exponent is at most A. Sum

    (4+A) F(32B,A) ≤ 4 F(32B,z) + z F(32B,A).

This is the supporting-line inequality for a geometric sequence of
ratio 3/4. Below A it follows from (4+j)3ʲ≤4·4ʲ for j=A−z. Above A
it follows from 4·4ʲ≤4·3ʲ+j4ʲ for j=z−A, immediate for j≥4 and
checked at j=0,1,2,3. This expansion asserts no independence of letters.

The strict reverse inequality follows from these integer comparisons:

    D¹⁶ 25⁴⁸ < 96¹²⁸ 3³⁶ 4¹⁰²⁰,
    4³² ≤ 25¹⁶,       25¹⁶ 3²⁵ < 4⁵⁷.

At b=3k the first comparison raised to k is the required contradiction.
Its left/right ratio before taking the k-th power is strictly between
979103/10⁶ and 979104/10⁶. For each bit removed below 3k, the left
bound loses a factor 25¹⁶ while the right loses just 4³². Above 3k,
each extra bit increases the left by 25¹⁶ and the right by 4⁵⁷/3²⁵.
Thus a controller meeting either tolerance must satisfy

    32 E[C] + 25 max(0,b−3k) > 34k.

Consequences: if E[C]≤k then b>77k/25, and if b=3k then E[C]>17k/16.
Every pathwise total budget r obeys the same necessary inequality with
r replacing E[C]. Under a separate protocol where only stays, one-flip
and two-flip ticks are allowed, C≤k plus the number of two-flip ticks;
thus at b=3k their expected number must exceed k/16. This last implication
is a necessity only. For Y, the inherited rotating-column implementation
uses 3k wires and at most one flip per tick, even after the burst:
store a syndrome in the frame R⁻ᵗ and toggle the column for R⁻⁽ᵗ⁺¹⁾g(a).
There are at most 3k distinct nonzero columns.

## 3. The exact point at b=3k

Suppose all predictions are exact starting from zero. Every old
k-letter word must lead to a distinct register: append any one common
suffix and compare the n true low-bit outputs, as above. Full support
makes this necessary even for zero average error. There are 8ᵏ=2^(3k)
old words, so at width 3k every register word is occupied. One old
word reaches the antipode of the starting register; that path needs
at least 3k toggles. Conversely the implementation below needs at most
three per paid tick. Hence the minimum hard **total** is exactly 3k.
The same count shows 3k is the smallest possible exact width. It
does not show that the *expected* cost must equal 3k.

## 4. A causal adaptive code with no extra counter

From the zero start, lay out k disjoint three-bit cells in a zero
register. The first t cells encode the history after t≤k arrivals.
Recover the previous letters in order: at each cell, compute x,y, the
two low bits of the source state from the already decoded prefix, then
look up the unique inverse in this table. Columns are the new input a;
entries are the integer cell values to write.

    x y    0 1 2 3 4 5 6 7     mass by popcount 0,1,2,3  (units /96)
    0 0    7 6 5 4 3 2 1 0             13 39 35  9
    0 1    7 0 5 2 3 4 1 6             15 36 36  9
    1 0    0 7 2 5 4 3 6 1             15 36 36  9
    1 1    0 1 2 3 4 5 6 7             15 37 33 11

Each row is an invertible permutation assigning cheaper cells to
higher-probability letters. The conditional expected number of toggles
is at most 136/96=17/12. This is a rowwise claim, not global optimality.
The entire observed prefix is reconstructed only from the paid register
and t; the encoder does not see the true state as an extra input.
The inverse can be unrolled into finite combinational logic. This is
not constant computation per step. Once t=k the register still contains
the code and supplies the first continuation prediction. On the next,
**uncharged**, update, use the decoded X and fresh letter to form the
new X, now stored in ordinary binary. Continue with that representation.
This construction is exact, uses at most 3k toggles on every path,
and has E[C]≤17k/12 from conditioning on each row separately.

To enforce a hard budget r, count ones in the register before each
paid update. If the proposed new cell's popcount plus this count would
exceed r, skip that cell. Never revisit a paid cell. Even after a skip
the register's popcount is exactly the paid cost so far. No hidden
counter, overflow flag or sentinel is required. Read a skipped cell
as 000, a legal code: bad paths need not be identifiable. The
implementation stays exact whenever the **uncut** cost U is ≤r.
On all other paths every report remains in the two allowed bins,
so absolute and squared costs are bounded by 1/16 and 1/256.

Take r=⌊3k/2⌋. Conditional on the actual previous prefix each uncut
increment c satisfies

    E[9ᶜ 8^(3−c) | prefix] ≤ 58,395 / 96.

This follows from the four rows above. Iterating gives
E[9ᵁ8^(3k−U)]≤(58,395/96)ᵏ. On U>r, the square of that weight is
at least 72^(3k). Lower-bound the first moment on that event and
then square the inequality to obtain

    Pr(U>r)² ≤ [58,395²/(96²·72³)]ᵏ
             = (378,886,225 / 382,205,952)ᵏ.

For k≥1800 this is strictly below 1/2560², certified by an integer
power comparison at 1800 and monotonicity. Thus all 4k reports together
have MAE <1/40960 and excess Brier <1/655360. In particular both
required thresholds hold. The first permitted k in the family at or
above this sufficient cutoff is 1804. The cutoff is not claimed optimal.

## 5. Independent small-instance check

For k=4, the exact CPU checker evaluates this particular code at every
hard budget 0,…,12, for all 4,096 old strings. It sums over the suffix
analytically: at the cut, the true X and reconstructed X may differ.
Every common next letter rotates their XOR without changing it otherwise.
The number of erroneous continuation reports is the popcount of the
cut discrepancy for **every** realized suffix. The whole 16-report score
therefore sums the first four errors plus this count with the actual
probabilities of the initial words. All future letters are marginalized,
not drawn independently. The first uncharged transition is checked
on all eight letters for each prefix and cap.

For this writer, cap 9 fails both targets (MAE 25497/268435456;
excess Brier 25497/4294967296), cap 10 passes both
(235/16777216 and 235/268435456), and cap 12 is exact with
E[C]=417127/73728. The table retains every tested cap. These are not
claimants for the optimum over all possible writers. In particular
the large-k construction does not assert success at cap 6 for k=4.

The converse, the exact point and the upper constructions treat only
this paid burst. They do not determine the best positive-error budget
at width 3k, the best expected budget at zero error, the complete
Pareto boundary, or the cost of repeated independently metered windows.
