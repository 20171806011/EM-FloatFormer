# Proofs

## 1. Interface and quantifiers

Write the chronological input as a₀,a₁,… from a fixed set of D≥1
letters. The writer, given the register at time t, public t and aₜ,
selects stay or **one** bit to toggle, in either direction. The
time-t+1 report is a function of the new register and t+1 only.
The empty history is evaluated. There is no extra write at startup,
reset, on a block boundary, or during readout. Registers start zero;
a different fixed start translates the cube by XOR. Arbitrarily many
representatives for a logical state are allowed. Determinism and no
hidden memory matter. No restriction is imposed on fixed logic or
combinational depth inside a tick.

The unrestricted benchmark permits arbitrary replacement of the
register. If a solution uses q labels, take L=ceil(log2 q) bits.
If label sets depend on public time, number each layer consistently
with that time's update and report. A rule on reachable pairs can
be extended arbitrarily on unreachable ones. In the formalization a
bounded logical machine P has start s₀ and sₜ₊₁=P.step(t,sₜ,aₜ)
with values in [0,2^L) on all legal histories. A task G(w,z) can
prescribe any allowed reports z at a finite history w, including a
precision interval. We reproduce the original state, not merely a
nearby answer. The formal endpoint uses a fixed output type; extra
readouts that are functions of the same recovered state and time
also transfer.

## 2. Width compiler

Take a power of two A≥D, 2L cells, each with 2A−1 physical bits.
Within one cell label the bits by the nonzero integers 1,…,2A−1.
Its value is the XOR of the labels of live bits. To replace v by z,
toggle label v XOR z, or stay if zero. Because 2A is a power of two,
this is a valid label. A single value 2a+u stores both a letter a
and a bit u. No other cell is touched. These cells are physical
substrings, not additional accessible state.

For L>0 let j=t−(t mod L), i=t mod L. Number cells by absolute time
modulo 2L. Recover the logical **block start** sⱼ as follows:

* If j=0, use P.start directly. No fictitious zero letter is played.
* Otherwise the previous L cells, for times j−L,…,j−1, contain
  a snapshot of sⱼ₋ₗ, one bit per cell (least significant first),
  paired with the L actual arrivals of that block. Read the low
  bits for that snapshot and replay the high parts (integer division
  by 2) using the original times j−L,…,j−1. This gives sⱼ.

On arrival aₜ, put 2aₜ+bitᵢ(sⱼ) into cell t mod 2L. The writer can
recover the same sⱼ afresh on each call. The current t−j cells and
the previous complete block are disjoint from the target cell.
Its stale content need not be erased: read the XOR syndrome, then
make the one toggle specified above.

At any time t, the report logic recovers sⱼ and replays just the i
already written inputs of the current block to get sₜ. For i+1<L,
the same previous block still supplies sⱼ, and appending one true
arrival implements the logical step. For i+1=L, all L bits of sⱼ
are now encoded along with the just-completed block. Its replay
therefore gives sⱼ₊ₗ; the new partial block has length zero. This
is a **change of read addresses**, not a swap or copy of physical
bits. The next update may overwrite the oldest cell. This induction
also covers L=1. L=0 means one reachable label; output from the
clock suffices and no bit is written.

Consequently the logical state is always exact in 2(2A−1)L bits.
For the reverse inequality, a one-flip controller is an ordinary
machine by packing its register as an integer. Minimizing yields
L≤b≤2(2A−1)L with A the least allowed power of two. For two such
tasks with equal minimum L, each width is at most 2(2A−1) times
the other. If L=0 both vanish; do not divide by zero. If a fixed
η>0 lower-bounds every symbol at every history, Dη≤1. The proof
does not need any probability model beyond the total input
alphabet bound. In particular it does not silently replace an
unbounded alphabet by bounded branching with a hidden codebook.

**The unpriced resource.** For L>0 the writer uses at most L calls
to P.step and the post-write decoder fewer than 2L, together fewer
than 3L per arrival in a direct evaluation. They use the original
clock arguments, not the current time for all calls. Each chain can
be unrolled as combinational logic with no inter-tick scratch. The
count excludes cell reads, XORs, old report logic, and all wiring.
It is not a bound on gates, working space, physical cycle length or
energy. There are no delayed *observation ticks*, not a promise of
low wall-clock latency. A clock-free or computation-limited variant
is not settled by this argument.

## 3. A genuine gap at fixed alphabet and probability floor

Fix m≥0, k=5m+4, n=3k. All vector arithmetic is over binary n-bit
words; write R for cyclic rotation right by one, so output position
i reads input position (i+1) mod n. Put p(z)=1/8 for even z and
3/8 for odd z. Starting at (x,y)=(0,0), the **single** passive process
emits a∈{0,…,7} with masses

    P(0)=p(x),    P(1)=p(y),    P(2)=…=P(7)=(1−p(x)−p(y))/6.

The masses sum to one and every letter has probability at least
2/48=1/24, uniformly in history and m. Every finite word has positive
probability. The state updates are homogeneous and use only the
emitted letter, independent of which task is asked:

    x ← R x XOR f(a)                 y ← R y XOR g(a).

Let f(a) place bits 0,1,2 of a at positions 0,k,2k respectively.
Let e₀ be the unit at position 0, C=I+R+R²+R³+R⁴, v=C e₀. Its ones
are at positions 0,n−1,n−2,n−3,n−4. Use this exact table:

    a      0      1     2     3       4     5       6     7
    g(a)   0      v     Rv    R⁻¹v    R²v   R⁻²v    R³v   R⁻³v

Here “0” is the idle **column**, not an identity transition: the
logical rotation still occurs. Each table has eight distinct vectors,
including idle, with low bit equal to the parity of the letter, four
even and four odd. For g, nonzero columns are distinct because C is
invertible and these are seven different rotations of e₀. The new
forecast at a fixed old state is partitioned exactly by letter parity.

### Simultaneous reachability within each task

For X, after k letters their columns occupy the distinct coordinates
j k−t modulo n, j=0,1,2 and t=0,…,k−1, where t is the age of a
column. These exhaust the n positions, so 8^k=2^n different endpoints
are reached. At time n the same holds by **prepending** n−k zeros
at the zero initial state. At any later time zeros may be prepended
as well. Alternatively appending any fixed suffix just rotates and
translates the whole set.

For Y, if C z=0 then (I+R)C z=(I+R⁵)z=0, so R⁵z=z. Since
5(6m+5)=2n+1, raising that equality along the orbit gives Rz=z.
Then C z=z as five is odd, so z=0. The linear map C is a bijection.
In n ticks with letters 0 and 1 alone we can select any subset of
Rⁱv, 0≤i<n, an orbit basis because it is C applied to the rotated
unit basis. All 2^n states are therefore present at tick n. Again any
later common suffix preserves the full set. The reachable pairs
(x,y) need not fill a Cartesian product.

### Why one forecast recovers n ordinary bits

Task X reports the probability of next letter 0, Y of next letter 1.
They are deployed **separately**. On any common continuation of length
j, the XOR of the two old states in a given task evolves to Rʲ of
their XOR, since the same column cancels. Thus for either task the
absolute gap of forecasts from u and v at that offset is exactly

    (1/4) bit_{j mod n}(u XOR v).

The state matching is the identity: reading n successive low bits on
zero letters returns the word in bit order. The gap law holds even
if the common suffix used in one task differs from that in the other,
provided their lengths are the same. The entries of a pair must
receive the same suffix. The two systems need not have the same
history-to-state map or the same gaps on arbitrary raw histories.
In particular this invariant does not count endpoints reached along
*different* words.

Every pair of distinct states is separated within n reports (offsets
0,…,n−1), on every common continuation. Conversely 0 and 2^(n−1)
need the last offset. Each of the eight successor letters is therefore
distinct under continued prediction. If two equal-length histories
give the same physical register, a deterministic online controller
must give identical reports on every common continuation. That would
be impossible if the logical states differed and ε<1/8: one number
cannot be within ε of both 1/8 and 3/8. The logical state is thus a
function of register and time, even if it has many physical copies.
Conversely knowing that state gives the exact forecast. Hence both
unrestricted minima are n bits, and we may bound one-flip widths via
exact logical-state implementations. At ε≥1/8, 1/4 is a zero-bit
report for both. The uniform error is demanded at every finite history;
this is not an expected risk result.

### Physical layouts: no free rotation

For a fixed physical array with columns cᵢ, let S(w) be the XOR of
columns of live wires. Decode the **logical** state as Rᵗ S(w) after t
letters. To add column h(a) after the next rotation, toggle the
wire whose column is R⁻⁽ᵗ⁺¹⁾h(a), staying for zero. This changes the
physical word in at most one position and makes the new decode

    R^(t+1) S(w) XOR h(a) = R (R^t S(w)) XOR h(a).

Time selects the column and the readout frame. No wire is moved;
no mutable phase tag is available. For Y take n wires Rⁱv, 0≤i<n.
The required column is always present. The n-bit ordinary lower bound
is thus attained. For X take 7k wires Rⁱf(a), 0≤i<k, 1≤a≤7.
Rᵏ permutes the three sites, replacing a by its cyclic three-bit
rotation, so every required nonzero column is present.

### The weighted obstruction

After k one-bit arrivals, from the same initial word, choose one
representative for each of the 8^k different X endpoints. They must
be distinct. Give a b-bit word at Hamming distance h from the start
weight 2^(b−h). Its weight times 2^k is at least 2^b if h≤k.
The sum of weights of the whole cube is 3^b. Therefore

    8^k 2^b ≤ 2^k 3^b,      equivalently 4^k 2^b ≤ 3^b.

Here b>0. The exact integer comparison

    3^41 = 36,472,996,377,170,786,403
         < 36,893,488,147,419,103,232 = 4^12 2^41

makes the slope **strict**: raise the necessary inequality to 41,
then apply the strict integer comparison to power b, cancel 2^(41b)
and use monotonicity of 4^x. This gives 41k<12b. Together with the
upper bounds it yields 41/36 < b_X/b_Y ≤ 7/3 and b_X−b_Y > 5k/12.

Separately, the exact count of words at distance ≤k gives the
necessary bound sum_{j=0}^k binom(b,j) ≥ 8^k (take binom=0 for j>b).
For k=4, b=18 gives 4,048 < 4,096; b=19 gives 5,036, merely clearing
this necessary count. So 19 ≤ b_X ≤ 28 in that instance, not an
exact X optimum. In contrast Y reaches only 386 distinct endpoints
at tick 4 there, yet reaches all 4,096 by tick 12. These finite counts
are independent CPU checks, not the general Lean slope proof.
