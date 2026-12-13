# Fixed-precision scalar forecasts and simultaneous update geometry

## 1. Source and controller

Choose integers r ≥ 3, k ≥ 2, d = 2^r and L = kr such that d = 2L+2.
Write Q = 2^L = d^k. A right rotation R_n sends bit 1 to bit 0 and
bit 0 to bit n−1 in an n-bit word. The letter a is in {0,…,d−1}.
The source starts from (x,y) = (0,0), with each coordinate in [0,Q).
Let p(z) = (1+2(z mod 2))/8.

    P(0 | x,y) = p(x)
    P(1 | x,y) = p(y)
    P(a | x,y) = [1−p(x)−p(y)]/(d−2)       for 2 ≤ a < d.

These are the masses of a **single** next-letter kernel, not two
alternative experiments. They sum to 1. Its least mass is at least
min{1/8, 1/[4(d−2)]}; all words have positive probability by the
finite product rule. Repeating the kernel defines the process. At
each history the two coordinates are computable from that history;
no statistical estimation of hidden parameters is being assumed.

After emitting a, update both coordinates, without seeing the task:

    X: remove the oldest r-bit block o and append R_r(o) XOR a.
    Y: y ← R_L(y) XOR g(a).

In X the newest block is least significant. In Y put g(0)=0 and
g(1)=Q−1. For each j=0,…,L−1 the two letters 2j+2, 2j+3 receive
the column 2^j and its bitwise L-bit complement in whichever order
makes the column's low bit equal to the letter's low bit. The set
has d distinct columns since L≥3. It is rotation-closed and contains
the zero and all unit vectors. Both updates use exactly the letter
just received. [Columns](Columns.lean) and [BeaconLaw](BeaconLaw.lean)
verify the column facts, kernel normalization and both update rules.

At any fixed old state, the new low bit is a fixed bit XOR the
letter's parity. The partition into equal **immediate** forecasts is
therefore exactly even/odd for each task at every history. For each
old state, all d transitions give distinct logical successors. Section
2 establishes why those successors are genuinely distinguishable.

The benchmark is deterministic online, with a known zero initial
register, one physical update and one scalar report per tick as in
the [contract](README.md). Any other fixed initial word can be
translated to zero by XOR with that word, without changing Hamming
distances. No controller must report both probabilities. Unrestricted
labels have the same requirements except that the whole label may be
replaced. There are no restrictions on combinational work or the
size of fixed logic. There is no memory of a private random seed.

## 2. Every common suffix is a distinguishing test

Consider two logical states of the same task. Feed them **the same**
future letters. For X their bitwise XOR evolves by cyclic block shift
with a one-bit rotation on the wrapped block. For Y it evolves by
one-bit rotation. The fresh letter cancels in either difference.
After k steps the X difference has rotated each r-bit block once, so
in L steps the low bit has visited every bit exactly once. Y does
the same in ordinary bit order. Thus within L reports (the current
one and the next L−1) any two different states differ by 1/4 on at
least one report, **whatever common letters are used**. This is not
relying on an isolated all-zero test of vanishing probability.

In [Tape](Tape.lean), Agree means that *some* common continuation
gives equal low bits throughout t reports. One irrelevant last
letter is padded; a legal letter always exists. Scans proves even
that existential agreement implies equality when t=L. Nothing
about a future letter is provided to a present writer or decoder.

Both coordinates reach all Q states at tick L, separately. For X
use L−k zeroes and then the k desired base-d digits. For Y choose
at each step either 0 or the letter with column equal to the highest
unit. At tick j=1,…,L the latter contributes unit j−1 to the final
state. Thus every bit can be freely set. Joint reachability of all
Q² pairs is neither needed nor asserted.

Take histories of equal length sharing a controller word. Determinism
and the online interface force identical future words and reports
on any common continuation. If ε<1/8, one report cannot be within
ε of both 1/8 and 3/8. By the previous argument, the logical states
must agree. Conversely, knowing the logical state suffices to report
the exact probability. This gives precisely Q unrestricted names at
a fixed clock time. More importantly, for every b:

    ε-accurate scalar implementation ↔ exact logical-state implementation.

For the forward implication attach a logical decoder to the reachable
controller word and time by choosing any history giving that pair.
The result is well-defined. The decoder is a fixed function, not
access to a fresh copy of the history. The update itself is unchanged.
[Recover](Recover.lean) proves this implication and its converse with
rational reports directly in probability units. The same disjoint
interval argument works for real reports. At the closed endpoint
ε=1/8 the midpoint works forever with zero bits.

**A relaxation that fails.** If a writer may inspect the entire past
at every step, it can recompute the current low bit and write it into
a single bit. Even enforcing that each successive tag has Hamming
distance at most one does not restore the online problem. One bit
is necessary for this relaxed exact task because the two levels
are already attained at the same time. [Boundary](Boundary.lean)
checks the one-bit relaxed representation and failure of an online
one-bit implementation. Use the online argument *before* importing
any converse for a fully decoded logical state.

## 3. A pairwise equality that still misses the obstruction

Number states of each task by the L-bit word whose bit i is its
output bit after i zero letters, 0≤i<L. This is a bijection, since
the L bits are all read. If u,v are two such numbers, then after any
common input word w their absolute forecast difference is exactly

    (1/4) · bit_{length(w) mod L}(u XOR v).

This holds at every horizon, **including beyond L**, because the
difference dynamics are periodic. The formula is independent of w
except for its length. Thus after this single matching of logical
states, the two systems have exactly the same complete table of
absolute differences between old states under all shared inputs.
In fact the shared word used in X can be different from the one in
Y provided their lengths agree. The two members of each pair must
receive the same word. See [Transit](Transit.lean), [Isometry](Isometry.lean)
and [Fixed.twins](Fixed.lean).

For a fixed suffix the number of distinct true report sequences of
length h, starting now, is 2^min(h,L): two states agree through that
window iff the first min(h,L) label bits agree. Labels 0 and
2^(L−1) agree through offset L−2 but differ by 1/4 at offset L−1
on **every** continuation. [Horizon](Horizon.lean) also proves that
the pair is attainable at a common time. L−1 is a distinguishing
delay, not permission to defer an answer.

**What is not identical.** The state match is not the identification
of the states reached by the same raw histories. From zero compare
the two chronological words (0,0) and (1,0). X has gap zero, Y gap
1/4: g(1) is the all-ones vector. This is checked by
[Boundary.mismatch](Boundary.lean), where lists represent histories
in reverse order. Equality is for shared-input pairwise comparisons,
not different continuations given to different members of a pair,
nor a claim about all conceivable two-state methods. The tables
also do not identify the probabilities of the input words themselves.

The distinction appears in forward branching from **one** old state.
For 1≤h≤k, X can reach d^h states, since each newly appended block
can be chosen freely and none is lost. Y can reach exactly

    2 · sum_{j=0}^h C(L,j)

states. In the rotated frame, each step adds zero or a unit vector,
optionally complemented. Hence the sum is of weight ≤h or is the
complement of such a sum. Conversely any such vector can be made
with unit choices, padding with zeros and complementing one selected
column if needed. Rotation closure allows the choices at the needed
times. The two sets are disjoint as 2h<L. The old state just
translates this set. At L=15, h=1,2,3, the counts are 32/32,
1,024/242, and 32,768/1,152, respectively. This is a path-merging
statistic for **different** input branches. It is not claimed to
determine every optimal register width by itself.

## 4. Physical realizations and converse

**Y.** From a fixed time and word, the d distinct logical successors
must occupy distinct physical words. There are only b+1 moves, so
b≥d−1. Give bit i, for 1≤i<d, static column g(i) and write S(p)
for the XOR of the columns of the live bits. At time t decode

    y = R_L^t S(p).

On letter a choose the column i with R_L^(t+1) g(i)=g(a). For
i=0 stay, otherwise flip bit i. The next decode is exactly
R_L y XOR g(a). No physical permutation is performed. Only the public
time changes the readout and which wire is addressed. [Rotating](Rotating.lean)
formalizes this construction, including existence of a suitable
column, syndrome update, one-step converse and reachability.

**X.** At an old state x with oldest block o the map
a ↦ a XOR R_r(o) is an involution permuting the letters. It converts
the X transition into the plain “drop oldest, append letter” transition
of [rolling-width](../causal-rolling-width/PROOF.md). Once we know that
every successful b-bit writer decodes x at its old register and time,
either writer can simulate the other with no extra persistent state
or writes. All finite letter sequences are legal. This relabeling
does not preserve input probabilities, so it is used for uniform
feasibility, not a statement about average loss. [Relabel](Relabel.lean)
proves the two transports on online encoders.

A concrete implementation uses k banks of d−1 bits. Each bank
has syndrome equal to the XOR of the numbers of the live wires.
The public clock identifies the oldest bank. If its old value is o,
toggle wire o XOR R_r(o) XOR a (0 means stay). The other banks
are untouched. The selected bank becomes logically newest and
its new value is R_r(o) XOR a. Thus b_X≤k(d−1).

The inherited rolling converse gives

    2(d−1) ≤ b_X,   dk < 3b_X,
    dk (t−1)^t ≤ b_X t^t      for each integer t≥2.

For orientation, the weighted cube argument compares the d^k distinct
tags needed after k arrivals with the entire b-cube. Give a word of
distance j from the initial word weight u^j v^(b−j) for 0<u≤v.
One move loses at most a factor u/v in the multiplicative lower
bound, so d^k u^k v^b≤v^k (u+v)^b. Set u=k, v=b (k≤d−1≤b).
The rolling proof bounds (1+k/b)^b by (t/(t−1))^(tk) and takes
k-th roots. At t=6 this implies dk<3b. The separate 2(d−1)
bound uses the impossibility of unbounded growth of the number
of reachable tags: among d outgoing moves at most one can be
reversed at the immediately following tick, as the first appended
letter must remain decodable. These results are imported, not
counted as new proofs. See [Fixed.physical_bounds](Fixed.lean).

## 5. An explicit unbounded sequence

For m≥0 set n=6m+5, u=2^n, r=2^u+1. Primality is **not** assumed.
Since u≥n+1, the number r−1=2^u is divisible by 2u. Therefore
r divides 2^(r−1)−1 by factorization of (2^u)²−1 and its higher
powers. Take k=(2^(r−1)−1)/r and d=2^r=2kr+2. Since r≥6m+5
and r²<2^r, one has r≤2k: otherwise r²≥2kr+r>2kr+2.
Thus k>3m and the bound dk<3b_X implies b_X>m(d−1).
[Cofinal](Cofinal.lean) and [Fixed.fixed_family](Fixed.lean) verify
this without prime-distribution or real-limit assumptions.

The smaller numerical examples use r=5,7,11,13,17, for which the
same divisibility is checked directly. The [initial lock](PREREG.md)
used odd primes. The cofinal parameter choice, common-suffix
pairwise isometry and sharp delay go beyond the initial predictions.

## 6. Integer examples

The first-branch bound from [rolling-width §6](../causal-rolling-width/PROOF.md)
also transfers. Let V_b(k)=sum_{i=0}^k C(b,i). The d distinct
first tags lie in a unit ball. Their radius-(k−1) balls have union
size V_b(k)−C(b+1−d,k), whether or not stay was among those moves.
Hence d^k must fit in that union. This last refinement is a **written**
argument, evaluated by integer search. The table reports necessary
lower bounds and constructive upper bounds, not exact X optima.

| r | d | k | L | X from t=1024 | X lower combined | X upper | Y exact |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 32 | 3 | 15 | 36 | 62 | 93 | 31 |
| 7 | 128 | 9 | 63 | 424 | 540 | 1,143 | 127 |
| 11 | 2,048 | 93 | 1,023 | 70,034 | 72,612 | 190,371 | 2,047 |
| 13 | 8,192 | 315 | 4,095 | 948,842 | 961,183 | 2,580,165 | 8,191 |
| 17 | 131,072 | 3,855 | 65,535 | 185,792,266 | 186,131,842 | 505,278,705 | 131,071 |

The combined column takes the maximum of the t=1024 inequality,
the perpetual 2(d−1) bound and the first-branch test. In the last
row the t=1024 lower bound, Y optimum, X construction and >1,417
ratio are in [FiniteCase.lean](FiniteCase.lean). The stronger >1,420
estimate uses the written refinement. No large controller search,
empirical hardware measurement or literature priority claim is made.
