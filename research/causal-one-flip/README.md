# One-flip prediction: the shape of the next two updates matters

同一条八符号随机信号，只把问题从“下一次是 0 的概率？”换成
“下一次是 1 的概率？”。两题都需要区分 **32** 个答案；允许任意改写时，
各用 **5 位**就够。每次只准翻一位后，第一题最少 **10 位**，第二题最少
**7 位**。即使给出免费时钟，允许同一答案对应许多码字，差距也不会消失。

两题每一步把新观测分成的组甚至完全相同。差别要到第二步才看得见：
从同一处出发，先分四路，再各分八路，第一题留下 32 种可能答案，
第二题只留下 23 种。不同路线可能被迫写进同一个物理码字。
我们证明的是这个模型的**寄存器宽度**，不是能耗或硬件实测，
也不是说任意任务多九种答案就必定多花三位。

## The theorem

Fix an integer r≥3 and d=2^r. Consider **one passive source** described below,
with two **separate** single-event prediction tasks X and Y, not a controller
asked to do both at once. Score absolute error against the true next-event
conditional probability after *every* finite word, including the empty word.
For 0≤ε<1/(16d²) the exact requirements are:

| Resource or diagnostic | X: next letter 0 | Y: next letter 1 |
|---|---:|---:|
| Abstract labels, free rewriting | 4d | 4d |
| Equivalent fixed bits, free rewriting | r+2 | r+2 |
| Successor counts, odd then even arrivals | 4, d | 4, d |
| Different forecasts reachable at tick 2 from the start | 4d | 4d−9 |
| **Minimum persistent bits with ≤1 flip per arrival** | **d+2** | **d−1** |

Thus abstract label count and even the entire one-step partition of fresh
letters at every phase need not determine writable width. Each width grows
exponentially in the unrestricted bit cost. The difference of three between
the two writable widths is constant. No assertion of novelty or of an
unbounded gap between these *two* widths is needed.

The formal combined theorem is [result](Result.lean). It uses rational
reports in integer mass units, and arbitrary word-to-state functions
subject to the causal constraints. The same separation proof for real
reports is given below. See [verification and limits](CHECKS.md).

## Contract

The source emits one letter a in {0,…,d−1} per tick. A deterministic
controller gets the old register, the tick number and a during the update.
A fixed-width register may stay as it is or toggle exactly one of its bits.
Arbitrary combinational work is free. The ensuing report can use only the
new register and the clock. In particular a report cannot read a again,
reuse an earlier report, carry scratch across the update or modify the
register between arrivals. There are no pauses, invisible reset ticks,
auxiliary actions, queries or hidden persistent bits. The program and task
are fixed, not history-dependent advice. Codebooks can use any subset of
the cube, change with time, and give a logical value many aliases. The
physical flip cost always uses the *same* bit coordinates; free renaming
of logical states is not free rearrangement of the bits.

The converse even permits a writer that is told the whole past, provided
a single tag is assigned to each finite history, each parent-child pair
has Hamming distance ≤1, and same-time tags suffice to separate distinct
targets. It never assumes a stationary encoding, an injective assignment
of logical values to physical words, or an interval partition. The upper
bounds use ordinary online writers with only the parity of the clock.
The primary model does not use randomness. It concerns uniform error,
not Bayes risk averaged over letters or a random tape.

## Shared law and two tasks

Initially X=Y=0. At any time both are integers in [0,4d). Their values
determine the conditional masses of letters 0,1,2,3 and all others:

    8d+X, 8d+Y, 8d−X, 8d−Y, and 8d for each remaining letter.

Divide by 8d². The masses sum to 8d² and every conditional probability
lies strictly between 1/(2d) and 3/(2d). Thus every finite word used
below has positive probability; there is no terminal or impossible test
branch. The observer sees letters only and cannot influence their law.
At arrival a, put j=a mod 4 on odd arrivals and j=a on even arrivals.
Using ⊕ for bitwise XOR, update both statistics:

    X ← 4 floor(X/4) + (a mod 4)    on odd arrivals,
    X ← 4a + (X mod 4)             on even arrivals,
    Y ← Y ⊕ g(j)                   on every arrival.

Here g(0),…,g(3)=0,1,2,4. For j≥4 put

    g(j) = 8 (floor(j/2)−1) + 7 (j mod 2).

These directions are distinct and below 4d, a power of two. For either
task two letters yield the same new statistic from any fixed old
statistic iff they have equal selected j. Thus even the input equivalence
relations agree, not only the branch counts. The law is based on **both**
statistics regardless of which single probability the observer predicts.

The two target probabilities are (8d+X)/(8d²) and (8d+Y)/(8d²).
Within each task distinct indices differ by at least 1/(8d²) in
probability. A single report cannot cover two such indices at distance
strictly less than half the spacing. This triangle-inequality argument
works over the reals. The accuracy must scale as stated with d; no
constant-error asymptotic or equality-case assertion is intended.

## Why 4d labels are necessary and sufficient

Store the requested index, update by the displayed rule and report
exactly. Conversely, each target separately attains all 4d values at
*tick five*, ruling out reuse through a free public clock. To get X=z
use the chronological word (0,0,0,floor(z/4),z mod 4). For Y write
z=8u+v with v<8. Its three odd arrivals supply the desired low bits
1,2,4 separately (or zero). The two even arrivals supply 8u. For u=0
use two zeros; for 1≤u<d/2−1 use 2u+2 then zero. For the missing top
block u=d/2−1 use d−2 and 4, whose directions XOR to 8u because u
is odd. No joint reachability of arbitrary (X,Y) is required.
The [proof](Reach.lean) stores histories newest first, reversing the
chronological notation here.

## Why the second step matters

Index a stay by move 0 and each toggle by its bit number 1,…,b.
The d distinct successors of a single high-phase parent already
require b+1≥d. That bound alone will be sharp for Y but not for X.

**Local geometry (general counting argument).** Take any c different
one-step children of one physical word, 1≤c≤b+1. The union of their
closed one-step balls has exactly

    1 + c(b+1−c) + C(c,2) = cb+1−C(c,2)

vertices. Two equal moves always return to the root. Two distinct moves
give an unordered pair containing at least one of the c first moves.
A pair involving 0 has one toggled bit, and any other pair has two;
these supports distinguish all distinct unordered pairs. This also
handles the center equal to the original word. With fewer than c
available moves there cannot be c distinct children.

For X restrict the first letter to 0,1,2,3. Four different first
forecasts force four distinct children. The second letter u gives
4u+i in row i, hence 4d distinct outcomes. The union holds only
4b−5 words, so b≥d+2. A radius-two ball alone is too generous:
at d=8 it allows b=8, and for d≥16 even b=d−1 passes that test.

[The Lean converse](Fork.lean) proves the required four-row inequality
directly. If b≤d+1, every row of d second moves misses at most two
of the b+1 choices, hence uses at least two of the four first moves.
That demands at least eight marked entries. The six unordered pairs
can each supply at most one entry, since toggles commute. At most one
of the four diagonal entries can be used because they all return to
the root. Seven cannot cover eight. This is independent of the
particular encodings of the four children.

For Y let S={0,1,2,4} and T={g(j):0≤j<d}. The two-tick target set is
S⊕T. The block S⊕S consists of 0,…,6, and each remaining pair
8u,8u+7 in T supplies all eight members of its block after XOR by S.
Thus the [set](TwoTick.lean) is [0,4d−8) with 7 removed, of size
4d−9. This saturates the union bound at b=d−1. From another
low-then-high starting point, X again forgets its start, and Y merely
translates this set by XOR. The number nine compares these specific
two-step **target counts**, not a universal conversion rate.

## Online witnesses

A bank with bit columns h(1),…,h(b) decodes to the XOR of the columns
of its live bits. An all-zero register starts at zero. Flipping bit
i adds h(i) by XOR; move 0 adds nothing. This holds even after
arbitrarily many updates. See [register lemma](Register.lean) and
[causal constructions](Banks.lean).

* **X:** use two disjoint banks. The first has three columns 1,2,3
  for X mod 4. The second has d−1 columns 1,…,d−1 for floor(X/4).
  To replace one value by a new value, take old ⊕ new as the column
  number within its bank. Zero means stay. The other bank is untouched.
  Thus b=3+(d−1) works forever using only one physical change per tick.
* **Y:** on the d−1 bits place columns g(1),…,g(d−1). Toggle bit j
  if j≠0 and stay otherwise. The decoded index changes by exactly g(j).
  Unused extra bits may be left at zero in either implementation.

## A second obstruction: many aliases are compulsory

This corroborating consequence was added **after** the local content
lock. It is about simultaneous physical words, not minimum bit width.
At tick three take the histories (0,i,l) with l<4 fixed and i<d.
Their X values are 4i+l. Choose one physical representative per history;
they are distinct. Append k<d to each. Every row now asks for the
same set of d targets 4k+l, one distinct physical word per k in that row.

Two distinct old words have at most two common one-step neighbors:
choose a coordinate at which they differ. A common neighbor must spend
its entire flip there on one side or the other. Thus no unique code
for each new target could work, even with arbitrarily wide registers
and time-varying naming. See [the three-target obstruction](Aliases.lean).

If a physical word z is used in m(z) rows, there are d² incidences.
Every row pair intersects in at most two words, so

    Σ m(z)² ≤ d² + 4 C(d,2) = d(3d−2).

By Cauchy, each low slice occupies at least ceil(d³/(3d−2)) distinct
words. The four slices are disjoint since the reports distinguish l.
Therefore tick four requires at least 4 ceil(d³/(3d−2)) physical words,
even though there are only 4d forecast values. See
[finite sums](Arithmetic.lean) and [per-slice bound and disjointness](Occupancy.lean).
At d=8 the lower bound is 96. The displayed X construction uses 116
words on this selected family: within each low slice the high-bank
supports are empty or the result of two distinct high-bank moves
(including stay), giving 1+C(d,2). The occupancy bound is **not**
claimed sharp. It is not a count of necessary program states, a
lower bound on the number of bit flips, or a second proof of the
optimal register width.

## Prior context and distinction

* The [passive P4 boundary](https://github.com/20171806011/EM-FloatFormer/blob/036bb214d7b45b87203ae983ec306297e8ef6635/research/causal-passive-quarter-boundary/README.md)
  charges labels and studies report stability. [R39](https://github.com/20171806011/EM-FloatFormer/blob/3430f1be9f0c7c76c39ffdb0551bf5766de53ec0/research/causal-debt-memory/README.md)
  charges repairs to an external board and a private tag across a flush.
  Here the private register itself must move locally at every arrival.
* [Ahlswede and Zhang, *Coding for Write-Efficient Memory* (1989)](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/63.pdf)
  already allow disjoint sets of representatives with a worst-case cost
  to change messages. The original all-message requirement differs
  from the phase-dependent transitions studied here.
* [Tyagi, *Entropic Bounds on FSM Switching* (1996)](https://cecs.uci.edu/~papers/compendium94-03/papers/1996/islped96/pdffiles/15_1.pdf)
  treats average switching under state assignment. [State splitting
  in FPGA synthesis](https://www.mdpi.com/2076-3417/12/16/8134)
  also predates this example. We minimize width subject to a hard
  one-flip constraint on every causal transition.
* The [Hamming matrix-embedding construction](https://ws2.binghamton.edu/fridrich/Research/large_payloads-spie.pdf)
  is the classical ingredient of the X banks, not claimed as new.
  [Trajectory codes](https://people.engr.tamu.edu/ajiang/Publications/TrajectoryCodesJournal.pdf)
  encode permitted transitions by graphs in a flash-memory rewrite
  model. Here both flip directions are allowed and every finite
  time must be served without a reset or erasure horizon.

The contribution under test is this matched family and its converse,
not a claim to have originated redundant state assignment. This example
does not model the energy of XOR circuitry, time or scratch needed to
read a bank, switching transients, a physical chip, or a real RF receiver.
It gives a constraint on logical-width versus write-locality only.
