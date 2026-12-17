# What must a reversible online controller carry?

A finite resource theorem for exact late queries, fixed public disposal words,
and one-pass receipt transducers. No hardware measurement, thermodynamic
constant, or priority claim.

**Result.** The logical task states and the physical states are not the same
object. In the model below, a forward multiplicity calculation gives the
least physical state count of every task class, simultaneously. A schedule that
reserves the fewest disposal bits fitting each next capacity is optimal for
**every prefix**, even against competing schedules that anticipate the future.
For a homogeneous finite task graph the resulting boundary between memory
growth and disposal rate is a single growth exponent. The example below has
a strictly positive finite-capacity penalty and shows why the critical
point requires extra care.

## 1. Operational contract

There is a public layer number t. The controller starts with one of k
possible old task labels, all allowed. Each update consumes one fresh
receipt a from a finite alphabet. Every symbol is possible from every
reachable copy of every label. No probability or statistical independence
is needed, but this full conditional support is essential. The required
visible output c is fixed by the task, not selected to hide information.
It can include the unchanged receipt if the interface returns it. Outputs
are appended to the outside world and cannot be read in later updates.
A future interrogator may stop after any update, or immediately, and only
then reveal a query. The controller's answer must match the full-history
reference for every legal continuation. The interrogator does not supply
old receipts or side information to the answer decoder. A query copies
its answer into a visible output, preserving the internal state; no query
is forced before a subsequent update.

Two histories at a layer have the same **logical profile** when every
possible future receipt string yields the same required future outputs and
the same answers to all possible stop queries, including those available
now. Full support makes this a right congruence: equal profiles yield
equal immediate outputs and equal successor profiles on every symbol.
For finite horizons, form profiles backwards from terminal answer tables,
refining by current answers and the vector of (output, successor profile)
for each symbol. For stationary tasks take a finite exact residual graph
when it exists. Any correct deterministic implementation must distinguish
different profiles, because the same continuation from a shared machine
state cannot produce two required responses. We minimize over encoders,
not over a prechosen representation. No sensing-policy choice or arbitrary
lossy approximation theorem is asserted.

Write p for the old profile, q for its successor, and m(p) for the number
of distinct reachable physical states realizing p. Copies may contain any
retained garbage and the downstream transition may inspect it all. There
are no other persistent work records. The transition

    (physical state, a)  ->  (new physical state, mandatory c, discard word)

must be injective on reachable packets before the word is discarded.
The nonnegative integer word width e_t is fixed by public time before
observing data, and charged in full, even if some codes are unused. A
zero-width word means a reversible handoff. Positive widths measure
reserved reset capacity, **not** Shannon information loss, expected heat,
or the cost of an optimal variable-length code. An uncharged timing/status
signal is not allowed. If words are retained externally instead of reset,
their full cumulative size moves to the external record ledger. The same
bits are not counted as both reset and stored.

At a cut there are M = sum_p m(p) active internal states, requiring
B = ceil(log2 M) binary wires. C denotes a cap on **states**, not bits;
a W-bit cap gives C=2^W. Independently count input receipt wires,
mandatory outgoing wires, public clock/control and any kept transcripts.
With receipt width A, visible width O and next state width B', an ideal
single-layer permutation can use max(B+A, B'+O+e_t) wires by padding both
sides with prescribed zeros. The injection on used codes extends by any
bijection between the two unused complements. Padding on the output is
clean. This counts logical live wires, not circuit synthesis, gate time,
or transient cost of a particular decomposition. The fixed clock/program
is not data storage; no runtime counter hidden in B is assumed. Reverse
execution would need already exported records. If these are physically
kept, they cost storage even though the controller cannot reuse them.
There is no terminal wipe of the retained state unless assigned its own
additional handoff.

## 2. Exact finite theorem

For each q and visible c make a list of predecessors p, once per symbol
port with that (q,c). Define

    T(m)_q = max_c sum_{(p,a) -> (q,c)} m(p),
    R_e(m)_q = ceil(T(m)_q / 2^e),   max(empty) = 0.

For a returned receipt, different inputs have different colours; for a
consumed receipt with no output all are the same colour. This distinction
alters both the theory and the actual wire ledger.

**Layer and path.** A destination capacity vector z is sufficient precisely
when z >= R_e(m) componentwise. Each fixed (q,c) bucket must inject into
z(q) times 2^e slots. Conversely order its incoming packets and send rank j
to copy floor(j/2^e) with remainder j mod 2^e discarded. The visible colour
and q identify the inverse table. A largest bucket uses every required
copy. This is one simultaneous transition for all words, not distinct
solutions for different future queries. Its copies are actually reachable
by full support. For a fixed word schedule the recurrence m' = R_e(m)
is therefore jointly attainable and componentwise minimal by monotonicity.
It continues through different graphs and capacities without restarting
the copy counts at a module boundary. Any initial distinctions that must
also be reversibly compressed into the given old labels need a separate
first layer, not a free initialization.

**Schedule.** At each step choose the least a with sum R_a(m) <= C_next.
There is no independent per-step disposal-port limit. If any finite public
schedule can fit, this greedy procedure can fit and spends no more on any
prefix than any competitor. To prove it, let D be the competing cumulative
cost minus greedy's, let z be the competitor's active vector. Initially
D=0 and m <= z. Maintain

    D >= 0,   m <= 2^D z.

If the competitor next pays b and has vector w, monotonicity and positive
homogeneity give T(m) <= 2^(D+b) w. Hence D+b is feasible from m, a <= D+b,
and R_a(m) <= 2^(D+b-a) w by integer rounding. This proves the invariant,
including against competitors that pay earlier or keep extra copies.
Time-varying finite graphs can be placed in a common padded profile type.

**Limits of the objective.** Let the one-bit example below start at (1,1).
Capacities 3 then 2 with an additional one-bit-per-step port limit defeat
greedy: it reaches (2,1) with zero expenditure and then needs two bits.
Paying one bit twice keeps (1,1). Also, under cap 4 for two steps, schedules
(0,1) and (1,0) both spend one bit and end at (2,1), yet the latter holds
one fewer internal bit during the first interval. Minimizing cumulative
disposal need not minimize a normalized clock objective with a holding term
such as gamma times occupied bits times dwell time.

## 3. General homogeneous growth law (written corollary)

Assume a fixed graph with k nonempty profiles, every destination receiving
a port, and m_0 = 1 componentwise. Define s_n = max_q (T^n 1)_q, s_0 = 1.
The no-disposal map T is order preserving, positively homogeneous and
subadditive on nonnegative real vectors, by its max-of-sums construction.
Since s_(r+n) <= s_r s_n,

    h = lim_n log2(s_n)/n = inf_{n>=1} log2(s_n)/n.

Indeed split n into equal blocks plus a bounded remainder for each block
length, then take the infimum. Write E_n for the first n disposal widths
summed and B_n for internal binary width. The counting converse is

    s_n <= 2^E_n M_n <= 2^(E_n + B_n).

Hence simultaneous upper bounds beta on limsup B_n/n and rho on
limsup E_n/n are feasible only if beta + rho >= h. The same exponent
holds with peak width through n.

For sufficiency take any 0 <= rho <= h and use E_t = floor(t rho) and
the rank update. Each port width is at most ceil(rho). Unrolling the
rounding inequality using subadditivity yields

    m_n <= sum_{i=0}^n 2^(-(E_n-E_i)) T^(n-i) 1.

Every coordinate is bounded by 2 sum_{j=0}^n 2^(-rho j) s_j. For every
epsilon>0, s_j <= K_epsilon 2^((h+epsilon)j); a geometric bound followed
by epsilon tending to zero gives limsup B_n/n <= h-rho. The converse
matches this, including for peak widths. This is an infinite sequence of
time-indexed maps; for arbitrary real rates the clock word sequence is
part of the public schedule, not a claim of uniform finite synthesis for
an uncomputable real. Boundary rates in the example have an integer clock.
Thus the full nonnegative rate region is beta + rho >= h.

For a fixed state cap C >= k greedy iterates a finite deterministic map on
integer vectors, so its optimal limiting rate r(C) is rational and
eventually periodic in its **width schedule**. It decreases weakly to h
as C grows. For the latter claim take any rho > h: the displayed sum is
bounded uniformly in n with epsilon < rho-h, so some fixed cap suffices.
Alternatively, operate without disposal in a block of length j, clearing
ceil(log2 s_j) bits on its last update, which returns all counts to one.
Repeat at finite cap and then increase j. This second proof allows bursts.

## 4. A full-support reset/flip register

Initialize d bits arbitrarily. Each receipt is a d-bit command, with 0
resetting the corresponding bit to 0 and 1 flipping it. Return the exact
command to a one-way output port. A late query asks for any coordinate.
The answer functions force exactly 2^d logical profiles, independent
of the length. The same count applies when the requested target is that
bit with independent crossover probability eta < 1/2, under a deterministic
encoder and a uniform per-history classification error bound in
[eta,1/2): a shared label for opposing answers forces one conditional
error at least 1/2, even if the query decoder randomizes. This last variant
is a noisy **target**, not noisy evidence or optimized active sensing.

For one bit, return colours give the update T(x,y)=(x+y,x). For d bits,
a desired output bit 1 forces flip of old 0. For every desired 0, reset
allows both old values and contains the other possible predecessor set.
A single maximizing command for destination q therefore allows precisely
the old p with (p bitwise-AND q) = 0. Consequently T is the matrix A
given by the d-fold tensor power of [[1,1],[1,0]]. With Fibonacci numbers
F_0=0, F_1=1, no-disposal copies at profile q of Hamming weight j equal

    F_(t+2)^(d-j) F_(t+1)^j.

Summing gives **M_t = F_(t+3)^d**, B_t = ceil(d log2 F_(t+3)), and
h = d log2(phi), phi = (1+sqrt(5))/2. In addition, d*t returned bits
reside outside if retained. For d=1, t=4 the state count is 8, not 2.
Even for a fixed whole command word at most two old logical labels need
distinguishing, but the controller cannot reread that word. The exponential
copy count comes from repeated local injectivity with one common online
controller.

| d | Internal cap C | Binary wires | Optimal disposal bits/step, long run |
|---|---:|---:|---:|
| 1 | 2 | 1 | 1 |
| 1 | 4 | 2 | 1 |
| 1 | 8 | 3 | 3/4 |
| 1 | 32 | 5 | 5/7 |
| 2 | 8 | 3 | 5/3 |
| 2 | 16 | 4 | 3/2 |

With d=2 and three internal bits, after one bit of disposal the cycle is
(2,1,1,1) -> (3,2,2,1) -> (2,2,2,1) -> (2,1,1,1), paying 1,2,2.
Fixed independent binary partitions with separate disposal words have
to split the three wires as 1+2 or 2+1. Their best sum rate is 2, not
5/3. This comparison is against fixed separate controllers, not every
possible architecture with shared control. It excludes uncounted extra
outputs in both cases.

Port accounting matters. With one logical bit, *consuming* instead of
returning the receipt gives T(x,y)=(x+2y,x), total 2(x+y). Under cap 2
two bits must be cleared each time; cap 3 and one bit each time permit
the fixed point (2,1) after one update, optimal by total growth. Returning
both the command and the old bit makes zero disposal possible at cap 2,
but now two visible bits leave each step. This is a changed interface,
not an improvement under the original output contract.

See [Critical rounding](critical.md) for a separately scoped written
proof of the finite-capacity penalty and critical width.

## 5. Verification and prior context

From this directory, with Python 3.10+ and the official Lean 4.36.0 Linux
x86_64 bin directory first on PATH:

    sha256sum -c SHA256SUMS
    python3 audit.py | cmp - audit.json
    python3 verify.py | cmp - lean.log

The Lean verifier pins binary digests, builds one module with trust=0
and warnings as errors, checks the axiom reports of 48 named theorems
against the three usual core axioms, then runs leanchecker normally and
with --fresh. No Mathlib, GPU, model weights or network required.

* **Formal:** Handoff.lean proves packet injection and its rank inverse,
  layer_iff, rank_path_minimal, greedy_complete and prefix_optimal,
  envelope_submul, envelope_bits, block_compression, block_reset,
  one-bit rf_copies and rf_states, and rf_exact_divisor on exact runs.
  The abstract schedules use incoming lists and an explicit cap label
  list. Correct occurrence lists, complete label lists without repetition
  and the semantics of the histories are premises of the application.
* **Exact CPU:** audit.py checks all 224 two-profile full-port binary
  tables hitting both destinations, with two input symbols and two
  visible colours. A separate slot-allocation DP tests every edge of
  the positive vectors of total at most 5, compares all 12 prefix
  minima on a varying cap sequence, and checks the scaling invariant
  against the best cost to every vector. It also checks packet inverses,
  small product cases, rational cycles and two 1,024-step critical runs.
  Finite checks are examples, not asymptotic proofs.
* **Written:** task equivalence, physical wire embeddings, noise statement,
  product lift, real-valued rate arguments, consequences of the cycles
  and critical.md. No claim that the full operational interpretation
  or an analytic limit was formalized.

Bennett's [reversible time/space simulation](https://doi.org/10.1137/0218053)
allows a different access model. State splitting and redistribution of
incoming edges appear in Lavado, Pighizzini and Prigioniero,
[Minimal and Reduced Reversible Automata](https://arxiv.org/abs/1611.06840).
For related peak and input-dependent forgetting costs in real-time
recognition see [Energy Complexity of Regular Languages](https://arxiv.org/abs/2204.06025).
Here the charged quantity is instead a fixed-width per-layer binary port
budget, jointly optimized with physical copy counts and mandatory output
colours. This note does not establish novelty or an energy saving in joules.
