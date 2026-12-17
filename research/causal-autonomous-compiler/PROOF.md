# Autonomous double buffering

## 1. Task model

An ordinary device has a fixed start state s₀, states in [0,2^L), and
a total transition table δ(z,a) for letters a∈[0,D). Its output is a
fixed function of the current state. If the original design has fewer
than 2^L states or only specifies reachable transitions, assign the
unused states and entries arbitrary valid behavior. Use no public tick
and no hidden store. The output predicate G(w,z) may specify arbitrary
allowed answers z at history w, including a fixed interval of acceptable
probability reports. G is a correctness test, not extra input.

The physical machine starts at the all-zero b-bit word. It has a fixed
address selector W(word,a)∈{0,…,b}; move 0 means stay, move i>0 toggles
the i-th bit. Its output is a fixed function of the word alone. The
current symbol is **not** an extra input to readout. Only the physical
word persists. No external time, action history, previous report,
stochastic tape or recovery delay is given. Equivalently, one may
translate any other fixed initial word to zero by XOR.

For L=0 all reachable states equal zero, so the empty physical word
suffices. Assume henceforth L>0. Let A=2^s≥D and M=2A, using the
smallest such A for the stated bound. Two rows of L cells with M
wires each cost exactly 2LM=4AL bits in this construction.

## 2. One toggle carries both the new entry and a phase change

Number physical cells c=0,…,2L−1. The wire labels inside a cell are
all M integers 0,…,M−1, **including 0**. Let d(c) be the XOR of the
labels of live wires in that cell. Let p(c) be the parity of the count
of those wires. Neither number has a separate register. At position
i within either row, the decoded data is d(c) XOR Kᵢ for a fixed key
K specified in §3. A pair (a,u) of a letter and a snapshot bit is
represented by 2a+u.

To replace decoded value v by z, toggle local wire v XOR z. Because
M is a power of two, this label always exists. The physical address
in the one-based move convention is

    cM + (v XOR z) + 1.

Thus local label zero is a real wire, **not** a stay command. XOR
cancellation gives the new decoded value z; p(c) flips regardless
of the old wire value. Other cells are unchanged. Even at v=z this
writer spends exactly one physical flip.

**Reading the phase without time.** At each reachable word, there is
a c<2L and a Boolean z such that

    p(j) = not z    for j < c,
    p(j) = z        for j ≥ c.

Initially c=0 and z=false. Toggling in cell c increments c when
c+1<2L; at the end it gives c=0 and replaces z by its complement.
Consequently z=p(2L−1), and c is exactly the number of cells whose
parity differs from that last parity. Both are read from wires already
counted above. No pointer is updated elsewhere. This also works at
L=1, and L need not be a power of two. A full tour need not restore
the old physical word, only the next address.

The current row h is the second one iff c≥L, and i is c within row
zero or c−L within row one. The proof may refer to the chronological
index of a word to verify behavior; **the two controller functions
do not take that index as input**. Clocklessness here means no free
tick value, not the absence of symbol arrivals.

## 3. Startup without reserving a new letter

When a row is complete, its L cells give one state snapshot Z from
their low bits in increasing bit order, and a chronological word f
from their upper parts. For a cell code u, recover the letter by
floor(u/2) mod D. The reduction does nothing on written letters and
keeps the function total on other register words. Write δ*(Z,f) for
L ordinary transitions from Z. The current block start is normally
that replay from the **opposite** row. At startup the opposite row
has never been written. An all-zero data stream need not preserve
the initial state.

The following entirely offline choice works for every total finite
device. Ask if there exists a state Z∈[0,2^L) and a legal word f of
exactly L letters with δ*(Z,f)=s₀. This tests the **whole** finite
machine, not merely a sample run or paths from s₀. Use one fixed
mode and the same fixed mask for both rows.

* **A path exists.** Choose one witness Z,f and put
  Kᵢ=2fᵢ+bitᵢ(Z). A physically untouched row decodes to that
  prelude, which replays to s₀. There is no special-case replay
  in this mode. Z need not be reachable from s₀. The prelude is
  a fixed circuit encoding, not a source observation or fabricated
  measurement submitted for scoring.
* **No such path exists.** Use Kᵢ=bitᵢ(s₀) and enable this single
  exception: when the current row is the first and the opposite
  snapshot equals s₀, take s₀ directly instead of replaying.
  In particular this initializes the empty history. A real second
  row starts only after a complete first row, hence at a state reached
  by L transitions from a bounded state. It cannot start at s₀ in this
  mode. The exception can never absorb a completed real second row.
  It must **not** be applied to the first row's initial snapshot.

One way to find the prelude is to propagate the set of all logical
states forward L rounds, storing one witnessing predecessor and letter
per reached state and round. A simple table implementation inspects
at most L·D·2^L transitions and stores at most (L+1)·2^L records
during design. This is not online persistent storage. The mode bit
and L mask values are fixed constants in the transition and readout
logic. The bound is not for an unknown transition table learned on
the fly. Changing how unreachable states are filled can change the
choice of mode, but not the simulation.

**Simpler alternative, written only.** One can instead reserve a
new input symbol numbered zero, make it act as identity, renumber
the initial state zero, and shift the D real letters to 1,…,D.
Use the zero mask. The untouched previous row now represents L
identity steps. This costs 4L times the least power of two ≥D+1.
It does not justify treating the original symbol zero as idle.
The main theorem avoids this extra alphabet slot.

## 4. Same-tick invariant and bank handoff

Let O be the block origin recovered from the opposite row using §3.
For phase (h,i) maintain the following facts:

1. i<L, and the parity pattern of §2 points to (h,i).
2. O<2^L. If h is the second row and startup mode is exceptional,
   O≠s₀.
3. The first i cells of the current row carry the first i bits of O.
4. Replaying their i letters from O gives the actual current state x.

They hold at the initially zero word: §3 gives O=s₀ and the prefix
is empty. The writer, knowing the physical word and the next letter a,
reconstructs O, selects the current cell, and replaces its data with
2a+bitᵢ(O) as in §2. The previous row and earlier prefix do not
change. Thus the longer prefix reconstructs δ(x,a) when replayed
from O. If i+1<L the invariant follows immediately.

If i+1=L, the row just filled now contains the complete snapshot O
and L real letters. It becomes the opposite row. Replaying it gives
δ(x,a) with no exception: after row zero the new current row is the
second, and after row one its snapshot cannot be s₀ in exceptional
mode by item 2. The new origin is bounded by the ordinary table.
When the new row is second and exceptional mode is enabled, δ(x,a)
is also not s₀, since the row just filled would otherwise constitute
a forbidden predecessor path. The prefix is empty again and the
parity pattern points to its first cell. No physical copy, erase
or reset accompanies the row transition.

The readout reconstructs phase, recovers the origin and replays only
the already written prefix. It applies the original report to that
state. This proves equality at the empty history, at the arrival
that fills a row and at every intermediate tick, indefinitely.

## 5. Resource conclusions and boundary

For the converse, number each b-bit physical word by its binary
encoding and simulate its single flip with an unrestricted transition.
This costs b ordinary bits and uses no clock. Thus if L and b are
the minimum widths for a common report predicate, then

    L ≤ b ≤ 4AL.

For two tasks with equal minimum L, each physical width is at most
4A times the other. When L=0 both vanish, so do not form a ratio.
For D=2 the upper bound is 8L. The public-time compiler used 6L
on binary streams, but those are upper bounds for **different
interfaces**, not proof of an unavoidable 2L clock surcharge.

**Exact cell claim, not a global optimum.** For an independent
black-box cell, require every physical old word to be able to store
any one of Q requested values and simultaneously invert a Boolean
marker. Stay is then impossible. At a fixed old word each of the Q
outputs needs a different nonzero address, so at least Q wires are
necessary. For Q=M=2A, the XOR construction attains this exactly.
That model is stronger than a particular whole-device writer:
the snapshot bit in §4 is constrained by the prior state. One cannot
sum these local lower bounds to infer optimality of 4AL.

**Unpriced work.** In a direct evaluation, share intermediate results
inside each combinational function. The writer runs either zero or L
old transitions. The post-arrival reader runs either zero or L for its
origin, plus the new i<L prefix. Together these cost at most 3L−1
old transitions per arrival when L>0. Reading cell parities, counting
disagreements, retrieving the selected mask, calculating syndromes
and old report logic are additional work. Straightforward scans touch
O(AL) wires per evaluation. All loops have fixed finite size and can
be unrolled; the theorem prices persistent mutable bits and toggles,
not fixed circuitry, transient wires, gate depth, wall-clock latency,
energy, or resistance to bit errors. Reusing a free phase counter
would change the interface; we do not do that.

**Why not arbitrary time-varying originals?** On a one-letter alphabet
require the report to alternate false/true, starting false. A public
tick gives the report with no bits. Without public time a zero-bit
word cannot distinguish empty and one-letter histories, while a
single bit toggled at each letter works. In particular no finite
multiplicative comparison to a zero-bit public-time baseline can
hold for all tasks. The homogeneous assumption concerns the
controller, not a requirement on the environment's distribution.
