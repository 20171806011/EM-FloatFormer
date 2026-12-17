# Why serializing one old letter is not a reduction

This is a written analysis with [integer tests](exact.py), not part
of the new Lean theorem. It audits the exact source and column
convention of [the fixed-scalar family](../causal-fixed-scalar/PROOF.md).
Assume the old parameters r≥3, k≥2, d=2^r=2L+2, L=kr; examples
r=5,7. One old letter cost **one** update. On a stream of bits there
are **r** updates during its transmission.

## 1. Literal binary transmission of the old law

Each old packet is now encoded by r binary symbols in the natural
order, most significant first. Conditional on the old complete
history, a leaf (old letter 0) has probability at least 1/8. If every
binary conditional probability were bounded below by a common η>0,
every leaf would have probability at most (1−η)^r. This tends to
zero, a contradiction as r grows; a fixed permutation of the code
words does not fix this. Directly, at the zero state after an initial
prefix of r−2 zeros only the four old possibilities 0,1,2,3 remain.
The conditional probability of next bit 1 is

    [2 × 3/(4(d−2))] / [1/4 + 2 × 3/(4(d−2))] = 6/(d+4).

Even without a probability floor, “next binary symbol is 0” and
“next binary symbol is 1” are complementary. Reflecting any report
z to 1−z preserves absolute error, so these two scalar tasks have
identical bit costs. Predicting the old packet events is not a pair
of next-bit questions: at a packet boundary each is an r-bit
cylinder. The old one-flip-per-letter proof gives no one-flip-per-bit
converse. After k complete packets the radius can now be rk=L, not k.

## 2. Holding the old answers between packet boundaries

For clarity, retain two distinct scalar next-event questions while
specifying an actual finite input source. This is a **changed law**.
At each tick emit z∈{0,1,2,3} with probabilities

    p(x),  p(y),  (1−p(x)−p(y))/2,  (1−p(x)−p(y))/2,

respectively, where p(w)=(1+2(w mod 2))/8 and x,y are the most recent
completed packet states. Every symbol has probability at least 1/8.
Use z mod 2 as the packet bit. After r bits form their value a and
advance x,y once by the old packet rules. Leave x,y unchanged at all
other ticks. A finite source can store a partial prefix and phase;
the predictor sees just the emitted z, with time public. Both tasks
report at every tick, including the empty history and all intermediate
phases, without seeing a fresh letter at readout. All parity strings
are possible. Equivalently the deterministic proofs below use the
parity stream and hold the two scalar answers at intermediate times.

At a completed packet state the old updates are

    X: remove the oldest r-bit block o and append R_r o XOR a.
    Y: y ← R_L y XOR g(a).

Here R is cyclic right rotation. The column g(0)=0, g(1)=all ones.
For j=0,…,L−1 the pair g(2j+2), g(2j+3) is the singleton at j and
its complement, ordered so every column's low bit equals letter
parity. The L-bit forecast differences on common *completed* packet
suffixes are unchanged. Intermediate prefixes must now be priced.
Fix 0≤ε<1/8.

### X costs exactly L bits even with one physical write per tick

At packet boundaries all 2^L old states are reachable at equal time
and distinguishable by future common packets. This gives the L-bit
lower bound. Store k physical blocks of r bits, initially zero.
After t complete packets the oldest slot is i=t mod k; that slot
has already been updated h=floor(t/k) times. Its bits in logical
order are its physical bits rotated by h. During the next packet,
on receipt of data bit j (order r−1,…,0), toggle position

    (j+h+1) mod r

of that slot iff the incoming bit is 1. Each previously untouched
bit there equals old logical bit j+1 modulo r. Thus once the packet
finishes, the slot, now read in frame h+1, is exactly R_r o XOR a.
The writer needs neither a payload latch nor a copy of o. Slot and
rotation indices are functions of time. The other slots have not
moved. At intermediate ticks the current report needs only the
previous **newest** slot, distinct from the changing oldest slot
because k≥2. At completion that role passes to the just-updated slot.
The first packet starts with the prescribed all-zero state.

### Y needs exactly L+r−2 unrestricted bits

Let j be the count of partial bits, 0≤j<r. For j≤r−2 keep y and
the j-bit prefix, using at most L+r−2 bits. On reaching j=r−1 with
prefix u, instead store the L-bit pending value

    R_L y XOR g(2u)

and the old low bit for the current report. The final input either
takes this pending value or complements it, because g(2u) and
g(2u+1) are complements. L+1≤L+r−2. This is an unrestricted
replacement, not a one-flip claim.

For necessity, at a common tick with j=r−2, every (y,u) with
0≤y<2^L and 0≤u<2^(r−2) is reachable: first take L packets giving
the desired y and then any such prefix. If two pairs share a tag at
that tick, appending the same two bits 00 must lead to equal logical
states, or the future packet forecasts separate them. The same is
true with 10 instead. XOR the two equalities; the resulting

    g(4u) XOR g(4u+2)

must agree for their two prefixes. For u=0 this vector has all ones
except position 0. For u>0 it has support {2u−1,2u}. These are
all distinct (L≥6). Hence u is identical, then so is y since the
rotation is invertible. Thus 2^(L+r−2) tags are necessary.

### Y has a one-flip implementation in 2L+r bits

Use d−1=2L+1 physical bits with the nonzero columns g(a), plus r−1
prefix bits. On each of the first r−1 arrivals overwrite one specific
raw prefix bit, staying if it already matches. Never clear the
prefix in bulk. At the last arrival use that bit and all r−1 stored
bits to form a. With t complete packets before this one, toggle the
wire labeled R_L^−(t+1) g(a), or stay if it is zero. All rotated
columns are present. The logical decoder is R_L^t of the live-column
XOR after t complete packets and ignores the prefix; this remains
correct at every intermediate tick. The wires are not permuted.

So in the held protocol the former expensive task X costs L, while
the other requires at least L+r−2 and at most 2L+r. The sign of the
gap actually reverses, and the unrestricted costs no longer agree.
This is **not** a counterexample to the fixed-alphabet theorem and
not a reproduction of the old packet probability law. It exposes
what fails when one substitutes a packet for an arrival without
accounting for each tick.
