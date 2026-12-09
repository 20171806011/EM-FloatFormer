# M6: eleven slots suffice for three reads; ten would require a nonlinear cache

For seven independent phase signs and every late exact parity, the
unrestricted threshold for three addressed bit reads is now bracketed
as **ten or eleven physical binary slots**. Nine fail even with
adaptive addresses and fully nonlinear encoding
([dfdfeda2](https://github.com/20171806011/EM-FloatFormer/commit/dfdfeda2ab3c0e4408948b8e1f6c2f9f6da685a0)).
Ten fail for every **linear** bank, including non-systematic ones and
adaptive readers. Eleven suffice with the explicit fixed linear
decoder below. The remaining question is exactly the unrestricted
nonlinear ten-slot case; this note does not solve it.

The scope is the same as in the prior [M6 interface](https://github.com/20171806011/EM-FloatFormer/commit/c31738b6f9c9c3a966f5142a0341d0da16086515)
and [covering correspondence](https://github.com/20171806011/EM-FloatFormer/commit/ec74a28d59792db5f7b103aa186418d66dbf55d1):
freeze a binary cache before learning the requested parity.
One probe accesses one binary slot and the exact answer bit gives the
normalized terminal power 0 or 2. No raw input outside the frozen
bank, physical reread or hidden query-dependent state.

## An explicit three-read bank with literal eleven slots

Let x_0,...,x_4 be the first five bits, u,v be the remaining two,
and L be the XOR of the first five. Store the seven original bits
and **four** additional bits:

| Slot (zero based) | Summary | Source mask (decimal) |
|---:|---|---:|
| 7 | u XOR v | 96 |
| 8 | L XOR u | 63 |
| 9 | L XOR v | 95 |
| 10 | L XOR u XOR v | 127 |

L defines write-time computation, **not** a free read slot.
Write the query as XOR of the subset S of the first five bits
plus B in {0,u,v,u XOR v}. The read addresses are chosen from
this query alone:

- If |S|<=2, read its original bits plus at most one slot for B.
- If |S|>=3 and B is nonzero, read its first-five complement
  (size at most two) plus the one existing slot for L XOR B.
- If |S|=3 and B=0, read the three original bits directly.
- Otherwise |S| is four or five and B=0. Read at most one
  complement bit, then u and L XOR u.

Every case uses at most three addressed reads. The accompanying
shortest-witness table is an independent enumeration of the
232 subsets of at most three of the eleven slots, not a
look-up a decoder must store with the source. The minimum-read
histogram for this bank is **1, 11, 41, 75** at depths 0, 1,
2, 3 respectively. The 11-bit depth-two feature dimension is
67<128, so even an unrestricted decoder/encoder cannot make
the worst depth two. The known covering code is the classical
[11,4] relation code obtained by four repeated generator
coordinates from the [7,4] Hamming code. In this systematic
presentation the five original group coordinates agree in
every relation word; puncturing four leaves a seven-column
parity check with the seven distinct nonzero three-bit
columns. This is a concrete read lookup from the classical
construction, not new covering-code parameters.

## Why a tenth linear slot cannot do this

For **any** injective linear bank y=A^T x, the 7-by-10 matrix
A must have rank seven, not necessarily raw systematic columns.
A full decision path that reads slots I fixes an affine flat
of physically possible x. If q is outside the span of the
read columns, a translation in the kernel of those read
linear forms changes the requested parity without affecting
that transcript. Therefore an exact leaf must span q. The
actual optimal read count for query q is precisely the
minimum weight of a solution to A w=q, also attainable by
a fixed XOR of those cached cells. The maximum over q is the
covering radius of the **relation code** ker A, dimension
three. This is not the covering radius of the raw stored
code im(A^T), and the argument does not apply to nonlinear
cells. Known affine offsets also do not help because the
decoder can subtract each known offset when reading a cell.

[Graham and Sloane, Eq. (42) and Theorem 21](https://mathweb.ucsd.edu/~ronspubs/85_01_covering_radius.pdf#page=24)
give t[10,3]=4 and t[11,4]=3. For these small parameters
there is also a short independent check of the lower bound
without any codebook search:

1. A generator matrix of a dimension-at-most-three length-10
   code has at most eight column types (pad generator rows
   with zero if needed). Thus two columns agree. If both are
   punctured, the original radius is at least the new radius
   plus one: append 0 and 1 to a farthest punctured word at
   those two positions, so every full codeword pays one
   additional mismatch.
2. If the resulting length-eight generator has all different
   columns, they are all eight types. Every nonzero linear
   functional on the type space takes the value 1 exactly
   four times, so the all-ones target is at least distance four
   from that code. Otherwise a second equal-column puncture
   leaves a length-six code with no more than eight codewords.
3. Eight radius-one balls of size seven cannot cover the
   64 six-bit words. Thus the length-six radius is at least
   two; adding back both equal-column pairs makes the
   length-ten radius at least four. The previous depth-four
   construction with unused padding reaches four.

Together with the nine-slot nonlinear lower, the exact
linear threshold is eleven and the unrestricted threshold
is ten or eleven. Whether a **globally nonlinear** ten-slot
encoder, with any adaptive three-bit readout, exists is not
answered by the relation-code lower bound or this decoder.
No claim is made about memory timing, host speed, write
routing costs or measured energy.

## Reproduce

~~~sh
python3 -B verify.py | cmp - exact-check.txt
python3 -B verify.py --shortest | cmp - shortest.tsv
lean --trust=0 -DwarningAsError=true ElevenSlots.lean | cmp - lean-axioms.txt
! grep -Eqi 'sorryAx|warning:|error:' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Use pipefail. Python replays the 128 direct formulas, shortest
witnesses and all 16,384 input/query pairs; it independently
enumerates the relation words and the two covering radii for
the eleven-slot/Hamming construction. Lean 4.19.0 checks
the 128 finite short-mask cases, identical-column mismatch,
all-eight-types distance, size-six sphere obstruction and
the 11-bit degree-two dimension arithmetic. The affine-flat
reduction, covering-radius arguments and general readout
interpretation are written proofs. No nonlinear search,
new measurements, real models, hardware or publication.
