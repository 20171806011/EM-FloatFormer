# Three probes, two extra nonlinearities: what actually becomes readable?

Seven source bits, ten stored binary cells, and one exact parity (mask 0–127) revealed after storage. Depth is worst-case physical cell reads; computation is free. This is a finite zero-error model. We read the [pinned affine-agreement and saturation result](https://github.com/20171806011/EM-FloatFormer/commit/e5849168f8585a83c109153e67bf9664bfb8aeb4) before the search.

**A routing gain exists and has a price.** One explicit two-nonlinearity systematic code computes **99/128** queries with adaptive depth three, against **91/128** at the same depth with addresses fixed per query before any read. It retrieves **79 and 127**, two queries missing from the pinned 120-query affine code. It loses 23 other queries from that comparator: this is not an improvement in total coverage. A separate five-control switch also gains 79 and 127, at **91 adaptive versus 83 fixed**, while attaining (without exceeding) the old 64-of-128 affine-agreement ceiling. In a second, more nonlinear family, every one of 8,960 designs retrieves **exactly the same 83** queries as its eight unchanged linear cells alone, despite passing the strict global affine-agreement filter. Being far from affine and having useful adaptive retrieval are different requirements. No ten-cell code for all 128 is established or ruled out by these searches.

| Code or finite family | adaptive | fixed (optimal per query) | Previously missing masks gained |
|---|---:|---:|---|
| Pinned affine dictionary | 120 | 120 | baseline |
| Pinned four-control, two-output witness | 83 | 83 | none |
| Highest total of 11,760 balanced three-control designs | 99 | 91 | 79, 127 |
| Largest adaptive gap in those designs | 95 | 83 | none on this example |
| Five-control switch at sharp global agreement cap 64 | 91 | 83 | 79, 127 |
| Each of 8,960 shifted four-control product designs | 83 | 83 | none |

## Constructive certificate

Physical cells and source axes are numbered from zero. Start with linear column masks (1,2,4,8,16,32,64,85,102,120). Each column's bit is the dot product mod 2 of its mask with the source. The first seven cells remain systematic. Take z = x0 + 2 x1 + 4 x3 and F=(0,2,3,1,0,3,1,2). XOR the low and high bits of F[z] into cells 7 and 8 respectively. Denote stored cells by y.

| Query | Read y3; if zero | If one |
|---|---|---|
| 79 | y4 XOR y7 | 1 XOR y5 XOR y8 |
| 127 | y5 XOR y7 | 1 XOR y4 XOR y8 |

This is a routing effect, not a general-purpose faster code. On the zero branch, the perturbation of cell 7 equals x1; on the one branch, that of cell 8 equals x0. Each selected output therefore has a simple correction on its own branch. For each query, **every** fixed three-address set has a pair of sources with identical readouts and opposite required outputs. There are 120 address sets and 120 explicit pairs for each query in the Lean witness. Reordering/repeating addresses, using fewer, or computing a different function of the read bits cannot repair a collision. Among the 99 exact queries, eight need adaptivity relative to the best fixed triple: 23,31,39,47,71,79,119,127. The designated affine code misses 15,27,43,63,79,91,107,127.

### A routed code exactly at the global agreement boundary

Keep the same base columns. Write a=x0, b=x1, c=x2, s=x3, e=x6, and h=ab, with all following operations in GF(2). Perturb cell 7 by b+s(h+e) and cell 8 by a+(1+s)(h+c). Thus when s=0, the first perturbation is b; when s=1, the second is a. Both read recipes above remain valid; all eight previously listed adaptive-only queries stay adaptive-only, while fixed addressing now yields exactly the 83 always-linear queries. Consequently **91 adaptive, 83 fixed**; this is not a claim that 91 is optimal under the agreement cap. On each of the four slices formed by fixing the two unused control axes x4,x5, a whole-bank affine fit restricts to an affine fit on the two corrections on 32 controls. Lean verifies the exact maximum there is 16, achieved by the comparator (b,a). Keeping all other columns gives the sharp global value **64/128**. No claim about satisfying every later necessary test follows. This contrasts with the 99-query switch, which fails even the old 64 global condition, and with the product family below, which satisfies the global condition strictly but gives no routing gain.

## Search domains (finite and deliberately limited)

1. For each of the 35 unordered triples of source axes, encode them in increasing order as the low-to-high bits of z. F maps the eight control words to four two-bit symbols; each symbol occurs exactly twice. Quotient out output translation by enforcing F(0)=0: adding a two-bit constant just complements fixed cells. Require all three nonzero scalar combinations of the output bits to be nonlinear (linear and affine coincide for this test at F(0)=0). This gives **336 tables × 35 = 11,760 parameters**. Exactly 1,800 recover at least one omission of the specified affine baseline (1,680 recover one, 120 recover two); none recover three. The best total is 99 (eight parameters); the largest adaptive-minus-fixed difference is 12. Full histograms are in census.txt. The 99-query table has a two-output affine fit on 5/8 control words, so this code agrees with one affine bank on 80/128 rows; the previous 64 cap already precludes its universality.
2. For each of the 35 unordered four-axis sets let z be their sorted four-bit word. Read u and v as the low/high two bits of z in the polynomial basis of GF(4), with t²=t+1. Set F(z)=uv plus two arbitrary GF(2)-linear forms on z, one per output bit. Thus **35 × 16² = 8,960 parameters** (output constants again redundant). In all cases the query set, not just the count, is exactly the 83 masks expressible as XORs of at most three of the unchanged columns 1,2,4,8,16,32,64,120. The best two-output affine fit to the unshifted multiplication table has exactly 7/16 agreements, attained by zero. Adding the output forms does not change that bound. Fix the three non-control source bits: any affine whole-bank comparator restricts, after subtracting the baseline, to an affine comparator for the two corrections on that slice. At most seven full words agree per slice, or **56/128 globally**, attained by matching the other columns and the affine shifts. Every member strictly passes the old global ceiling of 64/128; this is not a claim that all previous necessary tests are passed, nor a no-go theorem for other bent functions, changes of input basis, or general encoders.

## Exact grader for any supplied codebook

Give grader.cpp 128 ten-bit decimal words, one per source in increasing binary order, as a whitespace-separated file. For a partial assignment of stored addresses, its **fiber** consists of the source words that realize it. Fix any one reference source x0 in a nonempty fiber. A parity mask q is homogeneous there precisely when q·(x XOR x0)=0 for every source x in the fiber, equivalently when q annihilates the span of the differences. Empty fibers are vacuously homogeneous. The C++ program builds a 128-bit set of such masks using intersections of precomputed parity-zero sets; it does not replace integer equality with floating-point tolerance.

At an internal transcript, a query works under a specified next address iff it works on **both** answer branches. Intersect their bitsets; union over legal choices of next address. Address choices may depend on the query and all prior answers. Early output is always possible in the recurrence by padding with unused addresses, and repeating a read is never informative. Only 1+20+180+960=1,161 unordered partial assignments through depth three are needed. Fixed-query triples instead intersect all eight final fiber sets for each address triple and then union those sets over triples. verify.py independently works one query at a time on row bitsets, searches binary trees directly, and replays all its positive trees on all 128 sources for the two pinned codes, the three-control highest-total and largest-gap representatives, the five-control routed code, and two product-family examples.

## What the Lean kernel actually checked

* Grader.lean proves, with types unrestricted, that the existential-address, both-children recursion (including stopping early) is equivalent to existence of a correct depth-bounded tree on the source fiber. It also checks the reference-point homogeneity characterization under the stated difference/equality law. Instantiation of this law by GF(2) bilinearity, removal of repeated reads, and translation to C++ bitsets are written arguments, not verified compilation.
* Witness.lean checks the two displayed recipes against all 128 sources by kernel reduction, and proves from explicit collisions that neither query admits any decoder for any of the enumerated distinct three-address sets. The bridge that fewer addresses can be padded and sorted is described above. This is stronger than a spot-check of the two positive trees.
* Routed.lean checks the two positive recipes on all 128 sources of the five-control switch, all 4,096 pairs of affine scalar fits on its 32-point control table, and the attaining comparator. The four-slice lift is written. Python checks every fixed triple for this code; the formal fixed-triple negative certificate in Witness.lean concerns the 99-query variant.
* Product.lean verifies all 1,024 pairs of affine four-input scalar fits against the base GF(4) table and the attaining 7/16 fit. The slice and affine-offset lifting arguments above are written, not mechanized.
* The 20,720 parameter census, the two full coverage maxima, the independent Python counts, and the C++ implementation are **not** end-to-end kernel proofs. No native_decide, sorry, postulated theorem, GPU measurement, or claim about all ten-cell banks. The exact Lean output is in axioms.txt.

## Reproduce

GCC with unsigned 128-bit integers, Python 3.10+ and Lean 4.19.0 (Std only). Run inside this directory:

~~~sh
set -eu
g++ -O3 -Wall -Wextra -std=c++17 grader.cpp -o /tmp/emff-m6-grader
/tmp/emff-m6-grader | cmp - census.txt
python3 -B verify.py | cmp - independent.txt
(for f in Grader Witness Product Routed; do lean --trust=0 -DwarningAsError=true "$f.lean" || exit 1; done) | cmp - axioms.txt
# Standalone inspection for another 128-row bank:
/tmp/emff-m6-grader /path/to/128-decimal-words.txt
~~~
