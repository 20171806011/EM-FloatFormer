# Two actual-law lower bounds

## 1. Timeline and common source

Let m≥0, k=5m+4, n=3k. Word positions are numbered from zero, with
position 0 the low bit. R cyclically rotates right by one on n bits:
(Rx)ᵢ=x₍ᵢ₊₁₎ mod n. The process starts at X=Y=0. In each source row
there is a **single** eight-letter law shared by both forecasting tasks:

    Pr(a=0) = p(X),   Pr(a=1) = p(Y),
    Pr(a=i) = (1−p(X)−p(Y))/6     (2≤i≤7).

The two laws use different tilts; p depends on the low bit only.

| Law | Low bit 0 | Low bit 1 | Every letter ≥ |
|---|---:|---:|---:|
| Original (denominator 48) | 6/48 | 18/48 | 2/48 |
| Near-uniform (denominator 96) | 9/96 | 15/96 | 9/96 |

After a is emitted, update both source states by

    X ← R X XOR f(a),     Y ← R Y XOR g(a).

The three bits of a go to positions 0,k,2k in f(a). For
v=(I+R+R²+R³+R⁴)e₀ over GF(2), take g(0)=0 and
g(1),…,g(7) equal Rʲv for j=0,1,−1,2,−2,3,−3 in that order.
A zero letter still rotates both logical states. Nothing is selected
by the forecasting agent. All finite histories have positive probability.

Fix one task in advance. A deterministic b-bit register starts at zero.
At each tick, public time and the current word determine a scalar forecast
for event 0 (X task) or 1 (Y task). The agent then sees that one fresh
letter and, as a function of time, register and letter, stays or flips a
single bit. There is no other persistent state, not even the previous
forecast; arbitrary aliases and time-dependent encodings are permitted.
Fresh information cannot be reread. Combinational work and timekeeping
are free. In particular, a state-count argument alone does not bound the
radius in which a register can move. The agent is ordinary online, not
an encoder with continuing access to old inputs.

For a fixed earlier history h, draw k arrivals u then n continuation
letters w under this conditional law. Score all 4k reports, before
each of those letters. Equivalently choose a uniform index after the
run. For report r and true conditional probability p, the two losses are

    |r−p|,                   (r−p)².

The second is excess of the scalar binary Brier score over the oracle:
p(1−r)²+(1−p)r²−[p(1−p)²+(1−p)p²]=(r−p)².
It is not absolute error against the realized 0/1, nor total Brier error.
The analysis never gives the chosen time or continuation to the agent.

### Shared state geometry and upper bounds

From a fixed past, k new X columns occupy all distinct coordinates
jk−t modulo n, j=0,1,2 and ages t=0,…,k−1. Their 8ᵏ possible strings
therefore biject with n-bit X endpoints, translated by a fixed rotated
old state. If the same continuation is appended to two states, the XOR
of the two states rotates without intervention. The next n low-bit
differences, including the one before the first continuation arrival,
are precisely the n initial XOR bits, for **every** common continuation.
The same identity holds for Y. Thus logical states have equal
continuation distances after identifying them by their bit vectors:
at continuation length j the scalar discrepancy is exactly the gap
between p's bins times the starting XOR bit at j mod n.

Within each task all logical states are simultaneously reachable at a
late enough tick. For X this follows above by padding at the start.
For Y use one rotation of v at each age or choose column zero. The n
rotations form a basis: a vector in the kernel of I+R+…+R⁴ is fixed
by R⁵, hence constant because gcd(5,n)=1; a constant in that kernel
is zero. This establishes the statement about exact logical states,
not a lower bound of 3k on the average-error Y problem. The two choices
of raw per-letter probability change neither reachability nor exact
distinguishability. Here and below the per-law probabilities may differ
across histories even when all scalar X forecasts currently agree.

Store physical bits indicating a subset of a fixed dictionary of nonzero
columns, with XOR syndrome Z. At time t decode RᵗZ. To ingest a, toggle
the bit for R⁻⁽ᵗ⁺¹⁾f(a), or for R⁻⁽ᵗ⁺¹⁾g(a), staying if that column
is zero. Y's dictionary needs at most n rotations; X's needs at most
7k since Rᵏ merely permutes the three sites. This is a single physical
flip, not a free physical permutation. Time selects the logical frame.
Either exact task can simply keep its n logical bits with unconstrained
writes. These upper bounds describe two separate choices of predictor.

## 2. Original law, finite k=4, initial history empty

Here n=12 and the full score has **16** terms. Consider the register
after the first four arrivals. There are at most

    ∑_{i=0}^4 binom(12,i)=794

accessible register words for any b≤12. (Pad shorter registers by
zeros.) Fix two distinct old strings sharing a register. Their X
endpoints differ; let j<12 be the first differing bit. At every common
prefix of length less than j, the two conditional event-0 probabilities
coincide. Event 1 can change by at most 1/4, with the residual equally
spread in the opposite direction across the other six letters. Thus the
sum of pointwise minima of the two next-letter laws is at least 3/4.

For each common length-j prefix take the product of these one-step
minima along that prefix. Its value is bounded above by **each** of
the two prefix probabilities. Its sum over all length-j prefixes is
at least (3/4)ʲ by induction. This subprobability coupling does not
assume the future laws coincide, use independent suffixes, or condition
on a particular rare suffix. At the j-th forecast (zero-based), the
two targets differ by 1/4 on every common prefix of length j. The
register and public time give equal reports there. By the triangle
inequality for absolute error and the midpoint identity for squared
error, the sum of the two losses is at least 1/4 or 1/32 respectively.

Scale absolute error by 4 or squared error by 32. For the chosen scale,
call an old string light if at **every** j the corresponding conditional
expected scaled loss before continuation letter j is strictly less
than (3/4)ʲ/2. The preceding coupling bounds the sum at the first
disagreement by at least (3/4)ʲ, so at most one history per register
is light. In particular at most one can have total continuation loss
below half the uniform pair bound. Every non-light history pays at
least (3/4)¹¹/2 in expected **total** scaled continuation loss. No
representative's own loss is charged repeatedly.

Let wᵤ denote each old word's probability numerator over 48⁴.
Discard at most the mass of the 794 heaviest words. Rather than relying
on a sort, the proof uses the clipping bound

    ∑_{not light} wᵤ ≥ ∑ᵤ min(1296,wᵤ) − 794·1296
                    = 2,900,448 − 1,029,024
                    = 1,871,424 = (361/1024)·48⁴.

The clipped sum over 4,096 words is reduced by the Lean kernel, and
the Python check independently computes both the direct sorted tail
and its equal clipped certificate. Adding the four nonnegative arrival
losses, *dividing by all 16*, and removing the scale gives

    MAE ≥ (361/1024)·(3/4)¹¹ / (16·2·4)
        = 63,950,067 / 549,755,813,888 > 1/20,480;
    excess Brier ≥ (361/1024)·(3/4)¹¹ / (16·2·32)
        = 63,950,067 / 4,398,046,511,104 > 1/655,360.

This is a finite result for the original law. It does not imply a
uniform error floor as k grows: the overlap argument alone decays
exponentially in the possible first disagreement time.

## 3. Near-uniform law, all k=5m+4, arbitrary earlier history

Here the actual support remains strictly positive and the forecast
bins remain a fixed 1/16 apart. Fix h and a controller with 10b≤31k.
Index the full 8⁴ᵏ paths by i and write wᵢ for their **joint**
conditional probability numerators. For clarity 8⁴ᵏ means 8^(4k).
A one-step row sums to 96; the sum of its squared entries is at most
1,176. Successive conditioning gives

    T=∑wᵢ=96^(4k),     ∑wᵢ² ≤1176^(4k).

No independence is assumed. In particular a continuation can itself
contain statistical evidence about the earlier state.

### Packing with the actual suffix as side information

Threshold the report at 1/8, taking equality high. For each path record
the triple

1. the n-letter continuation, encoded in 3n bits;
2. the physical register after exactly k arrivals following h;
3. an n-bit error mask for the thresholded predictions, at continuation
   times 0,…,n−1 and strictly **before** the corresponding letters.

This is an injective map. Given the same register and suffix, a decoder
can simulate the same reports causally; the error mask then recovers
the true low bits. The rotating XOR argument recovers X at the cut,
and the translation-bijection recovers the k arrivals. The suffix is
given only to this converse decoder, which is a relaxation. Neither
the actual predictor nor the probability law acquires a free signal.
No special prefix is selected in this proof.

Write vᵢ for correct positions in the mask, eᵢ=n−vᵢ for mistakes.
For fixed h the register after the k arrivals has Hamming distance
dᵢ≤k from its pre-block value, not from an arbitrary chosen state.
Weight that register by 2^(b−dᵢ); the weights sum to 3ᵇ on the whole
cube. Weight the mask by 256^vᵢ, summing to 257ⁿ over all masks.
Summing the product over injectively occupied cells yields

    2ᵇ∑256^vᵢ ≤ 8ⁿ · 2ᵏ · 257ⁿ · 3ᵇ.

This bound uses only the cut after k writes, allowing arbitrary causal
processing of the later arrivals. Cauchy applied to the true law gives,
for S=∑wᵢ16^vᵢ,

    2ᵇ S² ≤ Dᵏ 3ᵇ,    D=1176⁴ · 8³ · 2 · 257³.

### Exact exponent comparison

Suppose ∑wᵢeᵢ≤kT/160. Then 160∑wᵢvᵢ≥479kT, so

    S^160 ≥ T^160 · 16^(479k).

One entirely integer proof expands the 160th power of the single
weighted sum. For each tuple with sum of correct counts z, apply
(1+z)16ᵃ ≤ 16ᶻ+a16ᵃ at a=479k and use the mean bound after summing.
The product is algebra only, not a physical independence claim.

Raising the Cauchy bound to power 80 gives a contradiction because
80b≤248k and the following strict integer comparison holds:

    D^80 · 3^248 < 2^248 · 96^640 · 16^479.

The ratio of the left to right side lies strictly between
959092/10⁶ and 959093/10⁶. No floating-point logarithms are needed.
Therefore the expected number of continuation mistakes exceeds k/160.
Even dividing by **all 4k** reports, the mean thresholded error is
strictly above 1/640. A mistake forces absolute loss at least 1/32
and excess Brier at least 1/1024. The stated two bounds follow.

The proof does not transfer unchanged to the original law. The
one-step collision ratio 8∑pᵢ² can be 7/3 instead of 49/48. Replacing
(1176,96) by (672,48) makes the displayed comparison fail by a factor
above 2^300. This is a failure of this certificate, not evidence that
an efficient original-law predictor exists or that no other proof can
work. The large-k, fixed positive average-error question for that law
remains open here.
