# M6: nine frozen bits still require four reads for some parity of seven phase signs

**Exact closure of the first nonlinear gap.** With seven independent
old relative-phase signs and the full late coherent parity query
suite, every nine-bit static cache requires **at least four addressed
bit reads** on some input/query, even with a globally nonlinear
encoder and adaptive read addresses. Four are attainable. The earlier
degree count allowed three (130 features for 128 parities);
the obstruction is a quantitative strengthening that uses Boolean
decision-tree Fourier energy and mandatory close cache words.
It does not search for a favored codebook or limit the decoder's
computation or scratch.

## Same cache and question as before

Use [c31738b6](https://github.com/20171806011/EM-FloatFormer/commit/c31738b6f9c9c3a966f5142a0341d0da16086515)
and [ec74a28d](https://github.com/20171806011/EM-FloatFormer/commit/ec74a28d59792db5f7b103aa186418d66dbf55d1).
The source is x in F_2^7, with signs s_i=(-1)^x_i.
A late query q asks the exact terminal power
1+chi_q(x) in {0,2}, where chi_q(x)=(-1)^(q dot x).
The entire cache is frozen before q is known. There is no fresh
observation, no reread of raw old signs outside the cache and no
source-dependent public metadata. One read returns one selected
bit. Computation and scratch before, between and after
those reads are unrestricted. Worst-case depth is measured over
all x and q, and correctness is exact. No assumption of
systematic encoding, linearity, sparse writes, low degree in x,
or nonadaptive reads is made. A shorter cache may be padded to
nine bits with constants. If allowing randomness, an exact
probability-one guarantee with worst-case depth cap on this
finite input/query family also leaves a common good choice
of coins; no positive-failure or expected-read bound is claimed.

The prior references give an achievable depth four and the
unrestricted degree argument, but explicitly leave this first
gap open. The public M6 refs were checked: these two branches
remain at the pinned revisions; the other named M6/spare refs
d2b2bf88, ac4ad078, 7381b5e2 and e4ea7082 are not later
resolutions of this unrestricted nine-bit problem.
The standard linear covering-code result already excludes
three for linear banks; it is not used in the new lower bound.

## Proof

**1. Boolean extension and rank.** Exact singleton queries force an
injective cache map. Its image C is any set of 128 codewords of
the 9-cube; no linearity is needed. Suppose every query has a
reader costing at most three. Fix q. The deterministic reader,
even if it uses elaborate calculations, specifies a binary
decision tree: the next address or stop is a function of q and
the bits seen so far. At any transcript reached by no legal
word, stop and set an arbitrary sign; at all reachable leaves
output the terminal power minus one. This extends the reader
to a total f_q taking values in {-1,+1} on the entire 9-cube
with depth at most three. Early leaves and repeated addresses
do not cause a problem: each leaf indicator is a product of
at most three factors (1 plus or minus its bit-sign)/2,
which multilinearizes to degree at most three.

Let W contain the 130 full-cube Walsh columns of degree at
most three (including the constant). Let V be its restriction
to C with rows in source-x order. If a_q is the normalized
Fourier coefficient vector of f_q on the full cube, Parseval gives
||a_q||_2^2=1, not just existence of an arbitrary extension.
On C, V a_q=c_q with (c_q)_x=chi_q(x). All 128 columns c_q,
including q=0, form the order-128 Walsh-Hadamard matrix.
They span the row-data space, so rank(V)=128; otherwise
already a contradiction.

Put G=V V^T. The least-norm real solution of V a=c_q is
V^T G^{-1}c_q: this fits the equation and is orthogonal to
ker V. Hence c_q^T G^{-1}c_q<=1. The targets satisfy
sum_q c_q c_q^T=128 I because there are exactly 128
source parities on exactly 128 distinct inputs. Summing the
128 norm bounds consequently forces

$$
 \operatorname{tr}(G^{-1})\le1.\tag{1}
$$

**2. Necessary clustered cache words.** For each cube vertex z
let n_z be the number of cache words in its radius-one Hamming
ball. There are 512 z and 128 balls of size ten, so
sum_z n_z=1280. For any integer n>=0 the inequality
binom(n,2)>=2n-3 follows from (n−2)(n−3)>=0. Thus
sum_z binom(n_z,2)>=2(1280)-3(512)=1024.

Two distinct radius-one balls have intersection two if their
centers differ in one or two coordinates, and zero otherwise.
At Hamming distance one the two shared vertices are the
centers; at distance two they are the two common neighbors.
Therefore each *unordered* distance-one/two pair contributes
twice to that binomial sum. The latter is exactly the
number of *ordered* distinct distance-one/two pairs of C.
It is at least 1024, with no probabilistic or packing ansatz.

**3. Spectral contradiction.** G has diagonal 130. For two
codewords at Hamming distance d, its entry is
$$
 K(d)=\sum_{t=0}^3\sum_{j=0}^t(-1)^j
       \binom dj\binom{9-d}{t-j},
$$
where binomial coefficients outside their range are zero.
K(1)=56 and K(2)=14 (all ten values replayed). There are at
least 1024 near ordered pairs, so the squared off-diagonal
mass is at least 1024*14^2=200704. Full-cube Walsh orthogonality
gives W^T W=512 I. Restricting its rows cannot increase
the operator norm, so every positive eigenvalue lambda_i
of G is at most 512.

For a=130, use the exact identity
$$
 \frac1\lambda=\frac1a-\frac{\lambda-a}{a^2}
                   +\frac{(\lambda-a)^2}{a^2\lambda}.
$$
The sum of deviations is zero because G has constant
diagonal a. The sum of their squares is
||G-a I||_F^2, exactly the squared off-diagonal mass.
It follows that
$$
 \operatorname{tr}(G^{-1})\ge
 \frac{128}{130}+\frac{200704}{130^2\cdot512}
 =\frac{4258}{4225}>1,
$$
contradicting (1). This closes the gap even in the stronger
class of total Boolean degree-three extensions, not just
ordinary three-probe implementations.

**4. Matching four-read bank.** Store the seven raw signs, their
full product, and one literal unused constant bit, exactly
nine bit cells. For
query set Q, either read its |Q| signs or read the product
and all 7−|Q| complement signs. Choose the shorter, costing
min(|Q|,8−|Q|)<=4. If the storage format requires a writable
ninth slot it may hold a duplicate sign instead; it is still
counted and need not be read.

## Consequence and verification scope

The ninth stored bit cannot reduce the worst case from four
to three for this task even if both extra summaries are
generated globally and nonlinearly. Achieving three in
this exact model requires changing at least the width or
the read interface (or narrowing the target suite); the
bound does not assert that ten bits suffice. Calibration and
the correct physical signed inputs are premises. Serial
bit accesses are not arithmetic depth, physical stage
latency, hardware throughput, or measured energy.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true DepthThree.lean | cmp - lean-axioms.txt
! grep -Eqi 'sorryAx|warning:|error:' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Use pipefail. The exact independent checker uses bitset
orthogonality, a separate Krawtchouk computation, all
262,144 full-cube Gram pairs, all 512 translated ball
intersections, example nonlinear codebooks, exact
Fourier transforms of depth-three trees with early/repeated
leaves, and all 16,384 upper-bound input/query cases. The
general argument is the displayed proof, not sample
enumeration of possible caches.

Lean 4.19.0 checks ten declarations, including the
integer inequality and list aggregate for ordered-pair
counting, all translated finite intersections, degree-three
feature count and near-kernel values, squared Gram bound,
reciprocal identity after clearing a denominator, strict
rational comparison and upper read count. The real spectral
and Parseval/minimal norm reduction and the tree extension
are written proofs, not end-to-end Lean. No native code,
recording, model, hardware, timing/energy measurement or push.
