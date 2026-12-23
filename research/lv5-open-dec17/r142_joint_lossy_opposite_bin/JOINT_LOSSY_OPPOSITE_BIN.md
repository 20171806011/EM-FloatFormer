# R142｜共用封存可以同时优于分别压缩：XOR 索引与一份侧信息校验
## Fixed-mode task and baseline
Let A_i,B_i be independent fair bits, H_i iid context and known crossover
p_h. After the block is sealed one mode is named: mode A asks for all A
and gets only U_B=B xor noise, mode B asks for all B and gets only U_A.
The requested mode does not depend on realized payload; decoder has its
actual context H and paid opposite tickets, not both streams' tickets.
The law P_H,p_h is declared in advance and the encoder need not know the
realized contexts. Mean Hamming error per root is scored in each mode
(not probability no bit is wrong). Rate is fixed common archive bits per
root. Physical cost of opposite tickets, ADC, clock, lookup, transient
state and installation are separate. The numeric R140 law here is two
equally likely contexts p=1/16,3/8, held independent of both payloads.
No capture or physical phase model is being tested.

By a **separable archive** we mean two stored messages M_A=f(A^n) and
M_B=g(B^n), or their H-conditionally independent equivalents if known H is
also supplied to both, with total fixed bit budget. Independent shared
randomness may choose the code and is conditioned on in its evaluation.
One receiver's opposite ticket and the other stored message provide no
new information about its target conditional on own message and H.
Binary entropy/Fano per coordinate and Jensen therefore require
    R_sep(D) ≥ 2(1−h₂(D)), 0≤D≤1/2.
Separate ordinary binary rate-distortion codes asymptotically attain this
without using tickets. The following pairs those **quantizer indexes**
jointly; it is not a claim about independently transmitted data with
arbitrary joint network transforms already allowed.

## Joint coding upper: one index XOR, one shared opposite bin
For two numbers p,d write p⋆d=p(1−d)+(1−p)d. A common archive with both
errors ≤D is asymptotically achievable up to arbitrarily small slack in
    R_joint(D) ≤ 1 + E_H h₂(p_H⋆D) − 2h₂(D).
This is an upper bound; it is not asserted to be the rate-distortion
function. The R141 crossed entropy lower is
    R_joint(D) ≥ 1 + E_H h₂(p_H) − 2h₂(D),
along with the individual lower 1−h₂(D) and zero, not equal to the upper
generally. The difference in the displayed crossed bounds is exactly the
entropy increment induced by the quantizer's test noise. At D=0 they
agree with the classical lossless complementary rate; at all p_h=1/2
they agree with separation.

**Construction and proof.** Fix test distortion d and margins r>1−h₂(d)
and s>r−I(C;U,H), where C=X xor Q_d for the BSC(d) test quantizer and
U=X xor N_H. C is fair and independent of H, and
I(C;U,H)=1−E h₂(p_H⋆d). Draw one installed iid uniform binary codebook
{c_j} with L=ceil(nr)-bit indices. Apply the same codebook to A and B;
choose a jointly typical codeword with the input (or fixed fallback).
The covering estimate gives failure probability tending to zero: for
typical X, probability per codeword of the permitted joint types is
2^{−n(1−h₂(d)+o(1))}, and independent candidates exponentiate the no-hit
probability. Use any documented fixed typicality tolerance tending to zero
slowly enough. For each selected typical pair (X,c_j), the actual
late U,H are generated independently across roots conditional on X;
conditional concentration of each finite joint type gives typical
(c_j,U,H) with probability tending to one. Selection was made without
the actual U,H at the encoder, so no decoder-side context leaked early.

Let h be one fixed binary linear hash of index strings to J=ceil(ns)
bits, drawn independently of codebook and source. Store
    j_A xor j_B,  h(j_B).
Mode A uses its U_B,H to resolve the **opposite** index j_B from its hash
and the list of codewords jointly typical with (U_B,H). It then xors to
obtain j_A and outputs that codeword as the requested bits. Mode B computes
h(j_A)=h(j_B) xor h(j_A xor j_B), then resolves j_A with only U_A,H
and obtains its own j_B. The underlying nearest/typical quantizers are
separate, but the archive is joint. Duplicated codewords can be treated as
distinct indexes; hash collision proof still applies.

For a typical side vector the expected size of its codebook list is at
most 2^{L−n(I(C;U,H)−o(1))}, because the codebook is drawn independently
of the source and its side vector. Union bound against **all** other list
indexes, including dependence of the chosen index on the codebook:
conditional on codebook and data, every other distinct index collides with
probability 2^−J under the independent universal linear hash. So the
joint failure probability for either receiver tends to zero; fix a codebook
and hash for which the sum of both failures and distortions meets the
slack. One can use, more strongly, independent covering and packing error
bounds for both streams and a union bound; on both successful typical
paths distortion is at most d+tolerance; unsuccessful output costs at most 1.
With r and s arbitrarily close to their thresholds and d approaching D
from below this proves the bound. No certificate or decoder-two side
trajectory is pooled at evaluation. This adapts standard
[Wyner–Ziv decoder-side binning](https://doi.org/10.1109/TIT.1976.1055508) and
[complementary delivery](https://arxiv.org/abs/0802.1567); closer background
includes their explicit lossy complementary-delivery constructions. The
claim here is the declared opposite noisy/contextual ticket bound and the
finite resource comparison, not a new general complementary-delivery theorem.

### Strict R140 benchmark, not a weak baseline
At D=.08, exact entropy estimates certify R_joint upper .961744286…
whereas **every** separable archive needs at least 1.195641620….
To get a fixed finite block with hard R≤1 and actual risk ≤.08, use test
d=.078=39/500. Its index and hash thresholds are .604907439… and
.368474300…. Set L=ceil(.61n), J=ceil(.38n); for n≥200 archive length
L+J≤n. At sufficiently large finite n the covering, type and packing
failure plus distortion tolerance fits .002. This improves the R141
rate-one upper while preserving its refutation of applying single-root
bounds to blocks; it does not prove an early/late rate separation.

Stage at the declared end of each n-root block: one implementation buffers
2n raw bits, searches the fixed codebook, seals (XOR,hash) and releases the
raw buffer. Side decoder needs its n opposite symbols and context bits,
stores the archive and index/hash workspace, scans installed candidates
and releases its result. A frozen encoder/decoder codebook costs
n·2^L bits plus indexing; brute scan uses O(n·2^L) type work, or more if
applying a fresh hash for every candidate. Each device can use a fixed
Toeplitz binary universal hash (L+J−1 installed parameter bits), with
naive O(LJ) bit operations per query. For a nonzero vector, impose hash
output constraints in order with an extreme nonzero coefficient as pivot
on a new diagonal parameter each step; all J outputs are uniform. No claim
of a small, installed efficient random code follows from achievability.
Once a finite block design with desired slack is fixed, independent blocks
can be processed without revisiting prior raw data; hard per-record eviction
without that buffer is a different problem.

## Algebraic inner encoder plus finite outer certificate
This second construction eliminates the exponential quantizer table, though
the outer decoder is still expensive. Ignore H entirely, giving iid BSC
p=7/32 on the actual opposite tickets. In each inner block of 15 bits,
use the binary Hamming check with the 15 nonzero four-bit columns. Subtract
the one-coordinate syndrome representative; obtain a Hamming(15,11)
codeword. Quantizer index is its 11 information coordinates (any fixed
systematic labeling of the linear code). This scanner needs one 15-bit
register and four-bit syndrome; no lossy random codebook. The raw source is
uniform, syndrome uniform, distortion exactly (15/16)/15=1/16.

Write I=C(B) for the inner quantized codeword. Given observed U=u, raw
B=u+E, where E is iid BSC(7/32) independent of U. Decompose any u as a
codeword plus its unit syndrome representative. Translating by that codeword
translates the quantizer result bijectively; hence only the 16 syndromes
matter to H(I|U). Directly enumerate all 2^15 error vectors for each
syndrome with probabilities 7^w·25^(15−w)/32^15. The independent exact
integer audit and rational logarithm bounds certify
    H(I|U) = 8.257318449… < 8.26 bits per inner block.
Symmetry of its nonzero syndrome histograms can be proved by GL(4,2)
permuting the parity columns, and is verified separately.

We provide a finite *existence certificate for an installed hash*, not a run
of the large outer code. Use g=300,000 independent inner blocks
(n=4,500,000 source roots) and pack both lists of 11g-bit indexes.
Archive their xor and a single Toeplitz hash of the opposite indexes of
J=17g/2 bits. Hard storage rate exactly (11+8.5)/15=1.30. At decoder for a
given side tape, list only inner-index sequences with posterior mass
≥2^(−8.38g); it has ≤2^(8.38g) entries. True posterior surprise per inner
block lies in [0,−15log₂(7/32)] ⊂ [0,34]: any codeword has a preimage of
at least that Bernoulli error mass. Uniform tail bound (Hoeffding) is
    Pr[true index outside list] ≤ exp(−2g(.12)²/34²) < exp(−7) < .001.
Hash collision bound per receiver ≤2^(−.12g) < .0001. Conditioning on its
chosen true list index is legitimate because hash is drawn independently.
Averaging sum of both failures over a universal Toeplitz seed fixes a
deterministic seed with sum <.0022, so each mode has mean Hamming distortion
≤1/16+.0022=.0647<.065. Thus this **specific finite block assembly** has a
provable seed choice and exact archive length, at .065 error. All separable
archives at that distortion need ≥1.306037424…, including unrestricted
separate block quantizers. No measured tail error or production seed is
claimed. The replay certifies the finite entropy table and inequalities,
not the large outer decoder's empirical behavior.

Accounting: the parity rule and Hamming placement are compact; Toeplitz
installation needs 11g+J−1=5,849,999 seed bits and hashes may take quadratic
work naively. The encoder may stream each inner quantizer, maintain xor
and J syndrome accumulators, then persist only the archive; the late decoder
may buffer all side and index strings and enumerate up to 2^(11g) candidates
(or generate a conditional list with an explicit stack). Conditional
probability tables have 16 syndrome cases × 2048 codewords (many repeated
entries); exact integer table denominators are 32^15. None of these working,
time or installed costs is treated as free by the comparison; we did not
find an efficient same-rate outer implementation. The point of the
certificate is a non-pooled, finite, fixed-mode archive architecture that
outperforms separation, not a practical runtime promise or physical gain.
