# A minimal separation of remembering, reading, and computing

**Result.** In one finite late-query model, a first read saves no fixed-cache
bits even with an unrestricted decoder. With two reads, an affine decoder saves some but cannot
eliminate the cache. With just one multiplication added to the two-read
decoder, no cache is needed. The precise **zero-error** rates in bits per
stored pair as the number of pairs grows are:

| Allowed protocol | Cache bits / pair |
| --- | ---: |
| No reads, any decoder | 1 |
| One read, any decoder | 1 |
| Both coordinate reads, affine output (or affine threshold) | log₂(4/3) ≈ 0.4150 |
| Both coordinate reads, one multiplication and affine terms | 0 |

This is a local XOR obstruction plus a covering argument, not a claim
that XOR, covering bounds, or information versus readout restrictions are
new. It gives a tractable example with an explicit price for the missing
operation. No RF, noise tolerance, energy or hardware claim.

## Model

The state is a word of n ordered binary pairs (x_i,y_i). The encoder sees
the complete state and writes a fixed-length cache **before** seeing i.
The late query asks x_i XOR y_i. The only legal observations are the
individual present bits x_i and y_i of the queried pair, noiseless.
For one read, the choice may depend on cache and query, not on the hidden
state except through the cache. For the two-read comparisons both bits
are delivered as fixed, labeled coordinates; no data-dependent action
identity or stopping flag is available as an extra input. Affine
coefficients can depend arbitrarily on cache and query. An affine
threshold classifies a strict positive score as 1, otherwise 0. Fixed
cache length means ceil(log₂(number of distinct messages)).
Encoder computational cost, temporary memory, and coefficient storage
are not charged here.

The optional lossy constraint allows at most t mistakes **for each
state** across the uniformly revealed query index, where 0 ≤ t ≤ n.
It is not worst-case correctness on each individual query when t>0.

## Single-coordinate rules and lifting

For a fixed message and query, no read gives a constant and is right on
two of the four corners. One read gives one output per row (or column);
each row (or column) contains one 0 and one 1, so at most two corners
are correct. Two affine inputs satisfy
f(0,0)+f(1,1)=f(0,1)+f(1,0), impossible for XOR outputs and also
impossible for the strict positive threshold on the two off-diagonal
corners. Each choice of the one missing corner permits an integer affine
patch matching the other three exactly: for missing 00,01,10,11 use
2−x−y, x−y, y−x, x+y respectively. To threshold them, threshold at 1/2.
Each patch is wrong at its omitted corner. Finally x+y−2xy computes
XOR on all four corners, without requiring cache.

For fixed cache message let s=2 (no read or one read) or s=3 (affine
two reads). At each index enlarge the message's good corner set to size
s. This only reduces the count of mistakes. The number of states
with at most t wrong queries in such a product-shaped template is
exactly

    V_s(n,t) = sum_{j=0}^t binom(n,j) s^(n-j) (4-s)^j.

Thus any code needs at least ceil(4^n / V_s(n,t)) distinct messages.
For an upper bound there is a regular family of such neighborhoods:
for s=3 take all ways to omit one corner per coordinate and the
affine patches above; for s=2 and no read take every constant-output
word, and for s=2 and one read one can also take masks for x and
decode the observed y using the masked x. Every state belongs to the
same fraction p=V_s(n,t)/4^n of the chosen family. At every greedy
step some template covers at least p of the remaining states. Thus
after k steps at most 4^n exp(−pk) states remain, and
ceil((n ln 4+1)/p) messages suffice. The encoder stores any covering
template index; no efficient indexing or lookup claim is made.
This uses the standard [integral/fractional covering argument](https://doi.org/10.1016/0012-365X(75)90058-8).

At t=0, no-read and one-read each need exactly 2^n messages (store
the XORs, or store one bit of each pair and read the other).
For affine two-read protocols the lower/upper bounds give
n log₂(4/3)+O(log n) cache bits.

More generally, for t=floor(nD) and fixed D in [0,1], the
asymptotic bits per pair are the lower-tail binomial exponent

    D_KL(Bernoulli(D) || Bernoulli(1-s/4)),   0 ≤ D < 1-s/4
    0,                                      D ≥ 1-s/4.

Logs are base two. Indeed p=P[Bin(n,1−s/4)≤t]; for D below the
mean, Stirling at the largest term and the at-most n+1 term count
give the exponent. At and above the mean p has at least polynomial
order, so the normalized logarithm vanishes. Thus the cost of a
missing multiplication remains positive even when the decoder may
miss a fixed fraction of late queries, up to 1/4 in this model.
Multiplication still needs zero bits at any allowed distortion.

## Lean and reproducible checks

Run `bash verify.sh` (Lean 4.19.0 and Python 3; set `LEAN=/path/to/lean`).
The script uses `--trust=0 -DwarningAsError=true` and compares exact outputs.
Lean checks the affine square obstruction over integers, the threshold
version, finite one-read cap, four affine patches, product readout,
and exact-case product-size bound as list rectangles. The real-coefficient
extension follows the same written square identity. Multicoordinate
lossy ball counting, global covering, and asymptotic rate are written,
not formalized here. The Python verifies neighborhood sizes and regularity,
exhibits greedy covers through n=4 and enumerates optimal choices
through n=3 within the shown template families. On the affine side
this family suffices by completion to a three-corner template; on the
one-read side the enumeration restricts to one valid construction.
For example two affine queries need three messages at zero error,
not two, despite the volume bound alone giving two.
