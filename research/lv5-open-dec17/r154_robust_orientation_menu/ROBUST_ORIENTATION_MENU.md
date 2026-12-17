# R154｜同样是二维的未知极性，付一次真值还有多大用？
## Orientation changes after seal, not free metadata
An arbitrary binary source X∈F₂^m is irreversibly sealed into one fixed
archive M of B bits before the late case is known. A case W announces an
allowed mask subspace, not the realized z∈W. Its observable signed packet
is Y=X xor z, all m ordinary signed reads paid. After seeing W,Y,M,
a decoder may purchase at most K exact labels of selected coordinates
X_i, each one bit on the same matched source root. This is a separate
trusted read channel, not scorer-only truth, repeated ordinary response,
payload reaccess at the encoder, or a free certificate.
Want every X exactly for each legal W,z. Masks are allowed as a declared
support set, not a distribution fitted from observed output. Fixed archive
shared across W: neither archive code changes late nor is the actual
mask smuggled in the case ID. For comparison a timing-restricted auditor
must choose its coordinate from W,M before Y, not by reading Y and using
unlogged feedback. Plain source outside the licensed answers is unavailable.
All bits are abstract, not measured resource cost.

## General criterion and the role of nonlinearity
For any fixed linear sketch M=HX, compatible source vectors after W,Y
are an affine coset of W∩ker H. Thus a sharp necessary and sufficient
condition for exact K-label recovery with that sketch is
    dim(W∩ker H) ≤ K    for every case W.
Adaptive replies give at most 2^K labels, so a larger residual subspace
cannot be ruled out. For sufficiency, choose independent coordinate
functionals on this subspace (pivot coordinates); their locations depend
only on W,H, not on Y or the trusted outcomes. Solve its resulting
affine equations. Linear sketches therefore do not need value-dependent
audit addressing in this exact contract. Exponentially many catalogue
cases still pose a separate design problem; this criterion does not
price finding an optimal shared H for an arbitrary succinct menu.

For a nonlinear archive and K=1, exact iff **every** label cell S meets
every translate Y+W in at most two points. With one binary reply three
points cannot all be separated. With two distinct possibilities, some
coordinate differs, and the controller may query that coordinate after
seeing Y and W. At K=0 this is an ordinary coloring of confusable pairs;
at K=1 it is coloring forbidden **triples** whose affine span is within
a legal plane, not merely the maximum of separately optimized ranks.
If two candidates remain, emit only their agreed coordinates until the
paid answer or abstain; revision of the other coordinates is legitimate
after that evidence and does not make the earlier guessed output
guaranteed. There is no hidden prior truth in a decision tree. All finite
zero-error guarantees remain under stochastic archives by fixing
independent seeds outside the finite union of failure events.

## A complete rank-two trade with a nonlinear advantage 
Set m=2^r−1 with r≥3. Legal cases are **all 2D subspaces W containing at
least one vector of Hamming weight ≥3**. This models one menu of lawfully
announced correlated binary orientations. The claim is about that menu,
not every physical phase law or every partition of signal bins.

| Hard cap K matched labels | Arbitrary archive bits, audit addressed after Y | Linear archive bits |
|---|---:|---:|
| 0 | m | m |
| 1 | m−r | m−2 |
| 2 | 0 | 0 |

Here the archive is always created BEFORE Y; “audit addressed after Y” in the
column only refers to paid audit addresses. At K=0 every nonzero difference
belongs to some legal W (adjoin an independent high-weight vector, or
if already high-weight, any independent vector). Hence every same-label
distinct pair can yield identical Y. At K=2, buy two pivot coordinate
labels for W and recover all from Y; no archive.

At K=1, if a cell has ≥3 points including a pair at Hamming distance≥3,
adjoin any third point. The three span an affine 2-plane containing that
difference and hence a legal Y+W: impossible. Conversely any cell of size
at most two or diameter at most two obeys the criterion; differences
of any three points in such a cell all have weight≤2, so their 2D span
contains no high-weight vector. In the binary cube any diameter-two cell
has at most m+1 points (proved below), and the perfect Hamming(2^r−1,m−r)
radius-one partition has exactly 2^m/(m+1) cells of that size. Thus B=m−r.
Construct it by computing the Hamming syndrome using all nonzero r-bit
columns; flip the named syndrome coordinate or none for zero. Index
the center codeword. Decoder forms the four vectors Y+W and keeps those
where the same computation returns the archived center, then if two
remain pays to resolve their differing bit. No free witness; one
postseal paid address at most. A small candidate table and the known
basis suffice, rather than storing an exponential case list.

**Diameter bound and equality.** Translate a diameter-two cell to contain 0.
Its other points are singletons or weight-two vectors, viewed as edges
on coordinates. Any two such edges intersect. A family of at least
two pairwise intersecting edges is a star or a triangle: an edge missing
the common vertex of two edges must join their other endpoints and then
forbids any fourth distinct edge. Every singleton must lie in each edge.
Thus at most m+1 points, and for m≥7 equality requires a full radius-one
ball: all possible singletons with no edges, or a full star and the
singleton at its center. The latter is centered at that singleton before
translation. Cases of one edge or triangle are strictly smaller.

**Linear lower.** With K=1 and kernel dimension≥2, a high-weight kernel
vector and any independent vector in the kernel would span a legal W
with residual dimension two, violating the linear criterion. Hence in
dimension≥2 all nonzero kernel vectors have weight≤2. If its dimension
d were ≥3, let s be number of active coordinates. Uniform kernel vectors
have mean Hamming weight s/2≤2(1−2^−d)<2, so s≤3 and d≤s.
Then d=s=3 implies a vector with all three active bits one, contradiction.
Dimension 2 works by leaving only two raw positions unstored: residual
coordinate plane contains no qualifying W, so at most one residual bit
remains. Width m−2; its paid pivot chosen using W,H alone.

## Exact audit-timing gap at m=7
At m=7, K=1, the 4-bit nonlinear optimum forces every nonempty cell to be
a full radius-one ball: at most 16 labels cover 128 points and no cell
has more than eight. Translate any one ball to center zero. Fix a single
case W generated by u=e1+e2 and v=e3+e4. It is legal because u+v has
weight four. Two possible received cosets of this same W intersect that
same cell as follows:
    (e1+W) ∩ ball = {e1,e2}, differing only at {1,2};
    (e3+W) ∩ ball = {e3,e4}, differing only at {3,4}.
Translation returns the statement to its original center. Hence no
one coordinate fixed before Y (even given this W and the archive cell)
can succeed for both cases. After Y it is clear which set has to be
resolved. Thus fixed-before-Y single-audit width≥5; the above linear
K1 scheme attains 5, even with audit choice based on W alone.
This is a genuine effect of allowable postseal measurement adaptation,
while every source, mode, ordinary-read budget and archive deadline is
unchanged. Unlimited extra unrecorded labels are not invoked.

**Equal-rank control.** If instead W ranges only over all coordinate
2-planes span(e_i,e_j), K=1 exact archive is just **one** parity of all
m bits. The ordinary responses give every unmasked position. Buy one of
the two exact signs, infer the other from parity. Zero archive cannot
distinguish a four-point cell with one binary answer. A genuinely
calibrated dimension-two quota therefore says little about common
memory without knowing how the support menus overlap across cases.
Changing whether the allowed case menu was known at seal is distinct
from prematurely revealing the chosen case; a cheap upper per mode
does not combine into a universal code.

## Evidence, costs and what is not transferred
One concrete decoder needs Y plus a two-vector basis (at most 2m
explicit bits, or a separately charged agreed index), the Hamming label,
up to four candidate words, and a rank/check/selection program.
A paid query may require ceil(log₂ m) address bits; the label responder
must be same root/provenance and furnish X_i rather than another
silently offset observation. Basis calculation, installed Hamming
labeling, holding candidate state, and latency until W,Y arrive
are separate from B. No native learning, real signal, physical phase,
hardware energy or external actions were evaluated. This finite support
proof does not turn a calibrated correlation matrix or one successful
reference into a guaranteed exact mask catalogue. For arbitrary
approximately correct labels, a single queried coordinate no longer
guarantees separation, requiring a new error criterion and qualification.

Replay `python3 audit.py | cmp - audit.json`. It checks all small legal
planes, affine received cosets relative to a canonical Hamming cell, all
3D kernels at m=7, and the tied query-address counterexample against
every translated ball, independently of any physical data.
