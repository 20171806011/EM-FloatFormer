# Old forecasts, fresh innovations, and the minimum shared cache

A new measurement may carry a predictable component and a real innovation
at the same time. In a grouped coherent-sign model, the predictable part
can be moved into the old computation **without** turning the remaining
physical innovation into something virtual. For a stated family of late
parities, an exact theorem gives both the indispensable number of fresh
measurements and the minimum old cache, even against arbitrary nonlinear
encoders and adaptive reading. The shared cache depends on **which sets
of oscillator groups a future question can touch**, not just the number
of new signs it asks about.

## 1. One observation and one virtual forecast are different resources

Let \(X\in\mathbb F_2^n\) be a buffer of calibrated older binary coherent
signs in \(g\) nonempty groups \(B_i\), with \(n_i=|B_i|\).
Absolute signs are meaningful by the model's common reference; treating
them as gauge nuisance would define another task. Physically a group
can undergo a common half-turn between an older and a newer phase epoch.
Let \(w_i\) be the indicator of group \(B_i\) and
\(W=\operatorname{span}\{w_i\}\). Arithmetic below is in \(\mathbb F_2\);
a physical sign is \((-1)^x\).

A known old-record computation \(F\) supplies the *virtual baseline*.
One concrete mechanism is an old-dependent prediction \(c_i(X)\) of the
next group rotation, with \(c(X+w)=c(X)\) for all \(w\in W\), for instance
a deterministic rule of old within-group contrasts. Set
\[
  F(X)=X+\sum_i c_i(X)w_i,\qquad
  Y=F(X)+\sum_i Z_i w_i .
\]
The true rotation vector relative to \(X\) is \(c(X)+Z\), which can be
strongly correlated with \(X\); \(Z_i\) is the unresolved fresh part.
The invariance of \(c\) makes \(F\) an involution, because the second
application cancels the same predicted rotation. More generally an
arbitrary known bijective virtual map is allowed. Thus the phase bits
\(x=F(X)\), known to the old encoder, still range over a full cube.
For the exact-read theorem we assume **full conditional support**
\(Z\in\mathbb F_2^g\) for every supported \(X\). \(Z\) need not be uniform
or independent of \(X\) for the zero-error result. If its law is
highly biased towards zero with all possibilities still present,
old forecast accuracy alone does not reduce this exact support.
A noninvertible forecast or support restrictions that rule out
some innovations can change the answer.

The encoder sees the complete old \(X\), writes one fixed-width old
label and loses raw access. Neither the later query nor \(Z\) is given
before the lock. A fresh read observes the exact **current** bit \(Y_j\)
at one chosen physical mode. A computational replay of an old value
has no fresh report; neither timestamps, actions nor other message
fields carry an uncounted current-state signal. No mixed-parity pilot
or live aggregation across group signs is free. No additional
measurement noise is assumed; this is the physical-innovation limit
even starting with perfect measurement.

Fix a nonempty family \(\mathcal S\) of nonempty subsets of group IDs.
The query \(q\in\mathbb F_2^n\) is late and requests \(q\cdot Y\). Its
**odd-group signature** is \(S(q)=\{i:q\cdot w_i=1\}\).
**Every** parity of every signature \(S\in\mathcal S\) can be asked,
including arbitrary even-parity factors from any other group.
For the query \(q\), allow **at most \(|S(q)|\) new coordinate reads**,
with choices permitted to depend on the old label, q and earlier reports.
The decoder may do unrestricted computation. Each query is evaluated
from a clone of the same old cache, not by obtaining extra measurements
in previous calls of the same epoch. A binary query can also stand for
two distinct output signs with disjoint numerical tolerance intervals.

## 2. Exact formula with changing query signatures

For \(t\ge0\), try choosing nonempty sets \(C_i\subseteq\mathbb F_2^t\),
\(|C_i|\le n_i\). They are compile-time pilot labels, not new data.
Require for every \(S\in\mathcal S\)
\[
                       \sum_{i\in S} C_i=\mathbb F_2^t
\]
(Minkowski sum, one option from each touched group). Let \(t_\ast\)
be the largest possible t. The choice \(t=0\) always works.
Then the exact old label count and bit budget are
\[
   C_{\rm old}=2^{n-g-t_\ast},\qquad b_{\rm old}=n-g-t_\ast .
\]
This counts only persistent old bits. The public tables, all decoder
computation and the physical read cost are separate.

**Indispensable fresh reads.** Fix any old state and follow a feasible
execution that does not read a particular touched group \(i\in S(q)\).
Flipping \(Z_i\) alone leaves every delivered report and choice unchanged,
but reverses the answer. Thus a correct execution reads a mode in every
touched group; with the stated budget it reads them **exactly once each
and nowhere else**. Fewer total reads are impossible even if the decoder
is given all of \(X\). For an exact randomized decoder on these finite
inputs one can fix a tape correct simultaneously for all supported
inputs and queries; no fresh information is obtained through that tape.

**Same actions on the all-zero path, even adaptively.** In one nonempty
old cache cell, run the decoder on any possible old state while
forcing each successive report to zero by choosing its touched group's
residual accordingly. A valid prefix cannot stop early, repeat a
group or use an untouched group, since some admissible completion of
that prefix would then have no chance to visit every touched group
within its budget. Therefore the zero-forcing extension exists at
every step. The selected addresses on the complete zero path depend
only on this cell, q, and the fixed zero reports. They are all in
distinct touched groups; for **every** other x in the cell, the same
zero transcript is possible by taking each selected \(Z_i=x_{p_i}\).
Full conditional support makes that legal even when the true physical
rotation \(c(X)+Z\) is highly correlated with the old record. One cannot
first restrict the cell to old states that usually generate zero.
If a response includes an independent calibration hint about \(Z\),
this is a different observation budget.

**Arbitrary codec converse.** For a cache cell \(E\) of virtual
baseline states, let \(D\) be the linear span of differences \(x+x'\)
of pairs from \(E\). Set \(R=W^\perp\), the masks with even parity
in every group. On the zero path, the answer for \(x\in E\) is
\((q+\sum_{i\in S}e_{p_i})\cdot x\), so its functional must
annihilate \(D\) (be constant on the whole cell).
Here \(e_j\) is a coordinate mask. Fix a public representative mode
\(b_i\in B_i\). For signature S, all variations
\(q+\sum_{i\in S}e_{b_i}\) range over R, by the full query-family
premise. Restricting R to D gives a vector space of functionals
of dimension
\[
     t=\dim D-\dim(D\cap W).
\]
Indeed its kernel is \(R\cap D^\perp=(D+W)^\perp\).
Choose coordinates in this image; let \(C_i\) be the restrictions of
\(\{e_j+e_{b_i}:j\in B_i\}\). The zero-path condition says every
element in that image is a sum of one option in each touched group.
Thus \(t\le t_\ast\) and \(\dim D\le g+t_\ast\). A cell is contained
in a translate of D, giving the count lower bound for any partition,
not merely a bound on linear cache codes or preselected pilots.

**Construction.** Start from any feasible \(\{C_i\}\) in dimension t.
Assign its labels to the \(n_i\) actual modes in group i (repeat labels
if needed). Write \(c_j\in C_i\) for the label on mode j, unrelated
to the rotation predictor \(c(X)\) above. Use the subspace D of words
\[
       d_j=u_i+\langle v,c_j\rangle,\qquad
       (u,v)\in\mathbb F_2^g\times\mathbb F_2^t,\quad j\in B_i .
\]
D contains W and has dimension \(g+t\). If \(d=0\), \(v\)
annihilates every within-group label difference; differences span
\(\mathbb F_2^t\) because the sumset of any one eligible S is
the whole space (subtract any fixed base sum to construct all differences).
So \(v=0\), and then \(u=0\). Retain the coset of D containing x.
Choose a public representative \(m\) of that coset. For a query q,
choose one mode \(p_i\) per touched group whose labels sum to
\(\sum_{j:q_j=1}c_j\); the sumset property ensures these modes exist.
Then \(q+\sum_{i\in S}e_{p_i}\) annihilates D, so its dot product
with x can be computed from m. XOR that correction with the
**genuinely acquired** \(Y_{p_i}\) bits. This gives \(q\cdot Y\).
The matching decoder never needs adaptive selection. Thus adaptive
choices cannot improve the exact old state count under this minimal
physical budget, rather than being banned by design.

## 3. Sharp scalable cases, including a nonlinear obstruction

A general bound is \(2^{t_\ast}\le\min_{S\in\mathcal S}\prod_{i\in S}n_i\).
It can fail to be sharp because all eligible sets share the **same**
table and cache.

Suppose all \(n_i=2^k=m\), and every size-h subset is eligible,
\(1\le h\le g\). At \(g\le m\), choose g distinct field points \(a_i\)
in \(\mathbb F_m\); use \(C_i=\{u(1,a_i,\ldots,a_i^{h-1}):u\in
\mathbb F_m\}\subseteq\mathbb F_m^h\cong\mathbb F_2^{hk}\).
Any h selected columns are a Vandermonde basis, so \(t_\ast=hk\).
For h=1 the same set works even for arbitrary g.
For h=2 also admit \(g=m+1\) by adding the vertical line.

For h=2 and \(g\ge 2\), when \(t=2k\) **any** two block sets must
have exactly m elements and every one of their m² sums is unique.
If a nonzero difference occurs within both \(C_i\) and \(C_j\),
exchanging the corresponding endpoints creates a sum collision.
Each within-set nonzero difference set has at least \(m-1\)
elements by translating the m−1 other points by a chosen basepoint.
These sets are pairwise disjoint in a space of \(m^2-1\)
nonzero elements, giving \(g(m-1)\le m^2-1\).
Thus for \(k\ge1\) one can reach \(t=2k\) **iff \(g\le m+1\)**
for the all-pairs family, even if pilot sets are nonlinear.

For two modes per group (\(k=1\)), this gives \(t_\ast=2\) for
\(2\le g\le3\), and \(t_\ast=1\) for \(g\ge4\): use all of
\(\mathbb F_2\) in every block for the latter.
For **four** modes per group (\(k=2\)) an exact answer holds
at every g:
\[
t_\ast=\begin{cases}
4 & 2\le g\le5,\\
3 & 6\le g\le14,\\
2 & g\ge15 .
\end{cases}
\]
At t=3, pad any smaller pilot set to four elements without losing
coverage. Two half-sets A,B of \(\mathbb F_2^3\) fail to cover all
sums iff \(B\) has a translate disjoint from A, i.e. equal to its
complement. Every half-set here translates to its own complement:
an affine plane does, and a nonplane can be translated to
\(\{0,a,b,c\}\) with independent \(a,b,c\), whose translate
by \(a+b+c\) is the complement. Hence distinct translation
classes are compatible, and groups of the same class are not.
There are seven plane translation classes and seven nonplane
classes: the 14 affine planes come in pairs, and the other 56
half-sets have orbits of size 8. A nonplane stabilized by a
nonzero translation would consist of two cosets of a line,
which in this four-element binary case is an affine plane.
Therefore exactly 14 groups are possible at t=3. At t=2
put \(\mathbb F_2^2\) in every group. This proves all three regimes.
For \(k=2,g=6\) the exact shared budget is **15 old bits + two
fresh bits per query**; for \(g=15\) it is **43 old bits + two fresh
bits**. The level \(t_\ast=2k\) volume count alone would understate
the former old budget. We have not classified every larger k,
higher h or general allowed set system beyond the exact sumset
criterion and the matched regimes stated here.

**Why the query family matters even at a fixed one-read budget.**
Suppose the eligible signatures are single groups. With all permitted
cross-group even factors, the theorem gives
\(n-g-\min_i\lfloor\log_2 n_i\rfloor\) old bits: each \(C_i\)
must cover the full ambient label space individually. If queries
instead ask only odd parities *supported in the selected group*,
the exact old budget is
\(\sum_i(n_i-1-\lfloor\log_2 n_i\rfloor)\).
In the latter rule, project each old cache cell onto every group.
Every projected cell must be feasible for the one-group problem
(the group report and answer ignore all other modes for a fixed old
label). Its size is at most \(2^{1+\lfloor\log_2 n_i\rfloor}\);
the full cell injects into the product of its projections. The
product of separately attained coset codes meets the lower bound.
For six groups of four modes this is six versus 16 old bits,
with **one** true measurement in both protocols. This compares
explicitly different future tasks, not two encoders solving
different tests but reported as the same benchmark.

## 4. When computation really does replace observations

- **Stable questions.** When \(q\in W^\perp\), \(q\cdot Y=q\cdot x\)
  without reading \(Z\); the old cache must still retain the proper
  virtual information. To support every stable parity **with no reads**,
  the exact old budget is \(n-g\) bits (encode x modulo W).
  If those stable questions are added to the innovative family,
  the shared old optimum rises to \(n-g\), with still exactly one
  read per touched group for innovative questions. In the converse
  every stable no-read question must be constant across each cell,
  forcing \(D\subseteq W\); the old quotient code plus one mode
  per touched group attains it. Evidence needed in one query
  family must not be silently ignored when we claim a memory gain
  for another.
- **Deterministic next state.** If there is no residual \(Z\), the
  forecast really is a replacement for *every* physical read of
  this modeled next state. Supporting the entire family
  \(\mathcal S\) virtually requires exactly
  \(n-g+\operatorname{rank}\{\mathbf1_S:S\in\mathcal S\}\) old
  bits. The linear span of all queried masks contains R
  (differences within one complete signature), and its quotient by
  R has exactly that signature rank; distinct functional signatures
  on the full cube cannot share a cache state. For all pairs of g
  groups that number is \(n-1\), since all pair signatures span
  the even subspace of \(\mathbb F_2^g\).
- **Strongly predictable but stochastic next state.** For the optional
  prior in which conditional on the entire old X the residual
  group flips are independent Bernoulli(p), \(0<p\le1/2\), the exact
  best error with **no fresh/source side information** and **full old
  knowledge** on a size-h innovative query is
  \[
     \Pr[\text{odd number of unresolved flips}]
        =\tfrac12[1-(1-2p)^h].
  \]
  After conditioning on X and q, the answer is a known baseline
  parity plus the independent residual parity. Its one-probability
  is at most one half, so the virtual baseline is Bayes-optimal
  and the risk is the same for each fixed X; random computation
  cannot do better. This is a sharp no-read floor, not a complete
  rate-distortion law for compressed, approximate caches or a
  model of correlated residual draws. Zero-error innovation
  indispensability persists however small positive p is.
  At p=0 the full-support lower bounds no longer apply.

For a discriminating blind benchmark, vary the innovation support or
replace a supposedly fresh input by a precisely generated old-forecast
replay while preserving public calibration tags, counts, measurement
attempt logs and the query budget that can legally match. In the
uniform-old, independent-residual specialization, both the entire
forecast vector and the entire true current vector are uniform, so
even matching their full unlabeled marginals cannot detect the replay. Keep authenticated
physical lineage separate from computed predictions. Compare at least
old-only virtual, exact measured regimes, and one held group with missing
innovation coverage. Score within-group contrasts separately from
question-specific new sign combinations. A known extra feed supplying
a fresh common residual, or a direct requested parity pilot, is a new
physical channel and must be charged, not taken as a computational win.

## 5. Reconciliation and verification

- [Common-noise parity](https://github.com/20171806011/EM-FloatFormer/blob/8c664c8e722dbf61bfaf5ffb9220c0f2245fb0f5/research/dec08_common_noise_parity/README.md)
  asks about the **old** XOR under noisy rereads of the old state;
  it can cancel a shared corruption via an even contrast. Here
  the physical next state is the target; a touched group's true
  odd innovation cannot be cancelled away. The zero-first-branch
  argument is related, but full zero reports here use separately
  real residual group degrees of freedom, and the exact shared
  bound is simultaneous sumset coverage for changing group signatures.
  [Parity read volume](https://github.com/20171806011/EM-FloatFormer/blob/97bcd6dfe0c239fcc3e66b6762957433afa8cba3/research/dec08_parity_read_volume/README.md)
  limits arbitrary old-cell read trees with access to a raw old copy,
  not the partially predictable fresh source here.
- [M8 lineage lifetime](https://github.com/20171806011/EM-FloatFormer/blob/2296b65f1fd2d7d7b90bcad921e129126e7757db/research/m8_lineage_lifetime/README.md)
  audits first failure under possible whole-lineage corruption.
  It cannot tell from an old capture's age whether these same
  phase flips are predictable. This work makes the joint old/new
  support an explicit declared assumption, not a consequence of
  matching timestamps or similar proxy trajectories.
- [Address vs. content](https://github.com/20171806011/EM-FloatFormer/commit/7d32de30163de3832a08eee85a1519e5cda7b8a6)
  allows stored indices to recover content when old payload still
  exists externally. Such indexes cannot recreate an unobserved
  new residual, nor does computing a pilot address count as acquiring
  its new bit. The cache here gives a virtual correction, not
  reconstructed old waveforms.
- [A2 continuous noisy-index cache frontier](https://github.com/20171806011/EM-FloatFormer/blob/cf5cc23829f279710d94004e9ec3676197f4dc7b/research/m2_m3_exact_frontier/NO_LOG_PROOF.md)
  concerns continuous affine sensor actions, curvature, Gaussian noise
  and precision asymptotics. This finite GF(2) model does not have those
  continuum assumptions, and neither transfers a rate to the other.

    python3 -B verify.py | cmp - exact-check.txt
    lean --version
    lean --trust=0 -DwarningAsError=true VirtualFresh.lean | cmp - lean-axioms.txt
    sha256sum -c SHA256SUMS

Sixteen Lean 4.19 declarations pass. They check zero-forcing with one
pilot per group, unread-block observation invariance, parity
reconstruction, involutivity, the arbitrary-vector packing collision,
BSC parity weights, and explicit finite GF(4) spread / half-alphabet
translation claims. The general adaptive argument, dimensions,
cache count, Vandermonde proof and continuum-free hardware scope
are written, not formalized end to end. Independent exact replay
covers 458,752 arbitrary-cell/query checks against a fresh-output
adaptive decision oracle, another 67,800 direct checks over every
six-bit subspace, 4,900 half-alphabet pairs, larger field sumsets
and 27 exact virtual-risk formulas. No real RF capture, paid model
or sensing operation was performed.

