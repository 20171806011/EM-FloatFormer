# Three separate things to buy: an old bit, a fresh read, and a decoder

A useful late answer can require an authenticated new direction and
an old correction at the same time. Even all of the new values need
not recover the old correction. In a calibrated finite phase-sign
model, we give the exact division of labor for any trusted affine
coupling. A **fixed linear old cache** has an exact live-read formula
at any read budget. In the important regime where each future query
is allotted only its physically necessary minimum reads, one shared
**linear** old cache is optimal even against arbitrary nonlinear
encoders and adaptive acquisition. Its bit count is a minimum **rank
of jointly chosen corrections**, not a sum of per-task costs.

## 1. Contract, including comparisons and independently checkable inputs

The entire old virtual baseline \(x\in\mathbb F_2^n\) is available only
to the encoder before it writes one old label; \(x\) ranges over the
full cube. The old virtual map can be any already authorized bijective
re-expression of a prior recording. The current state is
\[
                       y=x+a+h,\qquad h\in U ,
\]
where the affine innovation coset \(a+U\) is independently calibrated,
\(U\le\mathbb F_2^n\), and every h is admissible **for every** eligible x.
All observations are matched to the current epoch and calibrated sign
coordinate. \(a\) is any known representative of its coset; only
annihilating parities of \(a\) will matter. No independence of the
innovation probabilities inside the support is assumed; analysis asks
for exact correctness on every admissible pair. Signed coherent
states are represented by binary phases \((-1)^{x_i}\) or
\((-1)^{y_i}\), not the intensity of a signal.

The future question reveals a pair of masks \((p,q)\) and asks
\[
                        T_{p,q}=p\cdot x+q\cdot y.
\]
Thus current-only uses \(p=0\), old-only \(q=0\), and an old-to-new
binary sign change uses \(p=q\). Other comparison semantics do not
automatically correspond to this GF(2) model. One genuine read gives
one coordinate of \(y\); policies can choose addresses from the old
label, public query, previous replies and optional independent coins.
The sensor is **not** permitted to choose a state-dependent address
after seeing hidden \(x\), or return any side channel about it. The
order of addresses is no uncounted report. Cached raw data, virtual
scores and repeated old receipts are not current reads. We take
a clone of the same old label for each late query and exclude
previous queries' fresh responses. The scalar read widths, persistent
old bits and decoder operations are reported separately; the model
does not measure physical latency, energy, or circuitry.

An exact protocol must satisfy every old/innovation state and legal
question. A randomized zero-error protocol on these finite inputs
has a full-measure set of tapes correct for all state/query pairs
at once. We give exact fixed worst-case budgets, not average
stopping costs or a noisy-sensing rate. Full prior old data is
stronger than mere calibration labels, and the two must not
substitute without showing where the target information resides.

## 2. The two tests every candidate request must pass

Let \(\ell\) be the XOR mask of the genuinely obtained coordinates
that the decoder plans to use. There are two independent conditions:

1. **Physical coverage:** \(q+\ell\in U^\perp\). The innovation
   seen by that assigned read mask matches the innovation needed
   by the query. If the assigned mask fails, some permitted h
   invalidates that combiner. If **no** mask supported on the
   requested set meets the condition, a variation of h at fixed x
   leaves every requested coordinate unchanged but flips the answer.
2. **Old correction:** compute \(c\cdot x\) for
   \(c=p+q+\ell\) from the retained old message. An authenticated
   pilot can be physically relevant yet leave this old quantity
   undecodable.

The resulting decoder rule is exactly
\[
  T_{p,q}=\ell\cdot y + (p+q+\ell)\cdot x + (q+\ell)\cdot a . \tag{1}
\]
All additions are XORs. The affine offset is \((q+\ell)\cdot a\),
**not** \((p+q+\ell)\cdot a\) since p applies to the true old
state, not the affine origin of the new one. The final correction
is independent of which representative a is used. If all old
signs were known, the physically necessary minimum is
\[
    r(q)=\min\{\operatorname{wt}(\ell):q+\ell\in U^\perp\}.
\]
For \(q\in U^\perp\) that number is zero; the only minimum mask
is the empty \(\ell=0\), and the old correction is \(p+q\).
A mixed comparison may still need an old bit even when its
fresh read request is empty.

A scorer can independently check these conditions against a
frozen calibrated \(a,U\) and a declared code/readout. Given any
proposed coordinate subset I, to disprove physical sufficiency
one can provide \(d\in U\) with all coordinates on I zero
but \(q\cdot d=1\). A valid minimality certificate must also
exclude any smaller admissible I. Conversely a correction not
in the old information's row space (for a linear codec) has
an old alias witness satisfying the same current transcript.
Physical receipts are checked separately; correctly predicting
the right bit is not proof it was acquired. A solver may use
rank tests or explicit witnesses; the equations give an audit
target, not an assertion that all such computations are cheap.

## 3. Exact arbitrary-budget answer for a fixed linear old cache

Let the old bits encode dot products against a basis of
\(V\le\mathbb F_2^n\), so the old states in a label are
\(x_0+D\) for \(D=V^\perp\). Its exact minimum live count
for query \((p,q)\) is
\[
r_V(p,q)=\min\{\operatorname{wt}(\ell):
       q+\ell\in U^\perp,\ p+q+\ell\in V\},                 \tag{2}
\]
with value \(+\infty\) if no candidate works.
This holds even for adaptive selection and all surplus budgets,
**for this fixed linear old code**. The matching decoder can
preselect the coordinates and apply (1) using only XORs.

**Converse.** For a fixed label, the combined old-variation /
new-innovation state is affine with directions
\((d,h)\in D\times U\). A measured current coordinate is the
linear value \(e_i\cdot(d+h)\) on these directions, plus a
fixed label-dependent offset. The target varies as
\((p+q)\cdot d+q\cdot h\). At any reached tree leaf, if a
direction leaves each read coordinate unchanged then it leaves
the whole adaptive path unchanged, so it must also leave the
target unchanged. By taking the annihilator of the intersection
of measurement kernels, the target functional is in the span
of the read-coordinate functionals on \(D\times U\).
Thus some \(\ell\) supported on that leaf has
\((p+q+\ell)\cdot d=0\) for all d and
\((q+\ell)\cdot h=0\) for all h. This is (2);
a fixed plan from a minimum mask matches it. With several
later queries a linear encoder can be optimized by minimizing
the dimension of V satisfying (2) at the specified caps;
there is no claim of polynomial optimization or optimality
against nonlinear encoders at surplus caps.

Two different limits follow immediately.

- **Current only.** \(r_V(0,q)=d_{\rm Ham}(q,V\cap U^\perp)\).
  For these tasks only, retaining the innovation-annihilating
  subspace \(V\cap U^\perp\) suffices for the same exact live
  profiles. Several individually non-annihilating fields
  might combine to give that common component; one cannot
  drop individual fields indiscriminately. Without any old
  cache, current parities need \(\operatorname{wt}(q)\) reads:
  the current vector still ranges over the full cube since x
  is unrestricted. With full old cache the cost is \(r(q)\).
- **Old contribution can be lost even with all fresh data.**
  Equation (2) is infeasible precisely when
  \(p\notin V+U^\perp\). Equivalently there is
  \(d\in D\cap U\) with \(p\cdot d=1\). The pairs
  \((x,h)\) and \((x+d,h+d)\) then have the same old label
  and the very same entire current y, but opposite answer.
  Thus no read count, arbitrary computation, or annotation
  derived from y can repair that particular missing old fact.

An explicit two-sign example uses \(U=\operatorname{span}\{11\}\),
one unresolved physical group half-turn. Current sign \(y_0\)
needs zero old bits and one true read. The change bit
\(x_0+y_0\) requires one old bit plus one read at its
physical minimum; with zero old bits it is impossible even
to reconstruct from **both** current coordinates. Conversely,
retaining all old x but no true read cannot answer this
change when the half-turn is actually unresolved. A stable
contrast can therefore behave differently from a current
absolute sign or an actual signed change.

## 4. At the physical minimum, arbitrary old cache optimization closes

Let the complete late query family be any fixed published
collection \(\mathcal Q\) of pairs \((p,q)\). Shared here means
one codec **before knowing which pair** will be requested.
For each pair let its cap be **exactly the full-old physical
minimum** \(r(q)\) (the decoder may try fewer on a path, but
must still be exact). Define its finite correction menu
\[
  \mathcal C_{p,q}=\{p+q+\ell:
              q+\ell\in U^\perp,\quad \operatorname{wt}(\ell)=r(q)\}.
\]
The exact number of old bits, even with arbitrary nonlinear
encoding and adaptive reads, is
\[
   b_\ast=\min\dim V\quad \text{such that}\quad
             V\cap\mathcal C_{p,q}\ne\varnothing
                 \ \text{for every }(p,q)\in\mathcal Q .      \tag{3}
\]
Equivalently choose one correction per question and minimize the
rank of their combined set. \(2^{b_\ast}\) old labels are
necessary and sufficient. This allows overlapping tasks to share
old values through linear dependencies, not just literally
identical correction fields. The rank optimization is over a
common V, not one optimized readout state for each query.

**Proof.**

1. **Paths must already be physically independent at this cap.**
   Fix any old x in a nonempty cache cell and a reached leaf.
   Comparing only different h with that same x, the read
   coordinate restrictions on U must span \(q|_U\).
   Thus there are at least \(r(q)\) distinct reads. At the cap
   there are exactly \(r(q)\) and they are linearly independent
   as functions on U: if dependent, a smaller subset would
   span the same \(q|_U\). Also the representation of
   \(q|_U\) uses every read position, or again fewer would
   suffice. These facts apply despite the decoder not knowing x.
2. **Induce a common report path, not a hypothetical impossible one.**
   Fix any x in the cell and start at the empty prefix.
   Suppose its all-zero prefix is feasible. The next action,
   if any, is fixed by the cell label and this prefix; every
   valid completion of this prefix must finish at an independent
   minimal leaf by step 1. Therefore this next restriction is
   independent of the prefix restrictions. Its addition makes
   every set of prefix reports plus the new report feasible by
   solvability of the corresponding linear projection on U, even
   in the presence of the offset \(x+a\). So choose a permissible
   h that induces the extended zero prefix. At length \(r(q)\)
   this constructs a real zero transcript. Its addresses depend
   only on the cache label, query and fixed mask of replies.
   They are independent on U, so for **each** other possible
   x in the same cell the same path is realized by some h;
   this uses full conditional support of the same affine coset.
   For \(r(q)=0\) it simply says the empty transcript is
   already common and the decoder must use the old label.
   Equivalently any one actually reached full report path
   can be replayed in every old state of that cell; the
   decoder has no side input identifying which x was used.
3. **Every cell yields a shared correction subspace.**
   Put \(D=\operatorname{span}\{x+x':x,x'\text{ in the cell}\}\).
   On the common zero path there is a min leader \(\ell\)
   using exactly those observed coordinate positions. The decoder
   outputs the same bit across all old x on that path.
   Equation (1) then forces \((p+q+\ell)\cdot x\) to be constant
   throughout the cell (the affine offset is public and the
   fresh sum is zero). Hence one correction per query lies in
   \(D^\perp\), and by (3) \(\dim D^\perp\ge b_\ast\). The
   entire cell lies in an affine translate of D and has at most
   \(2^{n-b_\ast}\) old states. Counting cells in the full cube
   gives the lower bound, regardless of encoder linearity
   or whether its pilots were chosen adaptively.
4. **Matching code.** Save basis dot products for an attaining V.
   For each query choose a min leader with correction in V,
   measure exactly its genuine current-coordinate support and
   apply (1). The same old fields implement all necessary
   readouts, and this upper bound chooses its reads before
   any reply: adaptive choice is not needed and cannot beat
   its enforced minimum-read lower bound.

This specializes to both earlier geometry stories. A shared old code
with complete odd-block signatures yields the previous sumset
packing expression under independent full group changes. Restricting
the old baseline to be fully stored leaves the affine physical
request/coset formula. Equation (3), in contrast, permits arbitrary
trusted partial coupling and arbitrary **mixed** late query families
at their exact physically minimal live budgets.

## 5. Concrete coupled controls and the surplus boundary

**Coupled staggered requests share an old correction.**
In four coordinates 0,1,2,3, take U generated by masks
\(1011\) and \(1100\) (binary numbers, low bit is coordinate 0).
The coordinate restrictions on U are \(A,A,B,A+B\).
For current queries \(q_1=1100,q_2=1111\), each physical cap is
one live coordinate at position 0 or 1. Their corrections have
the same two-element menu \(\{1101,1110\}\).
Always choosing position 0 uses two independent old corrections.
Instead read position 0 for \(q_1\) and position 1 for \(q_2\), and
keep just parity \(1101\) for both. The exact old optimal budget
is **one bit**, since neither correction is zero. With the
nonzero affine offset \(a=0100\), that correction's known
offset parity is one; omitting it reverses the output.
Adding the physical-zero-read stable contrast \(q=0011\)
raises the exact budget to **two old bits**. The new question
neither buys a genuine observation nor exposes its old contrast
for free.

For a scalable one-read specialization, let \(d=\dim U\),
write \(\rho(q)=q|_U\), and choose a set of nonzero coordinate
signatures S, each with \(m_s=|\{i:\rho(e_i)=s\}|\) actual
pilots. Ask *all* current parities in each admitted signature,
with one true read. Then the exact old count is
\[
          n-d-\min_{s\in S}\lfloor\log_2 m_s\rfloor .
\]
To see the lower bound, take the difference span D of an old
cell. Restrictions to D of \(U^\perp\) have dimension
\(\dim D-\dim(D\cap U)\). Given one s, query variation over
its whole coset means every such functional must be covered
by the \(m_s\) pilot restrictions after subtracting one
reference of that signature. Hence \(\dim D\le d+\min_s
\lfloor\log_2 m_s\rfloor\). For the upper bound, let t be that
minimum log and label the pilots of each admitted signature
with all vectors of \(\mathbb F_2^t\), repeating labels if
needed. Augment U by the t word rows formed by the labels'
coordinates to make D of dimension \(d+t\): any linear
combination of these new rows in U must be constant on a
signature class, so it is zero because its labels run over
the whole t-space. The corresponding coset code works by
subtracting the appropriate one-pilot label. The exact replay
includes three coupled signatures \(A,B,A+B\) with two
pilots each, all 48 admitted masks, and **3 old bits plus
1 real current bit**.

**Surplus caveat.** Equation (3) depends on each cap being the
physical minimum. Allow more reads and the chosen coordinate
restrictions on U can be dependent. Dependent reads can then
reveal information about the old state, and the chosen
zero transcript need not be jointly realizable for all old
states in a cache cell. E.g., the stable two-sign contrast
under the common flip requires one old bit at zero true reads,
but can be answered with zero old bits by taking both true
coordinates. Equation (2) correctly handles this case for
linear old codes. We do **not** conclude that a linear old
codec is always optimal with a surplus budget. Even a simpler
noiseless coordinate-copy model in the
[pinned parity read-volume report](https://github.com/20171806011/EM-FloatFormer/blob/97bcd6dfe0c239fcc3e66b6762957433afa8cba3/research/dec08_parity_read_volume/README.md)
distinguishes its proved linear optimum from a remaining
arbitrary-code gap; this result does not settle that regime.

## 6. Tie the information decision to an authenticated model

What a correct request means here has three fields:
(1) a current coordinate set that spans the needed live
innovation under the independently calibrated state relation,
(2) the old correction the cache can actually compute, and
(3) the signed offset and combining rule for the scorer to
check. If (1) fails, acquiring the missing physical mode or
an independent equivalent probe is appropriate; a new
timestamp or better old reasoning is not. If (2) fails, an
existing physically minimal request may still be unusable
for that cache, and in a mixed comparison even the entire
new state may not help. If both hold, the affine XOR decoder
suffices. This is not a claim that a frozen language host
will actually implement that algorithm or that decoding
latency is zero.

A passive archive may not establish the claimed smaller
U. For the [uniform affine compatible-support analysis](https://github.com/20171806011/EM-FloatFormer/commit/b4ab91f1d77821a84323073a047b529677a03466),
one can apply these formulas to the **largest** trusted
archive-compatible affine support, because it is admissible
and contains all the smaller compatible worlds in that
declared class (the already exposed signs fix its offset).
The request and old rank may then differ from those optimized
for an optimistic unpublished coupling. This step is not
valid for an arbitrary old-dependent, nonaffine support or
if an additional trusted latent-rank constraint rules out
that maximal completion.

The [exact virtual/fresh frontier](https://github.com/20171806011/EM-FloatFormer/commit/526e4c02803fdc08c314d6392fc2e866746b7e51)
takes full independent eligible innovation directions across
physical groups and obtains simultaneous sumset constraints.
The related [common-noise old-parity study](https://github.com/20171806011/EM-FloatFormer/blob/8c664c8e722dbf61bfaf5ffb9220c0f2245fb0f5/research/dec08_common_noise_parity/README.md)
cancels a shared measurement corruption for an old target.
Here trusted affine new state, retained old information and
typed combining rule enter different exact equations. The [minimum-evidence request result](https://github.com/20171806011/EM-FloatFormer/commit/9b8eaccc342f148ecd54a2fa1ed81b4aa285b011)
shows that retaining which legal pilots are needed can itself
cost old memory when the old calibration varies privately.
Here the affine coupling is independently known and fixed,
and the additional old resource is the correction even after
routing is understood. Use the [Q20 blind forward contract](https://github.com/20171806011/EM-FloatFormer/commit/1061a123e3670ab4563b6d61ad201230c6394cb7)
to lock pre-query state, allowable query reveal, real
pilot choice, independent model/provenance and final
correctness separately. None of these finite statements
implies a continuous A2 precision or RF measurement result.

## Reproduce and scope

    python3 -B verify.py | cmp - exact-check.txt
    lean --version
    lean --trust=0 -DwarningAsError=true BudgetSynthesis.lean | cmp - lean-axioms.txt
    sha256sum -c SHA256SUMS

Seventeen Lean 4.19 declarations check parity and affine
offset composition, forced shorter plans when a subset of
reads has a null signature, common report forcing and old
correction equality, the stable case, and the complete
current alias for mixed queries. Finite examples and the
shared correction code are checked. The geometric
annihilator construction, rank counting, constructive
induction of the entire adaptive path, and the information
budget theorems are additionally written proofs, not
fully formalized Lean claims. Independent exact replay
covers 14,336 arbitrary old cell/query comparisons and
2,032 shared query families in dimension three, 71,824
endpoint subspace tests and 71,824 arbitrary-budget linear
cost tests in dimension four, 10,098 affine-offset conditions,
and 16,384 mixed current/old checks including 4,424 even-full-
current impossibilities. No new RF, model, acquisition or
external spend.

