# Q7/Q13: one exact calibration correction does not identify which claims to preserve

**Decision.** A held two-reference receiver can report the *exact* numeric
revision of a total while still being unable to say which earlier
per-view claims should be kept. In a fixed-length detour of the old
reference route, a cache tag and a genuinely new, **historically bound**
lineage read have a sharp exchange law. Such a read is not equivalent to
an arbitrary one-bit question: as the candidate set grows past the detour
length, one read adds only an additive number of resolvable starts. New
measurements that access only the evolved reference values provide no
information about the historical route.

## Physical contract and scope of the claim

Use two separately calibrated coherent reference chains \(R_0,R_1\),
and \(N\) indexed views of stationary known pilot modes. In the old
epoch the two references share the same calibrated phase epoch (they
may be driven from a common master then) and have identical normalized signed frequency
offset \(0\) (or the same known bias after calibration). Their common
offset and civil receiver gain are stable within this acquisition.
The pilot's reported frequency in view \(j\) is its known stationary
value \(f_j\) plus the active reference offset in the registered
convention. One can take all \(f_j\) to be a fixed known calibrated
tone; it requires no hidden old payload storage. The model has no
wrapping phase ambiguity. Old receive outputs, and even the complete
ideal old waveforms, can be identical across the following route worlds.

A qualified control program switched to \(R_1\) for exactly
\(k\in[1,N]\) consecutive old views, from start
\(s\in\{1,\ldots,M\}\), where \(M=N-k+1\). Other views used \(R_0\).
The route program is fixed before freeze, and its independently
certified state is available to the old recorder, which may keep a
label of \(b\) bits. Those are **additional provenance bits**, not a
charge for numerical values identical across histories. If the old
recorder never knew the route and only acquired the identical waveform,
this is not an encoder that can conjure its identity out of the signal.

A new independent reference check establishes that \(R_0\) is unchanged
and \(R_1\)'s offset has become exactly \(\delta\ne0\). This check and the
stationary pilots are common to all comparison arms and are separately
priced. The numeric total of the readings predicted under the same
registered routes shifts by \(k\delta\), exactly, no matter where
the detour was. The prior numerical statements at the **old epoch do
not change**. The claims under revision are stipulated **current
predictions under the original registered view**: keep \(f_j\) on
\(R_0\), replace it by \(f_j+\delta\) on \(R_1\). If the original route
has been lost, these are claims about what would hold *if the old
route were reinstated*, not a claim that current unknown routing has
the same associations. A new correction is not retroactive physical drift.

The extra lawful read, if supported, selects a single old view index
\(j\). A held reference-selector rack (or a persistent qualified physical
latch queried at \(j\)) is still bound to that view's *old* route. A
fresh independently referenced pilot on this path returns offset
\(0\) or \(\delta\), due only to the originally selected reference.
It is a contemporaneous physical measurement of **retained routing
state**, not a fresh acquisition of the historical waveform or a
free table lookup. The old view-to-port registration, actual held
selector state, current independent reference, and lawful pilot access
must all be verified. This is a price model: one registered index,
one scalar, no pooled probes or reading the latch label as metadata.
For an absolute error budget \(\eta\), the interval reports define
an exact membership bit \(\mathbf1_{\{s\le j<s+k\}}\) precisely when
\(|\delta|>2\eta\). This is sharp: at equality or below, the
common midpoint can be returned at every attempted index under
the allowed worst-case errors, so repeated readings cannot
uniformly help. We otherwise take exact reads from this menu.

If no such old binding persists or is readable, the accessible
current-reference-only reports have the same laws for all old
route programs in this model; even perfect or reshuffled measurements
of both current offsets do not identify \(s\). In this arm set the
number of informative scope reads to **zero**. A changed current
selector or reuse of old status is not a site-binding receipt.

## Exact cache/read/blank boundary

Require that no delivered indexed claim be wrong, with at most \(A\)
out of \(N\) indexed claims left uncertified. "Blank" can equivalently
be "scope unknown"; \(A\) limits this count, **not** numerical error.
The total correction is delivered in every arm. The result is a
deterministic, worst-case count with hard cap \(q\) qualified reads,
allowing each next index to depend on previous readouts and the tag.

Define
\[
 g(d)=d+\min(k,d),\quad
 d_A=\min\Bigl(M-1,\begin{cases}
 \lfloor A/2\rfloor,& A\le 2k,\\
 A-k,& A>2k,
 \end{cases}\Bigr),\qquad
 D_0=1+d_A,\quad D_{q+1}=D_q+\min(k,D_q).
\]
The exact feasibility criterion is
\[
                     M\ \le\ 2^b D_q .
\tag{1}
\]
With an arbitrary alphabet, the optimal number of labels is
\(\lceil M/D_q\rceil\). \(D_q\) is a capacity: it may exceed \(M\),
which does not add possible worlds. For \(A=0\) it starts at 1,
doubles until it reaches \(k\), and then each additional read adds
only \(k\). For \(k=1,A=0\), \(D_q=q+1\). The model does not price
a "read" as an arbitrary binary partition of possible histories.

**Terminal certificate.** Suppose the observations leave a nonempty
set \(S\) of starts. Write \(I_s=\{s,\ldots,s+k-1\}\), \(s\in S\).
Exactly the sites outside \(\bigcup I_s\) may be certified
unchanged, and those in \(\bigcap I_s\) may be certified to change
by \(\delta\). The union minus intersection must be blank: each
such coordinate has both a should-keep and a should-revise world
in the same current receipt. Thus even if the numerical update is
known exactly, forcing a complete answer before obtaining scope
can introduce wrong revisions.

For \(m=|S|\), order the starts. The first interval contributes
\(k\) points to the union; each later interval adds at least its
strictly larger right endpoint, so the union has size at least
\(k+m-1\). The intersection has size
\(\max(0,k-(\max S-\min S))\le\max(0,k-m+1)\).
Consequently at least \(g(m-1)\) sites are genuinely disputed.
For consecutive starts both bounds attain equality, including
when the intersection is empty. Inverting \(g(d)\le A\) gives
\(d_A\) above. Thus every terminal set has at most \(D_0\) starts,
and a consecutive interval of that size is legal.

**Lower bound on any tag and adaptive read strategy.** For any candidate
set at a node, no matter how disconnected, a read at window \(j\)
returns YES only for starts in the length-\(k\) interval
\([j-k+1,j]\). Therefore, if \(q+1\) reads are left,
at most \(\min(k,D_q)\) starts can fall in a successful YES subtree,
and at most \(D_q\) in its NO subtree. Tree induction gives the
stated capacity; early stopping cannot exceed it.
An arbitrary \(b\)-bit encoder has no more than \(2^b\) roots to
cover the \(M\) starts. Under indistinguishable live-only reads
or common-midpoint adversarial responses, that tree has capacity
\(D_0\), regardless of how many scalars are consumed.

**Matching construction.** Use the tag to partition starts into
consecutive intervals of size at most \(D_q\). Suppose the current
interval starts at \(L\) and has length \(m\le D_{u+1}\). If
\(m\le D_u\), skip a read. Otherwise let \(t=m-D_u\), which obeys
\(1\le t\le\min(k,D_u)\), and read window \(j=L+t-1\). Among this
consecutive candidate interval, YES is exactly its first \(t\)
starts: the lower edge \(j-k+1\) is no greater than \(L\).
The NO tail has size \(D_u\). Both subproblems remain consecutive
and fit the remaining capacity. At a leaf apply the terminal rule.
This matches (1) without pooled queries, arbitrary readout bits,
or a decoder that gets old routing for free.

## Consequences

* **Minimal two-view control:** \(N=2,k=1\). The aggregate shift is
  \(\delta\) in both worlds. With no route tag and no qualified scope
  read, **both** indexed claims are disputed, so even permission to
  blank just one cannot guarantee safe revision. One retained tag bit
  or one genuine held-route scope scalar restores both claims.
  If the old binding is gone, more perfect live-only repeat readings
  leave the two equally compatible.
* **Non-binary-search regime:** \(N=18,k=3\) gives \(M=16\). At one
  retained bit, three qualified reads with no blanks have capacity
  \(2\cdot7=14\), insufficient; four have capacity \(2\cdot10=20\),
  sufficient. At two reads the optimal worst-case blank allowance is
  four, not two. The exactly determined total shift \(3\delta\) is
  unaffected by these resource restrictions.

These are valid controlled receiver worlds with an externally stipulated
held selector. They do not infer what flew through an arbitrary
unlabeled radio recording, or show that such a latch is currently
instrumented. This tests whether a benchmark can distinguish a correct
aggregate update from a qualified **scope** update; it does not claim
extra seconds of measured reference lifetime.

## Position relative to prior results, verification

The discrete decision-tree setup is related to
[constrained binary identification](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2013.550).
Unlike pooled interval group testing, each qualified measurement here
queries exactly one named physical old view; its YES bound is determined
by the unknown detour start. The project contribution is the exact
cache/read/blank criterion for that held-reference scope question.
The [calibration-linkage revision](https://github.com/20171806011/EM-FloatFormer/commit/e8dcdbd39f9567daa0c978fc2e46006bab84bc32)
tests retaining original measurements to interpret a known nuisance;
here even all old numeric measurements can be identical while the
historic correspondence differs. The
[measured-lifetime/lineage result](https://github.com/20171806011/EM-FloatFormer/commit/3ef5400b12d721094364edd146a003c9f1619509)
identifies population moments under exogeneity, not individual old-view
tags. The [freshness witness](https://github.com/20171806011/EM-FloatFormer/commit/88e7d1a5bb2f8a7a10e4df0b528cdeb1ea856765)
tests whether a new scalar responds to a target-preserving phase change;
a genuinely fresh read can still lack this example's old routing
binding. The [Dec 8 release-scope audit](https://github.com/20171806011/EM-FloatFormer/commit/b41d10d66e916ef27ea738e6067b14063635b5be)
scores wrong changes on unchanged claims; this model predicts exactly
which such scope decisions can be certified. No actual experimental
records from those branches are relabeled.

~~~sh
python verify.py | diff - exact-check.txt
lean --trust=0 -DwarningAsError=true RouteCapacity.lean | diff - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Exact replay independently tries every lawful query on small subsets
and every feasible cache partition, checking the minimum blank burden
and capacity. It also tests an observationally identical synthetic
live-reference control. Lean 4.19 verifies ten named statements:
prefix membership for arbitrary integer sites, exact blank algebra
and its inverse, sharp capacity for an abstract bounded-YES
decision tree in both directions, common midpoint/overlap arithmetic
and the fixture. The reduction from physical qualification to the
single-view membership menu and the counting of interval unions are
written, not end-to-end Lean. No new physical acquisition, model run,
device change or native measurements.
