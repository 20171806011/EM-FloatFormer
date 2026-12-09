# Recovering interchangeable witness sets through a fixed-width receiver

**One-bit evidence interface can be the real bottleneck.** Legal joint
reads can all succeed while concealing which individual alternatives
were sufficient. For a receiver forced to expose exactly \(b\) late
slots and report one joint sufficiency bit, exact recovery can be
impossible, or cost \(\binom nb-1\) legal tests even with adaptive
choice. Authenticated neutral apertures bring it back to \(n\) tests
in the unrestricted setting. The bits and test counts below belong
to the mathematical oracle, not to elapsed acquisition time.

## 1. Exact identifiability before considering test count

Fix one calibrated parent recording/query and one necessary reference
window \(a\). Let the **known menu** of candidate sufficient witness
sets be \(W_1,\ldots,W_n\); the simple model below uses
\(W_j=\{a,j\}\). Some unknown subfamily is actually sufficient. A
test exposes a legal packet \(Q\) and its adjudicated answer is 1 iff
the packet contains at least one sufficient candidate. Equivalently
\(Q\) has a known "hit" relation to candidates. This is an independent
sufficiency/quality bit, **not** correctness of an unsupported guess
and not necessarily the bare output of a language host. No raw
per-slot scores, winning address, auxiliary receipt or change of
reference is issued to the test designer. If those are visible,
this is a different, stronger oracle.

**Criterion for arbitrary subfamilies.** Exact recovery is possible
iff each candidate has a legal private test, one whose hit set is
precisely that candidate. Such tests read the \(n\) memberships
directly. Conversely compare the family in which every candidate
works with the family missing only candidate \(j\). A test can
distinguish them only if it hits \(j\) and nothing else; if no such
legal test exists, not even unlimited adaptive interventions work.
Moreover on the all-sufficient world any exact adaptive strategy
must visit a private test for each \(j\); one test serves at most
one \(j\), proving the noiseless \(n\) minimum when achievable.
This criterion is for arbitrary subfamilies, not for a known
sparse family such as "exactly one winner."

## 2. Compulsory packs and a sharp promised recovery rule

Take \(n>b\ge2\). One front end always releases **exactly \(b\)
distinct** late apertures (in addition to the same fixed reference)
as a packet, with no blank or per-slot report allowed. Every
\(b\)-subset of the real slot menu is otherwise legal; changing
the aperture selection never changes the already-calibrated
definition of witness sufficiency. This could describe a fixed
width replay or instrument export. Let \(I\subseteq[n]\) be the
inactive slots, so the truly sufficient sets are precisely
\(\{\{a,j\}:j\notin I\}\). The reported bit at \(Q\) is
\[
 Y_I(Q)=0\quad\Longleftrightarrow\quad Q\subseteq I,
 \qquad |Q|=b .
\]
Thus **all** inactive sets of size below \(b\) produce a transcript
of all ones. Even the promise of exactly one inactive slot has
\(n\) different alternatives with identical legal observations.

**Different, quantitative promise:** if at least \(b\) slots are
inactive but their number is unknown, the exact deterministic
worst-case number of legal tests is
\[
 \binom{n}{b}-1.
\]
For an upper bound, test all pools except a predeclared \(O\).
If no queried pool is negative, then \(I=O\): there has to be a
negative pool by the promise, and \(|I|>b\) would give more than
one. Otherwise return the union of the observed negative pools.
If \(|I|=b\), its only negative pool was observed. If \(|I|>b\),
each inactive item occurs in at least two of its \(b\)-pools because
\(b\ge2\), so none can be hidden by one omission. A packet whose bit
is zero exposes all its members as inactive; it does not reveal
which positive packet contains which witness.

For the matching lower bound restrict to \(|I|=b\). Each query can
be negative only for one possible \(I\), namely itself. On the
all-positive transcript, until all but one pool have been queried,
two unqueried pools remain as possible negative worlds, even if
the query sequence adapts to prior answers. This exactly-\(b\)
lower bound is the classical fixed-size group-testing endpoint;
the union decoder above preserves the optimum when only a lower
bound on the inactive count is known.

**Neutral-slot rescue.** If the trusted exporter can fill \(b-1\)
positions with independently authenticated **ineligible** apertures,
the remaining real slot has a private test and arbitrary
subfamilies recover in \(n\) tests. Within this design, \(b-1\)
distinct such references are also necessary for *unrestricted*
recovery: with fewer, every packet still contains at least two
distinct real slots, so all-active vs one-inactive remain aliased
regardless of the true inactive location. Distinct refers to the
protocol's real slots: copying one dummy into several physical
apertures is not assumed lawful. The neutral slots must not
change the common reference or gate and cannot secretly act
as witnesses. In a physical instrument, authenticate that fact
independently rather than assuming an unlabeled sounding frame is
a valid zero. A per-slot authenticated measurement is another
different way to gain the missing capability.

For example, \(n=12,b=3\) and the **same** at-least-three-inactive
class require **219** tests natively versus **12** with two neutral
slots. The latter 12 is exact even under that promise by counting:
there are 4,017 candidate families, more than \(2^{11}\). Noiseless
all-positive aliasing without the promise remains a logically
different failure mode.

## 3. Sharp nonadaptive result with a bounded number of wrong replies

Still promise \(|I|\ge b\). The configuration is fixed during a
trial; at most \(e\) individual reported test bits may be
corrupted, including repetitions. No independence of corruption
or of physical evidence is assumed. The **exact nonadaptive**
minimum is
\[
 \binom nb(e+1)-1.
\]
Write \(M=\binom nb\) and \(r_Q\) for the number of calls to
pool \(Q\). Exactly-\(b\) worlds have one negative pool each;
two such codewords differ in \(r_Q+r_R\) positions. To correct
\(e\) binary errors every pair needs distance \(2e+1\), since
otherwise the radius-\(e\) Hamming balls intersect. If
\(m=\min_Q r_Q\le e\), each of the other \(M-1\) counts is at
least \(2e+1-m\); the total is smallest at \(m=e\). If \(m>e\),
the total is at least \(M(e+1)\). This proves the lower bound.

For the matching design use \(e\) repetitions of one distinguished
pool and \(e+1\) of every other pool. Any distinct inactive sets
with \(|I|,|J|\ge b\) differ in at least two unweighted test
coordinates: when both have size \(b\) these are their two distinct
sole negative pools; otherwise take the larger set (break an equal
size tie arbitrarily), choose a member not in the other set, and
use two different \(b\)-pools in the larger set containing that
member. They are both negative only in the larger-set world. So
the repetition design makes the weighted distance at least
\(2e+1\) for the entire promised class. Recover by selecting
the unique feasible codeword within radius \(e\). This can be
exponential in \(n\); the result bounds interventions, not
decoder compute.

With errors and **adaptivity**, we only claim the lower bound
\((M-1)(e+1)\): along an all-positive path a size-\(b\) world is
still viable while its pool has been tested at most \(e\) times;
before that bound two such worlds survive. Together with the
nonadaptive design this leaves an additive gap of \(e\).
For \(n=12,b=3,e=1\), that is 438–439 adaptive and **439**
nonadaptive. A stable systematically wrong report can exceed the
promised error count, so repeating a broken detector is not this
guarantee.

## 4. Relation to the project and exact checks

The preceding [Q12 duplicate-window control](https://github.com/20171806011/EM-FloatFormer/tree/research/dec09-q12-redundant-citations)
establishes a causal *answer change* with one legal joint intervention.
Here the unknown target is a whole family of interchangeable
sufficient evidence sets, and the compulsory packet can mask
that family under **every** legal intervention. It is also not a
revision-completeness checker: no authoritative full output list is
handed to the observer. A bounded code/branch search for witness/pool
overlap found no matching prior project result; this is not a
global literature priority claim. The known exactly-\(b\)
lower endpoint and the all-positive impossibility appear in
[Cariolaro, Shen & Zhang, Props. 2.6–2.7](https://arxiv.org/abs/1407.3631);
the unrestricted-family private test condition is the familiar
edge-detecting/OR masking structure from
[Angluin & Chen](https://jmlr.org/papers/volume7/angluin06a.html).
The contribution here is the receiver-specific hard access contract,
matched recovery with unknown count, certified neutral-slot rescue,
and joint worst-case repetition accounting.

```sh
python -B verify.py | cmp - exact-check.json
lean --version  # 4.19.0 used
lean EvidenceSets.lean | cmp - lean-axioms.txt
```

Lean checks 11 declarations: the exact private-test criterion,
dense alias, union-of-observed-zero recovery given two witnesses
per inactive item, all-positive ambiguity, two same-world
negative tests forced to differ from a rival, and arithmetic
underlying the robust lower/upper allocations and decoding radii.
Combinatorial counts and the pool-size-to-two-witness bridge are
written; the Python replay verifies 11,505 all-but-one decodes,
2,170 no-query-selection certificates, 2,393 adversarial bit-flip
decodes, 9,720 code-distance checks, and the dummy controls. No new
recordings, host execution, or claim about physical energy, true
sensor cost or measured generalization.
