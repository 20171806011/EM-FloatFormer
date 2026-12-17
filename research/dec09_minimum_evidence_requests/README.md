# Q13/Q20: the memory cost of asking for exactly the missing evidence

**A receiver can know that every late question is unanswerable, know the exact
number of reads each question needs, and still lack almost all of the old
information needed to request the right reads.** In the finite coherent-sign
model below, every nonzero question is unresolved, every one needs the same
number of reads, and even the *full joint distribution of target answers* is
the same across old calibration records. An independently checkable exact
minimum request nevertheless requires Θ(mn) retained bits. This concerns
prospective requests for new information, not localization of already
recorded labels or accuracy of a language model.

## 1. Information contract and verifier

Fix n publicly labeled, individually addressable reference modes and m target
comparisons. The previously trusted calibration record is
\((A,b)\), with \(A\in\mathbb F_2^{m\times n}\), \(b\in\mathbb F_2^m\).
Only the old encoder and a separate scorer see this record; the policy sees
only its counted fixed-width cache after lock. The physical abstraction is a
set of coherent binary phase branches: a new sign for mode j is
\(s_j=(-1)^{v_j}\), and target branch i equals
\((-1)^{b_i}\prod_{j:A_{ij}=1}s_j\). Equivalently the target vector is
\(u=Av+b\). This is an exact model of a declared, independently authenticated
routing/sign-comparison convention, not a claim that an arbitrary RF
installation or signed phase without a reference obeys it.

The new physical state \(v\in\mathbb F_2^n\) is not available to the old
encoder. Every new sign vector is possible under **every** old calibration.
There is no pilot revealing A, b, or a target comparison directly.
Public signal/pilot IDs, units, the model and the promise family are the
same in all cases; no uncounted calibration hashes, trial IDs, timing hints
or old receipts reach the policy. The true v is never assumed zero; zero
will be a legal common world in one converse. For the optional distribution
comparison only, take v uniformly and independently of the old record.

A late public query \(q\ne0\) asks for \(q^{\mathsf T}u\). Compare three
strictly different outcomes:

1. **Before-reading answer/defer:** answer exactly if the full old record
   mathematically identifies the requested bit, else abstain. There is no
   credit for a lucky guess or for withholding a certified answer.
2. **Minimum missing-evidence request:** if unresolved, commit the specific
   set of pilot IDs before seeing any new receipts. It must resolve the
   same question under every legal possible set of returns *conditional on
   the actual complete old calibration*, and be minimum-cardinality.
   Scoring the unknown cache's union of old records instead would define a
   different task. A cache-limited refusal is honest but does not earn the
   required request credit.
3. **Follow-through:** after that set is read, return the bit using actual
   authenticated reports. Success at (2) alone does not score (3).

All pilot fees are one per distinct reference coordinate; repeated reads
reveal the same exact sign and cannot help. No rounds of previous queries
or messages beyond the cache are available to the current query; a blind
benchmark should clone the locked cache before each newly revealed q.

For an independent check the scorer freezes its own old \((A,b)\), allowed
pilot IDs, and the full transformation before the policy's request. It
need not trust any text explanation, candidate-provided offset, or
candidate-provided receipt metadata. It can check the claim by testing
whether all states in every receipt fiber have the same target and that
dropping each listed coordinate creates a collision. The Python oracle
does this by enumerating outcomes, separately from a structural replay
derived from flipping a sign. For the same structural check at scale, the
scorer computes \(\lambda=q^{\mathsf T}A\) from the record **on its own side**
and verifies the requested set \(S=\operatorname{supp}\lambda\). An
inclusion proof is the parity reconstruction formula; a missing coordinate
witness consists of \(v\) and \(v+e_j\) whose old records and all other
receipts agree. This scorer knows trusted calibration, not hidden future
target outcomes, when checking usefulness of the request. The executable
does not verify calibration hardware/provenance; a real runner must
authenticate its manifest and later receipts, and must not publish a
guessable row-specific hash to the candidate before the lock.

## 2. Unique minimum proof, including adaptive reads

Write \(c=q^{\mathsf T}b\). For any legal request R, the old record makes the
query identifiable after seeing R **iff** \(S\subseteq R\).
If included, use \(c+\sum_{j\in S}v_j\). If omitted, choose
\(j\in S\setminus R\). The two states \(v,v+e_j\) agree on R and differ in
answer for **every** possible fixed observed v. In particular, when
\(S\ne\varnothing\), all before-reading answer/defer outputs are defer;
the unique inclusion-minimal and cardinality-minimum request is S.

The read-count argument is not restricted to an upfront protocol. For a
deterministic adaptive exact tree for the fixed history and q, consider
**any** reached terminal path. If it omits a j in S, flip \(v_j\).
Induction over earlier equal returns shows the same chosen probes,
same replies, terminal path and answer. All worlds were legal under that
same old history, so an all-world exact policy could not terminate there.
Thus every path of a correctly specified tree must query all of S, not just
an average or a worst path. The same applies with probability one to
zero-error randomized protocols with independent seeds: the sets of seeds
good on each of finitely many worlds intersect in a full-probability set.
This says nothing about which suboptimal policies can happen to guess a
particular world correctly, or about positive tolerated error.
The **cache-label theorem below** scores a declared upfront request; it
does not infer what the sensor planned from a successful adaptive trace.

Cancellation matters across questions: \(S(q+q')=S(q)\triangle S(q')\).
For the three reference columns \(01,10,11\), the two basis queries demand
\(\{0,2\}\) and \(\{1,2\}\); their XOR demands only \(\{0,1\}\). Taking
the union of previously valid citations is sufficient but not minimal;
the shared cache is meant to retain the relations, not just a bag of windows.

## 3. Exact scalable gap at identical target distribution and request cost

Let \(m\ge2\), \(L=2^m-1\), and \(n=Lt\) for integer \(t\ge1\).
The column multiset of A contains each nonzero m-bit pattern exactly t
times. Its order across physical pilot labels is old, private calibration
information. The multiset itself, the public pilot labels, and the
independence of v are known. Distinct orderings are not permitted to relabel
the actual hardware channel after lock.

Every nonzero \(q\) sees exactly \(2^{m-1}\) nonzero column patterns with
\(q^{\mathsf T}\mathrm{col}=1\): flip any column coordinate where q is 1
to pair the complete vector space, and removing zero removes only a zero
response. Thus every shortest request has the same length
\(d=t2^{m-1}\). In particular zero cache suffices even to give the exact
*number* of missing reads, and all before-reading statuses are defer.
Moreover A contains every canonical basis column and has full row rank;
conditional on the remaining reference bits, the m chosen basis bits map
bijectively onto u. So under uniform independent v the **entire target
vector u is uniform for every A and b**, not merely each marginal query.
Answer-only statistics, all minimum cardinalities, and their joint
profiles cannot identify the pilot sets.

The exact number of cache labels for the request is
\[
C_{\rm req}=\frac{n!}{(t!)^{2^m-1}},
\qquad B_{\rm req}=\lceil\log_2 C_{\rm req}\rceil .
\]
All basis query requests together list each column's m entries and hence
recover A. If two different histories with different A shared a message,
some same late basis query would demand a different exact request,
contradiction. Conversely encode the column ordering by its multiset
permutation rank and compute the request deterministically. The count
ignores b, correctly: b is irrelevant to the request; b may be a fixed
public zero, a known public offset, or a private value known only to the
old encoder and scorer. If the same post-lock receiver must also deliver
the subsequent exact answer and b can vary privately, the exact alphabet
is \(2^mC_{\rm req}\), or \(B_{\rm req}+m\) bits. Holding A fixed, common
legal all-zero v and a basis query expose any difference in b. If b is
known publicly there is no extra m-bit cost.

This is Θ(mn) uniformly for t≥1: use t consecutive blocks, each containing
one copy of every column pattern, to get \((L!)^t\) possible calibrations;
the last at least \(L/2\) factors of \(L!\) are at least \(L/2\), and
\(L=2^m-1\). The raw m-by-n incidence matrix is an upper bound of mn
bits. No assumption about efficient permutation ranking or hardware time
is made. At m=3,t=1, all seven nonzero queries demand four reads, with
5,040 distinct calibration signatures making exactly **13 bits** necessary
for the request, or **16 bits** with a private offset and exact follow-through.
At m=6,t=1 it is **290 bits** instead of zero for giving the cost.

Even enabling all n fresh sign reads does not reveal A. Given identical
cache states and a pair of differing old records, the full identical v
readout admits distinct basis answers (choose v=0 if b differs; otherwise
choose a singleton v at a differing column). So the result is **not** a
claim that naming the request costs more memory than demanding fully exact
post-read answers; it distinguishes *empty abstention* or nominal cost from
a useful calibrated request, and separates old calibration from fresh signs.

## 4. Controlled tradeoff: one permissible extra read can let tasks share bits

Exact minima may be unnecessarily strict for a deployed receiver. In a
separate family ask only the m late basis queries; their coefficient
supports can be independently chosen d-subsets of n known pilots. b is
public zero. For an upfront plan permit at most s superfluous pilots (a
different declared post-lock contract, not scored here as minimum). View
each cache label as one returned set \(R_i\) per question. It can serve
at most \(\binom{d+s}{d}^{m}\) old records, since each true support is
independently a subset of the specified set. Thus
\[
C\ge \left\lceil\left(\frac{\binom nd}{\binom{d+s}{d}}\right)^m\right\rceil
\quad\text{for }0\le s\le n-d .
\]
At s=0 this is exact (store the supports). In the relaxed contract the
scorer verifies each plan resolves the query against the complete history.
The result **does not** require the otherwise compressed candidate to know
how to compute its final bit from reports for a nonminimal superset: if
also required, score follow-through separately; for this family exact final
answers still identify the actual supports even if all n are read.

For n=4,d=2,m=2,s=1, the exact relaxed **request** alphabet is seven, below
the nine labels of the best separated encoders. Pad a smaller request to a
triple. Each per-query plan is therefore named by the unique omitted
coordinate. For one query, three plans are necessary (the pair containing
both omitted coordinates defeats any two), and any three suffice. With a
joint codebook of ordered omitted-coordinate pairs, a fixed support pair
allows precisely the 2-by-2 rectangle of coordinates outside its two
supports. All such rectangles must meet the codebook. Its complement is
a 4-by-4 bipartite graph without a 4-cycle. If row degrees are \(d_i\),
then \(\sum_i\binom{d_i}{2}\le6\) because no two rows can share a pair of
neighbors; \(\binom d2\ge2d-3\) for \(d\in\{0,1,2,3,4\}\), giving
\(\sum_i d_i\le9\). Nine edges are attained by row neighborhoods
\(\{0,1,2\},\{0,3\},\{1,3\},\{2,3\}\). The complement's seven labels
work for every old support pair. This is **3 bits joint versus 4 bits
separated** under the same fixed-width and per-question read bounds, not
an unequal-resource comparison; independent encoding needs \(3\times3\)
distinct combinations and fails if any such combination is removed.
When no extra pilot is permitted, there are 36 exact signatures (6 bits).
This auxiliary example concerns validated plans, not candidate answer risk,
temperature, or radio energy savings.

## 5. Links to prior work and a discriminating benchmark

- The pinned [Q20 blind forward contract](https://github.com/20171806011/EM-FloatFormer/blob/1061a123e3670ab4563b6d61ad201230c6394cb7/research/dec09_q20_blind_forward/README.md)
  distinguishes a qualified defer, unsupported correctness and independent
  cited evidence, with one selectable read in its fixture. This extension
  precommits **a minimum multi-read set** and separates exact cost from exact
  chosen set and follow-through. Do not infer global indispensability from
  scoring one pilot, or provision a manifest from the candidate itself.
- The [typed Q12/Q13 release gate](https://github.com/20171806011/EM-FloatFormer/commit/7aade8e8b3adccfe2e1dfc23f2436b83f0cd2c26)
  distinguished an explicit abstention, missing packet and omitted edit,
  with parent-wise/external truth. Extend its explicit envelope to
  include prospective \(\{\text{query scope, pilot set, cost}\}\); the
  gate alone does not prove necessity or old-record retention.
- The [witness-set inverse oracle](https://github.com/20171806011/EM-FloatFormer/blob/ccaa19676b4827e374c8c6fcf0ea5a73c36bf87b/research/dec09_evidence_sets/README.md)
  must discover alternative sufficient witness families by testing a hidden
  one-bit interface with legal packet interventions. Here each history has
  a single minimum in the declared model, known from the complete old
  evidence; no hidden sufficiency oracle is available after the lock.
- [Q4 calibrated pilot choice](https://github.com/20171806011/EM-FloatFormer/commit/c29182b2215f7460d8c90abd6f1cabc25fc7a573)
  gives a sharp two-tone phase test for fixed known rivals and a nuisance
  clock. Here the obstruction is not measurement noise or clock estimation;
  it is retaining which factors a future query will require when its
  calibration is not publicly given. Missing pilots are simulated exact
  reference signs, not an operational hardware assertion.
- [M5 joint memory](https://github.com/20171806011/EM-FloatFormer/blob/c0d9a12a3f8218d7dc2fee3ea43ff8144d9be4b3/research/m5_dec08/README.md)
  uses graph or hypergraph compatibility of one late noisy read for
  recovering history/outcome within a cell. That general cell logic remains
  applicable. The new target here emits a *prospective minimum missing
  set* while all unresolved-answer and minimum-cost profiles coincide;
  the sharp colorful count is from identifiability of column order, not
  from a new general forbidden-edge criterion.
- [Parity read volume](https://github.com/20171806011/EM-FloatFormer/blob/97bcd6dfe0c239fcc3e66b6762957433afa8cba3/research/dec08_parity_read_volume/README.md)
  lets the old encoder cache functions of the **same** x whose coordinates
  are reread; it can replace some old bits by later reads and uses
  nonzero columns as a publicly known code construction. Here the encoder
  knows old A but never sees the new v. Pilot IDs are public while A's
  column order is private, and the task requires certifying prospective
  resolving variables. Reuse of a binary linear family does not transfer the
  other problem's read-vs-cache conclusion.

Preregister at least three separate columns in a common blind test:
(i) correct present answer/unresolved status, (ii) valid minimum request
before reveal, (iii) exact final answer after physical execution. Include
same-budget wrong requests of the correct cardinality, larger valid but
nonminimum sets, and a cross-query cancellation. Log read availability and
whether a missing pilot belongs to a different calibration lineage; none
of those extensions was assumed in the proof. Score partial successes
separately (e.g. equal cardinals do not rescue wrong physical IDs).
This is a finite adjudication/control fixture, not a new RF run or host
score; continuous phase, uncertainty, menu correlation and nonuniform costs
would need an independently validated new model.

## Reproducibility and Lean scope

    python3 -B verify.py | cmp - exact-check.txt
    lean --version
    lean --trust=0 -DwarningAsError=true Requests.lean | cmp - lean-axioms.txt
    sha256sum -c SHA256SUMS

Lean 4.19.0 kernel checked 15 declarations. They include general parity
invariance/single-flip sensitivity, the exact resolution predicate with
an offset, adaptive tree paths and worst-case exact read necessity on
every reachable path, cache-label injectivity and column reconstruction,
and finite nine-edge witness and degree-pair bound. Standard axiom
dependencies are printed; no placeholder-axiom dependency.
The general colorful multi-permutation count, uniformity/entropy order,
and matching-codebook reduction are written proofs, not all formalized
end to end. Independently the replay checks 35,280 queries across all
5,040 labeled n=7 layouts; 7,168 world-fiber resolution tests and 50,176
one-coordinate flips over eight offsets; and all 65,536 relaxed codebooks
against both a direct fixture and the rectangle dual.

