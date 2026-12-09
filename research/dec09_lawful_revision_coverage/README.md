# Lawful single-window evidence does not certify local revision

**Result.** Both cited windows can be demonstrably necessary to a fact on legal, non-null single-window experiments, yet a model that answers that fact correctly and passes **every** local replacement discrepancy check can flip an unrelated fact on a physically legal new-reference edit. The missing test is a bridge between reachable calibration components, not a fabricated one-window crossing. An exact audit graph characterizes which relative and absolute revision claims follow from already verified comparisons. For k independently controlled shared reference bits, the sharp difference-only audit cost is \(2^k-1\) without structure and \(\sum_{j=1}^d\binom{k}{j}\) under a trusted degree-d restriction.

## 1. A physically realizable eight-panel separation

Two non-overlapping coherent windows each carry a pilot of sign \((-1)^r\) on the same calibrated reference lineage. Window 1 also has a payload sign \((-1)^u\) and window 2 a payload sign \((-1)^v\) on a distinct tone. For a four-sample exact fixture put
\[
 w_1[n]=(-1)^r i^n+(-1)^u(-1)^n,\quad
 w_2[n]=(-1)^r i^n+(-1)^v(-1)^n,\qquad n=0,1,2,3.
\]
The two tones are orthogonal, each window has energy 8, and a coherent projection independently gives the signs. This is a physically implementable digitally generated tone design, not data from a new radio run. The reference sign is a controllable pilot phase relative to an independently fixed epoch; it is **not** an unknown common receiver rotation. Within the declared acquisition family the two windows share one reference bit. A legal isolated replacement changes \(u\) or \(v\). Changing the reference \(r\) requires a coherent two-window edit and is independently controllable with the two payloads fixed. It is not permissible to set the two instances of \(r\) differently for this source family, even if a different transmitter design could generate those sample arrays.

The two keyed truths are \(A=r\oplus u\oplus v\), a signed cross-window relation (the product of the relevant pilot/data signs), and \(B=v\), a current payload fact. For \(A\), either window's own data tone has a genuine non-null matched effect: changing \(u\) or changing \(v\) each flips \(A\). These are not redundant deletes. A candidate outputs \(A\) exactly everywhere and \(\widehat B=v\oplus r\).

| Verified or intended arm | Truth change in A | Truth change in B | Candidate change in B |
|---|---:|---:|---:|
| Legal window-1 payload replacement | 1 | 0 | 0 |
| Legal window-2 payload replacement | 1 | 1 | 1 |
| Legal shared-reference edit, payloads held | 1 | 0 | **1** |

The candidate is correct on the entire \(r=0\) baseline, and passes all legal single-window **delta** checks even in both reference regimes. It would of course fail an independent absolute \(B\) check in the \(r=1\) regime; the point is that such a check is not implied by its baseline and local delta scores. The reference arm changes only one physical truth and always exposes the collateral flip. The complete fixture uses all eight coherent panels; no impossible cross-reference transplant is needed to diagnose it.

**Stronger history control.** A stateful candidate can answer all eight *reset snapshot* baselines correctly, then carry one hidden bit \(h\) initially zero that toggles after a shared-reference patch. It outputs \(\widehat B=v\oplus h\). A legal single-window payload edit leaves \(h\) unchanged, so all within-context delta checks still pass. After one reference patch, the existing conversation and a reset snapshot of exactly the same terminal waveform now disagree about \(B\). Comparing fresh snapshots at both ends cannot substitute for this paired online requery. This is not an inference about the internal memory of any tested host.

## 2. Exact criterion for what an audit logically certifies

Fix one typed Boolean fact and a deterministic response under a fixed model/seed/interface. A vertex is an actual **evaluation input**, including the declared reference version, snapshot versus online mode, prompt/history context and any other observables that can change the answer. Equal terminal RF samples are not equal vertices if histories differ. Let \(T(s)\) be the independently adjudicated truth and \(M(s)\) the candidate answer. The answer can be reconstructed from a valid typed full/delta packet before scoring. Missing or abstained output does not provide a passing equation.

A *truth anchor* checks \(M(s)=T(s)\). An *audited edge* is a legally realizable directed comparison, with known semantic delta, on which the candidate delta equals the true delta:
\[
 M(s)\oplus M(t)=T(s)\oplus T(t).
\]
This means exactly \(e(s)=e(t)\) for the Boolean residual \(e=M\oplus T\). An observed direction gives a symmetric equality constraint, but never grants permission to run the reverse physical intervention. Create an undirected graph of passing comparison constraints and attach a virtual vertex \(\bot\), with residual zero, to every verified truth anchor. The virtual links are logical equalities, not replacement actions.

* **A target relative update** between \(s,t\) is forced correct for every candidate consistent with the audit **iff** \(s,t\) are in the same connected component of this augmented graph.
* **The absolute answer** at \(s\) is forced correct **iff** \(s\) is in the component of \(\bot\).

Sufficiency follows by equality along each graph path. Conversely, if \(s,t\) are disconnected, their residuals can be made different while preserving every tested equation: set \(e(z)\) to the indicator of \(s\)'s component XOR its value at \(\bot\), then let \(M'(z)=T(z)\oplus e(z)\). This component witness fixes all anchors and all audited equations, but falsifies the proposed delta. If \(s\) is disconnected from \(\bot\), the indicator of \(s\)'s component falsifies its absolute answer. The constructions are input/output countermodels on the legal support; no illegal signal examples are used. The iff is exact for unrestricted deterministic candidates with no outside constraints, not a necessity claim for architectures with independently proven structural restrictions.

Use a separate constraint graph per fact, because a valid audit can have independent truth for one keyed field but not another. For non-Boolean structured facts, equal changed/unchanged flags alone need not constrain a semantic error value; either verify the actual typed signed difference in a suitable group or compare independently known full values. Separately assess recall/completeness of changed fields; covering audited comparisons does not authenticate an incomplete target universe. For a probabilistic response, do not infer a point equality from one draw.

## 3. Sharp cost under a scalable legal reference family

Replace the single shared pilot by \(k\) independently controllable orthogonal shared BPSK pilot tones. Both windows expose the same word \(r\in\{0,1\}^k\), along with their local payload. Use \(A=u\oplus v\oplus\bigoplus_i r_i\), and keep \(B=v\). An admissible active calibration changes a single shared reference bit across both windows at fixed payload, so each legal calibration edge of the \(k\)-cube flips exactly \(A\). Passing all local-response delta tests (moving \(u,v\) at fixed \(r\)) ties residuals inside that component. For the stable fact \(B\), one trusted baseline anchor at \(r=0\) fixes exactly its zero-reference component; the remaining unknown residual is \(e(r)\) alone.

**Budget A: one delta comparison for the stable fact per audit.** With no restrictions on \(e\), exactly \(2^k-1\) reference edges are necessary and sufficient to certify correctness throughout the cube. A spanning tree of legal one-pilot flips attains the bound. For any audited nonspanning menu, an unanchored component can be flipped; a deterministic adaptive zero-error tester also follows its all-pass path under that countermodel. No hidden free anchor at an after-state is counted.

If a *trusted architecture/proof* guarantees \(e\) has multilinear Boolean polynomial degree at most \(d\) (over \(\mathbb F_2\)), \(0\le d\le k\), the exact budget is
\[
 D(k,d)=\sum_{j=1}^{d}\binom{k}{j}.
\]
On the all-pass path each audited edge adds at most one homogeneous binary equation about the \(D(k,d)\) nonconstant coefficients (the anchor fixes the constant coefficient). Fewer than D equations leave a nonzero kernel polynomial; monomial evaluations on their subset indicators are triangular, so it genuinely violates some target. This lower bound covers adaptive tests when only the one stated comparison is charged/revealed. For sufficiency, for every nonempty \(J\) with \(|J|\le d\), audit the legal edge from \(1_{J\setminus\{i\}}\) to \(1_J\), choosing any \(i\in J\). Paths tie every such residual to zero. At \(1_J\) a polynomial evaluates to the XOR of its coefficients for subsets of \(J\); by induction over \(|J|\), each coefficient vanishes. For \(k=8\), unrestricted/linear/quadratic/cubic costs are \(255,8,36,92\), respectively. A low-degree claim by the candidate itself is not the requisite promise.

**Budget B: independently score both ends as absolute answers.** This is a different operation that can add two anchors per edge. In the unrestricted \(k\ge1\) cube, exact minimum is \(2^{k-1}\) edge runs given the one old anchor: every unanchored regime must be an endpoint of a test, and the edges along one reference dimension form a lawful perfect matching that covers them. This does not contradict the difference-only bound, and it is not the cost of acquiring the independent truth itself. A richer packet with multiple separately scored constraints must not be counted as one Boolean difference.

## 4. Application and boundary relative to the existing work

* [Redundant citations](https://github.com/20171806011/EM-FloatFormer/commit/c00ef7f81cf7e6bd3db3150d02debcff1145f959) asks why two individually ineffective deletions can together matter and why outcome tests cannot establish which redundant witness was used first. Here each window has a verified nonzero influence on \(A\); the error is a change to a physically unrelated \(B\) after a legal reference update. [Witness-set recovery](https://github.com/20171806011/EM-FloatFormer/commit/ccaa19676b4827e374c8c6fcf0ea5a73c36bf87b) constrains mandatory probe packs/identifiability, not entailment between independently adjudicated revision tests.
* [Typed revision completeness](https://github.com/20171806011/EM-FloatFormer/commit/e92dbbce849339ff697e756e31dc7b5cc0446699) bounds raw source reads to prove a *single* change list complete, and the [Q12/Q13 release gate](https://github.com/20171806011/EM-FloatFormer/commit/7aade8e8b3adccfe2e1dfc23f2436b83f0cd2c26) distinguishes verified truth, missing output and abstention per source group. This result presupposes typed truth where scored, and asks which **unscored revision path** can be guaranteed from such comparisons.
* [Archived Q13 host replay](https://github.com/20171806011/EM-FloatFormer/commit/b41d10d66e916ef27ea738e6067b14063635b5be) and [BRAMS typed revision](https://github.com/20171806011/EM-FloatFormer/commit/34cfb6f11b08920fceaf97eaf9bddfbc72f393dd) distinguish current facts from online historical responses. Do not insert reset anchors into the online history subgraph merely because the waveform key agrees. A repeated question in a predeclared equivalent wording is a useful legal no-change edge **only if** the semantic equivalence and the response contexts are both recorded.

A practical audit manifest now needs: the physical law or lineage constraint making each replacement legal, immutable truth receipts keyed by fact and context, online/reset distinction, exact tested deltas, legal untested target transitions, and per-fact graph coverage. Emit unconnected targets as unverified, then request a legal reference bridge or a trusted anchor in the missing component. An edge selected merely by manipulating unavailable waveform combinations never contributes. This is a finite deterministic protocol and an upper/lower resource separation, not a statistical generalization result or a demonstration on a particular natural recording.

## 5. Reproduction

```sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true RevisionValidity.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 checks 15 statements: Boolean semantics, arbitrary graph reachability iff forced residual equality with one pinned ghost vertex, exact coherent-panel **typed** counterexample and history/reset separation, and a scalar coefficient-isolation lemma. The physical tone construction, dimensional audit counts, arbitrary-degree polynomial argument and benchmark recommendations are written proofs; the exact integer replay independently exercises the samples, 16,384 graph cases and 16,436 feasible audit-menu comparisons. No new capture, model call, sealed signal or GPU was used.
