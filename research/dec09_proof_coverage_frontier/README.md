# Formal coverage extension: named reads and the Q7/Q13 bit criterion

This is a Lean coverage pass on the published
[revision-scope theorem at 437c3e34](https://github.com/20171806011/EM-FloatFormer/commit/437c3e3413c3af2fc81ae46822d06142faa433b9),
not a new mathematical rate or sensing result. The original
[RouteCapacity.lean](https://github.com/20171806011/EM-FloatFormer/blob/437c3e3413c3af2fc81ae46822d06142faa433b9/research/dec09_revision_provenance/RouteCapacity.lean)
checked blank algebra once given cardinality inequalities and capacity for
an abstract tree with capped YES counts. The extension removes both
interfaces as unproved assumptions in this finite model, and checks
the outer quantification over cache tags.

## End-to-end finite statement

For natural integers N,k,A,q,b with 1 ≤ k ≤ N, there are M=N−k+1
possible starts. Number both starts and view sites from zero. Start s
activates precisely the k sites s ≤ j < s+k. A lawful read chooses
one site j<N and returns that membership bit. No read is an arbitrary
bit or an aggregate. The actual route is known to the encoder before
it writes a tag below 2^b; no later information about the route is
supplied except the stated reads. A terminal output assigns keep,
revise, or blank to each site j<N. Certified means every nonblank
claim is correct for every remaining start; at most A sites are blank.
The general lower lemmas take arbitrary duplicate-free lists of legal
starts (every s+k≤N), with no assumption of sorted order or contiguity.

**NamedRoutes.fullBitCriterion** proves, for that actual model,

~~~
∃ arbitrary deterministic tag below 2^b and a named-site plan per tag
    with ≤q reads and a sound ≤A blank certificate
  ↔ M ≤ 2^b Dq,
D0 = 1 + min(M−1, if A≤2k then floor(A/2) else A−k),
D(q+1) = Dq + min(k,Dq).
~~~

The formula is identical to the pinned theorem; the zero-based indexing
is a simultaneous one-site shift, not a different sensor. Literal Lean
signature (inside the NamedRoutes namespace):

~~~lean
theorem fullBitCriterion (N k A q b : Nat) (kp : 0 < k) (hk : k ≤ N) :
    let M := N-k+1
    Labelled N k A q (2^b) (List.range' 0 M) ↔
      M ≤ 2^b * cap k (1+min (M-1) (spanLimit k A)) q
~~~

This quantifies all legal N,k and all natural A,q,b, including zero
blank allowance and no-read/zero-bit cases. Each runtime site's choice
is fixed at its tree node by the tag and the prior reports: an ask node
specifies one j common to every still possible start, then descends
only through the one literal membership outcome at that j. Only the
pre-read tag construction uses the true start; a leaf's output is also
one choice shared by all its remaining starts.

| Previously written connection | Newly checked declarations |
|---|---|
| Actual arbitrary possible starts force a blank count, without assuming counts of abstract unions. | **disputedWitnesses**, **disputeForcesBlank**, **everyCertificateBlankLower** build disjoint witnesses: the first min(k,R−L) sites of the earliest block, where the latest start R has not begun, plus the distinct right endpoint of every other admissible start. Every witness is a legal site and has both a keep and a revise world. |
| Consecutive starts attain the terminal bound. | **consecutiveDisputed**, **idealCertified**, **consecutiveExact** verify the exact two disjoint site intervals and a complete sound keep/revise/blank rule. |
| A real named site read realizes the allowed split. | **yesBound** injects surviving YES starts into a length-k start interval; **splitLength** accounts for both literal filtered lists; **exactNamedSplit** checks the legal consecutive prefix and tail. |
| Abstract count must hold for actual policies and be achievable by actual actions. | **namedPlanHasAbstractTree**, **everyNamedPlanCapacity**, **namedConsecutiveCapacity** connect both directions to named-site decision trees, including early stop and the bound j<N at each query. |
| At most 2^b tags cover the possible starts, and the cover can select a true encoder. | **labelsGiveCover**, **coverGivesLabels**, **coverCapacity**, **consecutiveRootCover**, **exactLabelledCapacity**, **fullBitCriterion** account for all tag fibres, construct a consecutive cover, turn it into a single tag function by choosing a covering root, and enforce the original clipped base case. |

Two limitations matter. First, the theorem formalizes the finite
deterministic measurement contract, not the real-world qualification
of a held historical selector, calibration of the scalar offset,
old-waveform indistinguishability or the physical noise-to-membership
step. The written physical argument still requires the matching
bound selector and a discriminator margin |δ|>2η. Second, this is a
Prop-level existence/converse; it is not extraction of a receiver
program, a claim about noisy/randomized protocols, or a measurement of
complexity, elapsed time, or energy. The encoder can know the start
under the original contract; it does not infer the route from
identical old waveforms.

## Verification

The bundled RouteCapacity.lean is byte-identical to the pinned public
source (Git blob c02098a1efc29db8d1a4d948cbfd6ae6928a86a5,
SHA-256 87589c0ef1866a87331df18ef0fc1911690cfc098cf0baa32ee15df14a8ac320).
There are no other dependencies beyond Lean 4.19.0 Std. The 19 printed
new axiom receipts are within propext, Classical.choice and Quot.sound,
without sorryAx. An independent exact Python check enumerates actual
keep/revise outcomes, queries and cache partitions for small N,
not a new proof or an observation.

~~~sh
set -euo pipefail
sha256sum -c SHA256SUMS
lean --trust=0 -DwarningAsError=true -o RouteCapacity.olean RouteCapacity.lean | diff - base-axioms.txt
LEAN_PATH=. lean --trust=0 -DwarningAsError=true NamedRoutes.lean | diff - lean-axioms.txt
python3 verify.py | diff - exact-check.txt
! grep -E 'sorryAx|error:|warning:' base-axioms.txt lean-axioms.txt
~~~
