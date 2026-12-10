# Q13: What must an update say about *where* to write?

Suppose a receiver knows every old answer and every proposed replacement value. Is that enough to apply a later correction without touching the wrong record? In general, no. We isolate the identity of the intended writes from numerical inference and reconstruction of old answers. On a finite adversarial model we can price even the first, second, and third safe corrections separately.

## Model and semantic equivalence

The old immutable record is a known vector x over n named coordinates; u is the vector of already-known replacement values. The updated *output*, not x itself, must use u on a hidden authorized set S and x outside. An informed supplier sees S and sends a single fixed-length hint m. No further observations, timing/length side channels, or guesses with nonzero worst-case error are allowed. Advice budgets are post-update metadata; they are **not** persistent pre-query cache bits. If the source of evidence itself does not know S, these oracle costs are necessary but need not be attainable.

Write D={i:x_i≠u_i}. Two authorized sets S,S' yield the same answer vector iff S∩D=S'∩D. Indeed, outside D replacing does nothing; on each i∈D, the output tells whether i was authorized. Thus a decoder exists for a *given* encoder iff equal hints imply equal intersections. With freely chosen hints the exact number of messages is the number of distinct intersections, by injection and enumeration. For all k-subsets, with d=|D|, it is

    Σ_{j=max(0,k−(n−d))}^{min(k,d)} C(d,j).

Every j-set of D in this interval can be extended by k−j distinct points of its complement and no other j-set size can occur. Busy work on coordinates whose values already equal the replacements must not count as a successful correction. If a protocol must *declare every originally authorized address* rather than merely return correct values, it may need C(n,k) messages even when d=0 and semantic output needs only one.

## No collateral, but how much progress?

Now x=0 and u=1 in every coordinate, so addresses are the **only** unknown. The supplier sees a k-set S. The writer may leave authorized coordinates pending but must change at least t *distinct* coordinates of S and zero outside it, on **every** S, 1≤t≤k≤n. Output coordinates are not secretly changed elsewhere. A zero-error protocol with M messages exists iff there is a family of at most M t-sets such that every k-set contains a member. Each message decodes to one patch; discard unused messages, and from each nonempty used patch keep a fixed t-subset. Conversely the supplier names an included family member. A larger patch, abstention, or a nonlinear choice of messages cannot beat this equivalence. This is the usual Turán covering number (cover each k-set by some t-subset), not in general the elementary incidence-counting bound. Classical combinatorics is the tool, not a novelty claim about covering numbers.

**Three authorized changes.** For n≥3 the exact dictionary sizes are:

| Guaranteed effective writes t | Exact hint messages | At n=8 | Fixed bits at n=8 |
|---|---:|---:|---:|
| 1 | n−2 | 6 | 3 |
| 2 | C(n,2)−⌊n²/4⌋ | 12 | 4 |
| 3 | C(n,3) | 56 | 6 |

- One write: in general a set of named singleton patches hits all k-sets iff fewer than k addresses are omitted, so n−k+1 are necessary and sufficient.
- Two writes for k=3: the graph of *unlisted* pairs must be triangle-free (an unlisted triangle is an unsupported update). A triangle-free undirected graph on n vertices has at most ⌊n²/4⌋ edges. For completeness the Lean proof deletes endpoints of an edge: no third vertex can be adjacent to both endpoints, so reinserting them adds at most n−1 edges. If the chosen first vertex is isolated, drop only that vertex. This proves the balanced bound recursively. Sharpness: partition the records into two blocks of sizes ⌊n/2⌋ and ⌈n/2⌉, and list every within-block pair; every triple has a pair in one block. For n=6, the naive counting bound is ⌈20/4⌉=5, yet 6 messages are actually needed.
- Three writes: the patch must equal S, so each triple needs its own name.

At fixed t and k=3 this gives respectively about log₂ n, 2log₂ n, and 3log₂ n bits up to additive constants. These are conditional worst-case binding costs, not measured host costs. Even the zero-hint difference between two compatible older records in a *matrix-cached* representation is a separate issue: here the receiver is deliberately given x and u for free. A practical test could separately reveal replacement values and address hints, measure both missed updates and collateral, and compare an explicitly abstaining protocol. It would not validate the oracle model by itself.

## Relation to pinned project work

- [Frozen evidence-address theorem, 7d32de3](https://github.com/20171806011/EM-FloatFormer/blob/7d32de30163de3832a08eee85a1519e5cda7b8a6/research/evidence_address/README.md): the old symbols physically persist at an unknown window, and each *fresh noisy observation is charged*; the tradeoff links pre-query address cache to number of reads. No rereads here: the address describes which *future output changes* are authorized and only post-update hint bits are priced.
- [Frozen-host local revision audit, b41d10d66](https://github.com/20171806011/EM-FloatFormer/blob/b41d10d66e916ef27ea738e6067b14063635b5be/research/dec08_revision_scope/README.md): prompts **name** the updated record and can state the replacement category. This theorem is not an explanation of that host's failures. Failure despite a supplied address cannot be blamed on an absent address under this model.

## Verification and boundary

Run in a clean environment with Lean 4.19.0 and Python 3, no mathlib/packages:

    LEAN=lean ./verify.sh

Output: [verification.txt](verification.txt). Both Lean files compiled with --trust=0 -DwarningAsError=true, no admitted or newly axiomatized statements. #print axioms output is included for all 16 theorem declarations.

- [Scope.lean](Scope.lean): arbitrary-type equality of semantic outputs, decoder iff same effective scope on equal-hint fibers, protocol iff safe quota-patch cover, exact all-k first-edit complement and count criterion.
- [Mantel.lean](Mantel.lean): arbitrary triangle-free graph edge bound, even/odd formula for the bound, arbitrary symmetric triple-cover lower bound, two-color upper witness and exact balanced-cut/within-block counts. Position lists must contain distinct addresses when interpreted as sets; repeated **color labels** encode distinct positions in the construction. The code's marked diagonal is a convention; no loops are counted for a list of distinct addresses.
- The extraction of exactly t addresses from a patch of cardinality ≥t, the bijection from intersections to message classes and its binomial evaluation, and assembly into the displayed protocol bit-count corollaries are written finite combinatorial arguments, not single end-to-end Lean declarations. The worst-case zero-error model does not prove continuous/noisy, model-specific, or distributional performance.
- [replay.py](replay.py) independently checks the full semantic class formula for 285 parameter triples and enumerates all 33,864 pair dictionaries for 3≤n≤6, plus singleton covers for each k there. Exhaustion is not extrapolation to general n.
