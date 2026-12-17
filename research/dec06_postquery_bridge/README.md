# A single bridge bit can route a late observation

**Question.** Can waiting for the question before choosing what to read save an unbounded number of cache bits, if both strategies read exactly once and may use the same decoding computations? Yes, in the following zero-error model. The exact answer for an arbitrary query family is the minimum *maximum side size* of a bipartite vertex cover, not its total size.

## Model and exact law

Before the question, an encoder sees two binary banks, X in {0,1}^L and Y in {0,1}^R, where every pair of bank values is possible. It writes a fixed-length b-bit message. The question is then an edge (i,j) of a known bipartite graph G, and the target is X_i XOR Y_j. After seeing the message and edge, the decoder can read one entire bank, chosen before seeing its contents. It has to answer all edges correctly for every state. Maps may be arbitrary. Read contents are free here; only the persistent message is counted. The banks are noiseless unchanged re-observations of the original state, not a claim about a changed physical state.

Let (S,T), with S ⊆ L and T ⊆ R, cover the edges: each edge meets S or T. Then the optimal fixed-length cache is

`b_late(G) = min_{(S,T) cover G} max(|S|, |T|).`

If the read choice is instead fixed **before the query**, possibly as a function of the cache message, then

`b_early(G) = min(number of incident left vertices, number of incident right vertices).`

Both are integer identities, with the zero-edge case taken as zero. The exact smallest number of messages is 2^b in each case.

### Lower bound for arbitrary encoders and routing

Fix any nonempty message cell C. Let S be all left coordinates determined by the entire right bank on C, and T all right coordinates determined by the entire left bank on C. If edge (i,j) is routed to read X in this cell, any two states in C with the same X must have the same target. Cancelling X_i shows Y_j is determined, hence j ∈ T. Reading Y instead implies i ∈ S. Thus (S,T) covers G, even if different cache messages use different routing tables.

The map keeping X and only the Y coordinates outside T is injective on C: if these agree, each omitted Y coordinate is determined by X. The reverse projection, keeping Y and X outside S, is also injective. Therefore

`|C| ≤ min(2^(|L|+|R|−|T|), 2^(|L|+|R|−|S|)) ≤ 2^(|L|+|R|−b_late).`

Dividing the total number of binary states by this cell cap forces at least 2^b_late messages. For early choice, each cell uses one bank for all queries. Reading X forces T to contain *all* incident right vertices, and reading Y forces S to contain *all* incident left vertices. The same counting argument gives the early bound. This lower bound therefore does not require the early reader to choose the same bank on all messages.

### Matching codes

Take a minimizing cover. Pair the selected left and right coordinates in any one-to-one matching of the smaller set into the larger one; these pairs **need not be edges**. Store an XOR for each pair and store unpaired selected bits verbatim. This uses exactly max(|S|,|T|) bits. If i ∈ S, read Y, recover X_i using either its paired right bit or its literal, and answer using Y_j. If i ∉ S, then j ∈ T, and reading X recovers Y_j by the symmetric rule. This achieves the lower bound with routing that does not depend on the message. The early code chooses the bank beforehand and stores its opposite bank's incident coordinates verbatim.

The formula gives an exact finite algorithm: enumerate S only, then take T to be precisely the right neighbors of L outside S. No efficiency or approximation claim is made for larger graphs.

## Two falsifying examples

1. **Opposing stars.** There are n ≥ 2 bits per bank. The only questions are X_0 XOR Y_j for j>0, and X_i XOR Y_0 for i>0. The single bridge bit X_0 XOR Y_0 suffices: read Y for the first family and X for the second. Both banks have n incident coordinates, so a read fixed before the question costs n bits. Thus the gap is 1 versus n, with equal bank lengths and the same number of reads. This is about timing of the question, not two-read adaptivity or a hardware-energy measurement.
2. **Why pairwise distinguishability misses the obstruction.** For every pair of distinct states at least one bank differs, so the pair can be separated by some action, for *every* G. But even one edge cannot be answered at zero cache: on the full cube, the unread target bit can flip while the entire read bank stays fixed. The quantifier required is one action per message and question, not one action per pair. At the other extreme G=K_(n,n) needs n late bits: any cover must include all of at least one side. The available pairwise separation relation is identical for both graphs.

The bridge here is not an address or a stored answer to any edge in the two-star family. It relates the banks, so whichever bank is subsequently visible supplies the missing anchor for that family of questions.

## Verification and provenance

Run `LEAN=/path/to/lean ./reproduce.sh`. The recorded run parsed and kernel-checked Lean 4.19.0 with `--trust=0 -DwarningAsError=true`. Six audited declarations cover both cancellation/recovery paths used by the construction, correct-action-to-cover for any message cell, the two omitted-coordinate injectivity statements, and pairwise separation. The cardinality inequality, division by the cell bound, minimization and final general numerical identity are proved in prose above, **not** stated as one checked Lean theorem. Python independently exhausts 65,535 nonempty candidate cells for all 16 graphs on 2+2 vertices against the predicted cap and checks 160,708 encoder/decoder instances across all 682 graphs with one to three vertices per side. The exhaustive checks are not substitutes for the general proof.

Classical context: [Permuter and Weissman, action-dependent side information](https://arxiv.org/abs/0904.2311v2) studies choices of side-information channels and rate/distortion/cost; [Witsenhausen, zero-error side information and chromatic numbers](https://ieeexplore.ieee.org/document/1055607/) gives a graph framing for fixed side information. The result here is an exact calculation for this particular finite, post-query one-bank XOR model, not a claim of priority for action-dependent side information. It differs from the repository's [fixed parity readout result](https://github.com/20171806011/EM-FloatFormer/blob/06d5a42653d051c723437f8c3cc625035bcbd016/research/dec06_cache_read_compute/README.md) by varying which bank can be read rather than varying the decoder arithmetic.

**Boundary and next discriminating test.** A bank is an n-bit perfect read, not a one-bit pilot. A wrong bit in the anchor can spoil every associated family; the one-bit result is not robust to arbitrary measurement error. It does not establish any scaling with signal noise, a smooth source or actual receiver energy. A meaningful next comparison would give each bank the same erasure budget and test whether spending a few bits protecting the shared anchor still beats preserving individual answers, holding the number and width of observations fixed.
