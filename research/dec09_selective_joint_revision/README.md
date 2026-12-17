# Selective revision: one valid calibration can resolve a joint answer without changing any marginal

**Result.** In a finite sign-ambiguity receiver, one new exact parity observation can settle a relation between two ports that were not observed, while every already certified answer remains valid. The exact incremental cache depends on whether the port to be calibrated is announced early or late. For 32 old ports and one guaranteed-novel probe, the optimum is **50 bits with the port announced early vs 108 bits with the choice disclosed late**.

## Model and safe update

Each labeled port has a binary branch $x_i$. Old exact observations specify XOR relations between selected pairs. A feasible history is a signed partition: in each connected block $C$, choose the smallest port as root, store offsets $s_i$ with root offset 0, and write $x_i=z_C\oplus s_i$. Unanchored blocks have independent free $z_C$. One distinguished fixed port 0 can be used as an absolute reference, in which case its block has $z_C=0$; unanchored blocks are still free. This models binary calibration ambiguity, not additive RF noise or probabilistic confidence.

The answer to pair $(i,j)$ is certified $s_i\oplus s_j$ if both ports are in the same block; otherwise both values remain possible, so honestly abstain. Given one valid observed parity $x_u\oplus x_v=b$:

- If $u,v$ are already in the same block, validity makes the observation redundant; emit no changes.
- Otherwise, let $A,B$ be their blocks and $\rho=s_u\oplus s_v\oplus b$. Merge them and XOR every offset in $B$ by $\rho$. This is exactly substitution of the new relation into the two independent root signs.
- Every formerly certified pair remains the same. The **only** newly certified pairs are $A\times B$ (as unordered pairs), $|A||B|$ of them, with values $s_i\oplus s_j\oplus\rho$ for $i\in A,j\in B$. All other formerly disconnected pairs still have two legal values. A contradictory observation instead makes the feasible set empty; flag inconsistency and reconsider the provenance. The theorem does not silently declare the newest source infallible.

### Falsifying example

Use blocks $\{0,5\}$, $\{1,2\}$, $\{3,4\}$, with relative constraints $x_5=1$, $x_1\oplus x_2=1$, $x_3\oplus x_4=0$. The new observation is $x_1\oplus x_3=0$. Every singleton answer stays as before: $x_5=1$ remains known and all four other nonreference singletons remain unresolved. But the joint question $x_2\oplus x_4$ changes from unresolved to certified 1 even though neither endpoint was observed. It is one of four now-certified cross pairs.

If the old relation in block $\{1,2\}$ instead had sign 0, all old singleton summaries and the same new readout would look identical, but the required joint answer would be 0. Thus the shortcuts “update only the two observed ports” and “nothing joint changes if no marginal changes” fail. Storing only the unsigned connectivity tells **where** an update is due but not **what** to write. A weaker cache can honestly report “the cached record cannot certify this” rather than falsely retaining or manufacturing a value. That cache-limited abstention is different from the model having two genuinely feasible worlds. A previously *certified* exact answer cannot legitimately flip from a valid added constraint alone, because adding it only shrinks the feasible set.

## Exact memory for one incremental update

Assume fixed-length pre-observation messages, exact answers, and no access to old evidence after encoding. The required output is **only** newly certified pairs and their values, not a copy of previously certified pairs. Ports are labeled, and when an absolute reference is included it counts as one of the m old ports. Let $S(m,k)$ be a Stirling number of the second kind. The total number of signed partitions of m old ports is

$$T_m=\sum_{k=1}^{m} S(m,k)\,2^{m-k}.$$

### Arbitrary late valid old-pair observation, possibly redundant

Exactly $D_m=T_m-2^{m-1}+1$ distinguishable cache states are required for values, hence $\lceil\log_2 D_m\rceil$ bits. For locations alone exactly the Bell number $\sum_k S(m,k)$ states suffice.

**Upper bound.** Encode the signed partition with a dedicated single marker for the one-block case. All one-block histories return an empty delta for every *valid* future observation, even though their old certified values and the set of valid readouts can differ. For locations, encode just the unsigned partition.

**Lower bound.** If unsigned partitions differ, choose one edge within a block in one state and across blocks in the other. Supply the parity valid for the former; it is also valid in the latter since two independent blocks admit either parity. Their required delta is empty versus nonempty. If the partitions agree but relative signs differ in some block $A$ with at least one other block $B$, observe the two canonical roots with a fixed parity. That observation is valid in both states. The newly fixed parity between a changed-tag vertex of $A$ and the root of $B$ differs. These distinguish every nonterminal pair and every one-block state from every nonterminal state. This does not count sign patterns in the terminal class twice. Changing the protocol to detect contradictions or re-answer prior queries removes the stated terminal collapse.

### Guaranteed-novel observation at a previously isolated probe

Add a fresh public port $p$, initially an independent unanchored singleton, and restrict the readout to $x_p\oplus x_i=b$ for an old port $i$. Every allowed readout is genuinely new and every parity value is feasible. Its exact delta reports the signs from $p$ to all members of the old block of $i$.

- **$i$ known at encoding:** for each other port $j$, retain the ternary value *outside this block*, *same as $i$*, or *opposite to $i$*. All $3^{m-1}$ rows occur, and the common readout $b=0$ distinguishes every pair of distinct rows. Exactly $\lceil (m-1)\log_2 3\rceil$ bits are needed.
- **$i$ revealed only with the observation:** its row can be any row of the signed partition. Any two distinct signed partitions differ on at least one row; choose that same $p$–$i$ observation with $b=0$ in both histories, and their outputs differ. Thus exactly $T_m$ states are required, including all single-block sign patterns. Encoding the state index attains the bound, not necessarily the best run time.

The late case requires $\Theta(m\log m)$ bits: an upper bound stores a root identifier and offset per port; a lower bound uses the number of pair partitions (for $2r$ ports, $(2r-1)(2r-3)\cdots1$). A merge can itself emit quadratically many pairs, so cache size is not a claim about latency or output size.

| Old ports | Known target of isolated probe | Late target of isolated probe | Arbitrary valid pair, delta values | Arbitrary valid pair, locations only |
|---:|---:|---:|---:|---:|
| 4 | 5 bits | 6 bits | 6 bits | 4 bits |
| 8 | 12 bits | 17 bits | 17 bits | 13 bits |
| 16 | 24 bits | 43 bits | 43 bits | 34 bits |
| 32 | 50 bits | 108 bits | 108 bits | 87 bits |

## Reproduce and scope

    python -B verify.py | cmp - exact-check.txt
    lean --version
    lean Revision.lean | cmp - lean-axioms.txt

The Python oracle enumerates up to five ports, filters all compatible latent worlds directly, checks the computed deltas, and verifies pairwise conflict using only common legal observations. Seven Lean 4.19 declarations checked XOR cancellation and preservation, exactly which blocks become linked, reported parity for cross pairs, and the factual revision and marginal-only counterexamples. The arbitrary-m combinatorial counting and cache lower bounds have the written proof above; they are not formalized end to end. No `sorryAx` and no new recording.

This extends the semantics of [typed BRAMS revision](https://github.com/20171806011/EM-FloatFormer/commit/34cfb6f11b08920fceaf97eaf9bddfbc72f393dd) through a separate finite model. It is not the previously studied [score replacement/addition](https://github.com/20171806011/EM-FloatFormer/commit/54036a335e24e0142a4118a4c5fe9abcaa692ef6) or [removing evidence](https://github.com/20171806011/EM-FloatFormer/commit/80d26c8d089e0d733d180d336859ee682dd6d063): here new valid evidence imposes a relation and does not overwrite old evidence.
