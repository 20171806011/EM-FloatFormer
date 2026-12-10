# One late question: who sees the coin?

A controlled one-shot extension of [the side-information ledger](https://github.com/20171806011/EM-FloatFormer/tree/2b00451e7adbfb4040f201baaf4f96113608bec2/research/reversible-clock/side-info). A cache is written before a question is chosen. Changing only who sees a random seed or the emitted bit changes the exact optimum. The metric is conditional entropy or excess optimal log loss; it is **not** measured energy. Neither a seed channel nor a source of randomness is automatically free in a physical implementation.

## General finite result: independent shared seed invisible to the chooser

Fix finite B, K cache symbols, and q questions, each with joint law (B, A_j, Z_j). For a stochastic cache channel P(c|b), generated independently of (A_j,Z_j) given B, write L_j(P)=H(A_j|C,Z_j)-H(A_j|B,Z_j). Let S be independent of the entire source and known to encoder and decoder, but not the chooser, who commits to j without seeing either S or C. The exact minimax cost is the linear program

    minimize t over probabilities w_f on deterministic maps f:B→[K]
    subject to sum_f w_f L_j(f) <= t for every j.

It always has an optimal mixture of at most q deterministic maps. To prove the LP, condition on S; the objective is then the maximum, over j, of the average losses, because the chooser cannot react to S. Each conditional channel is a convex combination of deterministic maps: independently draw one map entry for each b using its row distribution. Conditional entropy is concave in the joint law (it is a sum of entropy perspectives), so substituting this mixture with its map identity also exposed to the decoder only lowers each loss. Conversely implement any w by an independent seed. For support size, take the convex hull of the deterministic loss vectors in R^q. If it is lower-dimensional, Carathéodory already gives at most q. If it has interior, an optimum cannot be inside: moving a short distance along the negative all-ones vector lowers the objective. A supporting face at an optimum has dimension at most q-1, and Carathéodory on that face again gives q. This is an exact finite reduction, not a polynomial-time claim.

If the chooser sees S but is still blind to C, it may choose a different worst query per seed. Now the criterion is the average of the per-seed maxima, so shared seeding cannot beat the best single private channel (or the best deterministic map if no private randomness is allowed). This does not imply private randomness never helps.

## Exact one-bit witness

B is uniform on {0,1,2}; query j is the indicator of B=j for j=0,1. No Z. Base entropy given B is zero. The criterion uses bits.

| Cache and chooser | Exact minimax loss |
|---|---:|
| Deterministic, chooser blind to output | 2/3 |
| Private coin, chooser blind to output | h₂(2/3)/2 ≈ 0.459148 |
| Free shared seed, chooser blind to seed and output | 1/3 |
| Private coin, chooser sees output before committing | 2/3 |

Write J(x,y)=(x+y)h₂(x/(x+y)) for nonnegative masses, with J(0,0)=0. This homogeneous entropy perspective is concave, symmetric, and coordinatewise increasing (derivative with respect to positive y is log₂((x+y)/y); use continuity at zero).

* Deterministic maps: a nonconstant map isolates one state; each target left in a mixed two-element cell has loss 2/3. For a constant map both losses are h₂(1/3)≥2/3 by the chord from 0 to 1/2. The sum of the two losses is at least 2/3 in every map. The LP yields a lower bound 1/3 for hidden shared seed, attained by a fair alternation between isolating 0 and isolating 1.
* Private, blind to output: write p_i=P(C=1|B=i). Unless the channel is constant, rescale its minimum and maximum to 0 and 1. The original channel is a garbling of the normalized one, so it cannot have lower loss for either fixed query. With 0 and 1 assigned to the target states, the two losses are J(1,t)/3 and J(1,1-t)/3 for the neutral row t (possibly swapped). Monotonicity gives the minimum at t=1/2. If a target is the non-endpoint row, its loss is [J(1,t)+J(1,1-t)]/3, at least 2/3 by the chords J(1,0)=0 and J(1,1)=2. Ties are included by assigning any tied row as the free row. Thus the balanced neutral split is optimal, with exact cost J(1,1/2)/3.
* Private, output visible: do not rescale; changing the observable could change the game. Let p0≤p1 after renaming the two targets, and set s=p0+p1+p2. The adversary chooses the higher conditional-entropy target separately in each cell. For a pair u≤v with u+v≤1, h₂(u)≤h₂(v) by symmetry and monotonicity on [0,1/2]. Thus in the 1 cell choose 1 and in the 0 cell choose 0; the objective is [J(p1,s-p1)+J(1-p0,2-s+p0)]/3. It is concave on the triangular prism 0≤p0≤p1≤1, 0≤p2≤1. The first two coordinates are a mixture of (0,0),(0,1),(1,1) with weights (1-p1,p1-p0,p0); the third mixes 0,1. Jensen bounds the minimum by the worst-choice cost of the best of the six vertices, which is 2/3. Isolating either target attains it. A chooser who also sees an independent shared seed can apply the same argument conditioned on the seed.

The distinction is not just whether a question arrives “late.” Scoring must state whether the chooser sees the cached record, any seed, or neither. This can be implemented as an explicit visibility control in the late-query signal test, without changing bit count or observations.

## Reproduction and scope

Run `./reproduce.sh` from a mathlib checkout (Lean 4.36.0, mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`); optionally supply LEAN_BIN and LEAN_PATH for an already configured toolchain. Lean checks the monotone split and entropy chord reductions given their hypotheses, the prism weights, and rational deterministic/seed certificates with a lower surrogate for the constant map. The entropy identities, Jensen/garbling steps, and general LP reduction are written proofs, not end-to-end Lean. The independent floating grid is a regression against the formula, not the global proof.

Related primary source for conditional entropy and logarithmic loss: [Courtade and Weissman, Multiterminal Source Coding Under Logarithmic Loss](https://arxiv.org/abs/1110.3069). The zero-loss graph predecessor is [Orlitsky and Roche, Coding for Computing](https://doi.org/10.1109/18.915643). We use standard entropy and convexity facts; no claim of bibliographic priority.
