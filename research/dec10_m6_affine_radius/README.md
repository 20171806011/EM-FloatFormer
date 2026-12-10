# M6: one nonlinear feature buys no depth advantage for exact all-parity queries

**Problem.** Encode seven independent bits in ten physical binary slots, before an arbitrary parity query is revealed. A decoder can adaptively read at most three slots and compute for free. Prior [ten/eleven result](https://github.com/20171806011/EM-FloatFormer/commit/d634e6fd85b48f9e7a5bb0902322cbb165c46665): ten affine slots cannot work; eleven slots suffice. This note excludes a strictly larger class of encodings. It **does not** decide whether ten unrestricted nonlinear slots suffice.

**Results.**
1. If a ten-bit bank works, its entire physical output word must differ from **every** affine bank on at least **64 of the 128 source words**. This is a row/word distance, not total bit Hamming distance. It covers arbitrary adaptive decoders.
2. A **single arbitrary Boolean nonlinear feature** cannot evade the affine obstruction, even if the feature is copied/XORed into all ten slots. In particular, nine affine slots plus one arbitrary (possibly unbalanced or high-degree) slot cannot work. In fact, in every dimension and for every width and depth, if a rank-one perturbation of an affine bank works, some completely linear bank of the same width admits fixed XOR readers of the same depth. “Rank one” here refers to the dimension of the span of the output correction vectors, not to algebraic degree.
3. The exact maximum number of query masks reachable by three XORs from any ten affine slots on seven source bits is **120 of 128**, attained by masks 1,2,4,8,16,32,64,85,102,120. Every adaptive decoder on a fixed affine bank is right **exactly half the time on every missing query** under the uniform source. Thus every affine bank has at least eight such queries, not merely one. This maximum measures *query* coverage; do not confuse the eight queries with the 64 *source words* in (1).

## Why adaptivity cannot create even a small bias for a missing parity

Write χ_q(x)=(-1)^(q·x); use the unnormalized Walsh correlation C(q,f)=Σ_x χ_q(x)(-1)^f(x). If a tree branches on one affine coordinate p·x (a known constant offset swaps its children), with subtrees u and v, then
```
2 C(q,T) = C(q,u) + C(q,v) + C(q+p,u) − C(q+p,v).
```
This follows by splitting on the value of p·x. If the parent has nonzero correlation, at least one term is nonzero. Iterating down **one** child records either zero or one query mask per read. At a leaf, a constant output has nonzero correlation only with parity zero. Hence a depth-d biased reader forces q to be a sum of at most d slot masks. Conversely, such a short formula answers q exactly. On any missing mask there is no intermediate performance: every affine-bank tree gets exactly 50% under the uniform source.

Now run the same correct nonlinear-bank tree against an affine bank B on its missing query q. Whenever the two entire bank words agree, their transcripts and outputs agree, so the tree is correct there as well. But the latter execution is right on exactly half the inputs. This proves (1), independently of how different the data words are elsewhere.

## Why one arbitrary nonlinear feature is still insufficient

Let the nonlinear bank be E(x)=L(x)+v f(x), where L is affine over F₂, v is an arbitrary fixed mask of stored slots and f is **any** Boolean function. Some affine Boolean function h(x)=k+p·x agrees with f on strictly more than half the inputs: the nonzero sign function (-1)^f has a nonzero Walsh coefficient; choose k to make it positive. A short induction proves this without real Fourier analysis: the two coefficient extensions of a nonzero slice coefficient a are a+b and a−b, and cannot both vanish. Thus the affine bank L+v h agrees with E on strictly more than half of all whole-word inputs. For every query, a correct reader on E is then biased on that same affine comparator, giving a short fixed XOR formula by the tree lemma. This yields (2) **without any covering-code assumption**. For the 7/10/3 instance the existing linear lower bound now applies.

## Independent finite coverage audit

If the ten masks have rank below seven, their span contains at most 64 queries. Otherwise, choose seven independent columns and change query basis so these become the seven singleton masks. The remaining three masks a,b,c give each of the seven input coordinates one of eight three-bit row types. Permuting source coordinates preserves every short-query count. Enumerating all sorted multisets of seven row types leaves C(14,7)=3,432 cases. For a choice of k of the three extra masks, all queries within Hamming distance ≤3−k of their XOR can be served. Take the union over all eight choices. This gives a maximum of 120, attained by the explicit bank above, missing exactly 15,27,43,63,79,91,107,127 (decimal masks).

As a separate cross-check, enumerate the three-dimensional relation code in the ten-bit coefficient space instead. Up to permutation its ten generator-column types likewise form a sorted multiset. The checker enumerates 17,592 full-rank profiles: each radius-three covered coefficient word contributes one eighth of a reachable query. Both routes give exactly the same **set** of possible coverage sizes and the same maximum; their profile multiplicities need not agree.

## Verification boundary

- `AffineRadius.lean` defines the full source cube recursively, affine slots, arbitrary Boolean adaptive trees including early leaves and repeated addresses, and whole-word agreement. The kernel checks the bias-to-short-XOR theorem, universal agreement cap under an explicit missing-query premise, unconditional rank-one-to-linear-cover reduction, and the 64-word specialization under its stated premise. Standard core axioms only; no `native_decide` or proof placeholders.
- The instantiation that **every** ten-column bank has a missing query uses the pinned affine lower bound (written covering argument). No general basis-change/canonicalization theorem or 7/10/3 universal finite covering theorem is silently imported into Lean.
- `verify.py` independently computes the two exact exhaustions above. `Profiles.lean` separately performs the systematic sweep with integer bitsets; its exhaustive print `true` is an **executable cross-check**, not a kernel proof over arbitrary encoders. It kernel-checks the attained 120 for the explicit bitset formula only. The interpretation of the bitset census and canonicalization is documented above.
- This is about worst-case exact parity access from a frozen cache, not fresh physical reads, measured energy or empirical radio quality. It proves the need for at least two independent nonlinear correction directions, not the sufficiency of two. The unrestricted threshold is still ten or eleven.

### Reproduce (Lean 4.19.0; Python 3.10+)

```sh
set -euo pipefail
lean --trust=0 -DwarningAsError=true AffineRadius.lean | cmp - lean-core-axioms.txt
lean --trust=0 -DwarningAsError=true --run Profiles.lean | cmp - profiles-check.txt
python3 -B verify.py | cmp - exact-check.txt
sha256sum -c SHA256SUMS
```
