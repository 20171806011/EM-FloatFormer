# M6: four shared controls force a perfect matching of summary aliases

## New exact necessary condition

Take the systematic ten-slot model: seven original binary source bits are stored unchanged; three additional slots contain arbitrary Boolean summaries of a **common rank-four affine projection** of the source. The projection must carry the entire dependence of all three stored summary functions; this is **not** a claim about only their nonlinear remainders after arbitrary affine terms are removed. The late query is any exact source parity. The decoder has arbitrary free computation and adaptive addresses, but only three addressed bit reads.

If this bank can answer every query, its summary map from the **16** control words to the **eight** three-bit labels must assign **exactly two control words to each label**. Its collisions are a perfect matching, not arbitrary piles. Furthermore every matched pair must use an allowed direction determined by the three-dimensional kernel W of the common projection. Of **816** normalized W dictionary profiles, **187** have *no* allowed collision direction and are therefore impossible outright. For the others the allowed sets contain 6–9 of the 15 nonzero directions, and not every matching on them is claimed feasible. All pairs also cannot share a single direction: the summary would then factor through the rank-three quotient already ruled out in [2392dfc](https://github.com/20171806011/EM-FloatFormer/commit/2392dfc870424670a201ffab0d05a36ffa0bd490).

The hypotheses do not cover general 4→3 correction of an affine bank that varies outside the control fibers, nor arbitrary ten-slot encoders. The unrestricted threshold remains unresolved.

## Why a third control sharing a summary is impossible

Write x∈F₂⁷, let W be the three-dimensional control kernel, and let H={q : wt(q)≥4}. Every successful read path for q∈H must read an additional slot. Otherwise the entire path is fixed by ≤3 **raw** bits, and flipping an unqueried active coordinate of q leaves that path unchanged but reverses its answer.

Fix a complete summary label l. Supply answers to all summary reads from l, without spending a raw read. Cut the resulting raw-only tree off after two raw reads, completing unused paths arbitrarily. It still answers exactly at **every source word with this label**, since on each of those words at least one original probe was a summary, and no more than two were raw. This truncation is important: it does not claim at most two raw reads on synthetic words with an inconsistent label.

If two distinct control points have label l, their union of source fibers is an affine four-flat x₀+V, with V=W+⟨d⟩ for a representative d of their nonzero control difference. Restrict the seven raw coordinate forms to V to get a projection dictionary. Write P(q)=q|V and, for p∈V*, let

```
R(p) = {r∈F₂⁷ : wt(r)≤2 and P(r)=p}.
```

- If R(P(q)) is empty for some q∈H, the truncated raw two-tree cannot equal q on the flat (the raw degree-two Walsh expansion has no contribution at P(q)). Such d is **forbidden**.
- If R(P(q))={r}, the affine-flat unique-Walsh lemma forces the entire completed raw tree to be the character r up to its sign on x₀. In detail, exact equality on the flat fixes a single full-cube Walsh coefficient of the Boolean raw tree at magnitude one. That forces it to be exactly that signed character on **all** raw words. This uses the exact uniqueness of the physical raw mask, including the empty mask where relevant; repeated probes cancel and do not make a new mask.

Consequently every x sharing l must obey the affine constraint (q+r)·(x−x₀)=0 for each of these unique witnesses. We do not require the raw tree to agree with the original reader off its valid label class. It agrees **on** that whole class by construction, so each of the resulting global-character constraints applies there.

**Finite span claim.** For every direction that passes the nonempty short-representative test for all q∈H, the contrasts q+r from the singleton R(P(q)) cases span V⊥. Thus the conjunction of their constraints forces every x that shares l to lie in x₀+V. A third distinct control point does not belong to the original two control points defining that flat and is ruled out. As 16 words have to use 8 labels and each label can occur at most twice, all labels occur exactly twice.

## Direction census and use with a grader

Choose three independent raw coordinate restrictions on W, move them first, and choose coordinates of W* so they are masks 1,2,4. The other four columns assign each of the three W coordinates one of 16 four-bit row types. Jointly permuting the three basis slots and the W* basis preserves raw Hamming weights and the test. It is therefore enough to check C(18,3)=**816** sorted row-type multisets. In that normalization a representative of a direction modulo W has raw bits 0,1,2 zero and bits 3,4,5,6 given by the four-bit nonzero direction d. Enlarge the W projection dictionary by one row using this representative. This gives **12,240** separate W/d tests, rather than another check of the previous unique-pair condition.

| Allowed directions in one W profile | W profiles |
|---:|---:|
| 0 | 187 |
| 6 | 220 |
| 7 | 136 |
| 8 | 225 |
| 9 | 48 |

All **4,504** allowed profile/direction combinations have contrast span dimension three, the full V⊥. Profile counts are canonical enumeration shape counts, not population probabilities or counts of raw ordered matrices.

`directions.tsv` lists each sorted row triple, its seven raw W columns, and the allowed direction mask set. To use the original controls of a candidate directly, without normalizing its dictionary, run:

~~~sh
python3 -B verify.py --controls MASK0 MASK1 MASK2 MASK3
~~~

Each argument is a seven-bit dot-product mask, in the order of control bits from least to most significant (decimal or 0x notation). Output `missing q` certifies that no collision can have that difference, and `pair-only [(h,q,r),...]` gives a basis of contrast witnesses h=q XOR r. The actual perfect matching must use only permitted differences, and equality of complete labels for three or more control inputs is always forbidden regardless of controls. As a separate illustration, the independently searched table `[0,5,7,6,7,2,2,3,4,7,3,1,2,1,1,3]` cannot be an all-query solution because labels 1, 2, 3, and 7 occur three times each; the new theorem does not decide its exact number of answerable queries.

## Verification boundary

- New `Collision.lean` kernel-checks the truncated raw tree's depth and correctness on every valid source label, the high-path budget arithmetic, the forced affine constraint for all same-label rows under a singleton short-preimage premise, and the final 16-in-8 pairing count. The generic unique-character theorem and tree definitions are in unchanged dependencies `AffineRadius.lean`, `Germ.lean`, and `Probe.lean` from the preceding work.
- `Directions.lean` executes the full 816×15 integer/span check independently of Python, and kernel-checks a concrete no-direction profile. `verify.py` separately computes the short-mask lists and checks actual kernel-set equality, not just its cardinality. The exhaustive general dictionary normalization and finite census are written plus reproducible execution, **not** claimed as an end-to-end universal Lean theorem.
- No use of `native_decide`, proof placeholders, measurement, or measured energy claims.

~~~sh
set -euo pipefail
lean --trust=0 -DwarningAsError=true -o AffineRadius.olean AffineRadius.lean >/dev/null
LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o Germ.olean Germ.lean >/dev/null
LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o Probe.olean Probe.lean >/dev/null
LEAN_PATH=. lean --trust=0 -DwarningAsError=true Collision.lean | cmp - lean-collision-axioms.txt
lean --trust=0 -DwarningAsError=true --run Directions.lean | cmp - lean-directions-check.txt
python3 -B verify.py | cmp - exact-check.txt
python3 -B verify.py --tsv | cmp - directions.tsv
sha256sum -c SHA256SUMS
~~~
