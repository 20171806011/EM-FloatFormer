# M6: two new obstructions to ten-slot, three-read exact parity

**Context.** Cache seven independent bits in ten physical binary slots before an arbitrary exact parity query is known. A reader adaptively accesses at most three slots and otherwise computes for free. The [previous result](https://github.com/20171806011/EM-FloatFormer/commit/c72b9e6771f456e8d7c84f28c53aa647b762fb76) excludes one arbitrary nonlinear correction direction and caps agreement with any affine comparator at 64 of 128 source words. A two-direction correction means an affine bank plus `v f(x) + w g(x)` over F₂ for fixed physical slot masks v,w and arbitrary Boolean functions f,g. Two directions are not ruled out in general.

**New results.** (1) On *every* six-dimensional affine source hyperplane, a viable encoder agrees with *each* affine fit there on at most **56 of 64** entire stored words. The remaining half of the bank is unconstrained. (2) At equality in the old 64/128 global test, the Walsh spectrum of disagreement with the comparator may not translate any parity missing from the corresponding affine dictionary into another missing parity. This second result excludes an explicit, injective **two-direction** bank that passes the old global test. Neither result alone closes the unrestricted 10-or-11 gap.

## 1. 57 agreements on a half force the wrong kind of reader

Use affine coordinates x on a six-dimensional source hyperplane, and write the comparison bank there as A x + b. Every short physical mask J (a subset of at most three addresses) induces a face query AᵀJ and the offset b·J. For any adaptive exact reader, complete illegal transcripts arbitrarily to get a total x↦±1 decision tree on the physical 10-cube. As a function on this cube its Walsh expansion has degree ≤3. Moreover, every coefficient is a multiple of **1/4**. The indicator of negative leaves is a sum of indicators of disjoint transcript faces, each a product of at most three bit tests; its coefficients are in (1/8)Z, and the Boolean sign function is one minus twice that indicator. The Lean proof expands an arbitrary integer-valued leaf map and then applies `1−2·indicator`, so covers early leaves and repeated addressed bits.

For a face parity q, the correlation of the tree against q on A x + b equals a sum of the physical-cube coefficient(s) of the short preimages of q, with signs set by b. There are two original full-space queries restricting to q (up to a known constant sign on the face); normalize their reader outputs so they coincide there and disagree on the other half. If the actual bank agrees with A x + b at 57 or more points, each normalized reader has correlation at least (57−7)/64 = 50/64 > 3/4 on the comparison half. If q has zero short preimages there is no such correlation. If q has a unique short preimage J, the correlation is a *single signed coefficient*. Its magnitude exceeds 3/4, so the 1/4 granularity and Boolean bound force magnitude one. This forces each complete reader to equal the same signed Walsh character on **all physical words**, contradicting the two full-space queries' opposite values off the face.

Thus the affine comparison dictionary on a half would require two distinct short physical masks for *each* of its 64 induced parities. A complete finite census says this cannot hold:

- If the ten masks have rank below six, they miss a face parity. Otherwise select six independent slots and change query basis to make them the six singleton masks.
- The four extras assign each axis one of 16 four-bit row types. Source-axis permutations preserve every representation count. There are C(21,6)=**54,264** sorted multisets to check. Repeated masks at different addresses count as different physical masks.
- **22,948** miss a query; **31,316** cover all queries but have a query with just one short preimage. **Zero** double-cover. In the explicit bank (1,2,4,8,16,32,63,48,16,32), q=3 has a unique two-slot representative despite every parity being covered; checking only three-slot representatives would miss the argument.

### Strictness beyond the old global bound, without claiming a rank-two separation here

A bank affine on 64/64 points is *already* ruled out by the old bound: extend its slope normally to match at least one extra point. The new 56 cap is strictly stronger for unrestricted banks. For an explicit all-old-tests witness choose source bits (s,z), where z=(u,v) is indexed by two GF(8) elements. The first six stored bits equal z. On s=1 use four extra bits D(z) given by uv, with the 15 zeros of the product (in numerical z order) split into seven with extra word 0, seven with word 8, and one reassigned to word 9. Nonzero values 1 through 7 occur seven times each. On s=0 the extra word is 0 except on the seven z with D(z)=0, where it is 15. This is injective; its s=0 comparator (z,0) matches 57 points.

Any affine bank identical to (z,0) on the whole s=0 half differs from it on s=1 by a fixed output offset; it can match at most seven additional points. Any different affine bank agrees with (z,0) on at most 32 points on s=0, so agrees with the actual bank there at most 39 times. On s=1 its first three extra bits match uv on at most 15 points: each of the seven nonzero scalar components of uv has Walsh magnitude 8 at any linear source mask, so the three-output agreement count is ≤(64+7·8)/8=15. One point was changed in these three bits, giving an upper bound of 16 on s=1, for a total ≤55 in this second case. The actual maximum over affine fits is 64. For a rank-two perturbation, **do not** use this witness or sell the 56 cap as a new separation by itself: 57 agreements imply the affine fit matches the baseline modulo the correction space on the entire half, and one can choose a normal extension preserving that projected baseline, matching at least 16 of the other 64 via a fixed correction offset. This already violates the old global bound.

## 2. Missing-query translations: a genuinely new rank-two obstruction

Let an arbitrary candidate E agree with an affine B at exactly 64 of 128 source inputs. Let M be the missing parities of B, i.e. those with no representation as XOR of ≤3 columns, and let H(x)=+1 on matching cache words and −1 on nonmatching words. For each q in M, apply E's putative correct read tree to B. Its correlation against χ_q on B is exactly zero by the affine tree lemma, hence it is correct at exactly 64 inputs. The matching words already account for all 64, so on B the reader is **exactly** χ_q H, not just correlated with it. Therefore every nonzero Walsh component u of H gives a nonzero correlation with q+u, which must be reachable by a short XOR in B. In set terms, `M ∩ (M+u) = ∅` for each u in the support of H. The common constraint across missing queries uses the full pattern of agreements, not only their number.

Strict rank-two witness: choose the baseline column masks `[1,2,4,8,16,32,64,85,102,120]`, and XOR two correction bits into the slots with masks 85 and 102. Interpret their pair as the integer table
```
F = [1,2,0,1,0,0,0,1,0,3,0,2,0,0,2,3]
```
indexed by the four source bits at positions (2,4,0,1), least significant first. The systematic seven slots are untouched, hence the bank is injective. Each of the three nonzero scalar combinations of the two corrections is non-affine, so the correction rank is exactly two, even modulo affine functions. With the three other source bits fixed, an affine comparator for those two slots reduces to one of 1,024 pairs of affine Boolean functions on four bits; their best fit is eight of 16, attained by zero. Therefore the entire bank passes the old global bound, attaining exactly 64 on the given baseline. But the baseline has two missing queries 15 and 27, and H has coefficient −32/128 at u=20=15 XOR 27. By the new condition this bank cannot work. This is an obstruction at a boundary point of the old test, not a claim to exclude all rank-two encodings. Those with strict global inequality require a different argument.

## Verification boundary and reproduction

- `Germ.lean` kernel-checks the arbitrary-output Walsh expansion, moment identity, exact unique representative theorem, three-read quarter quantization, the 56 cap under its unique-query premise, the forced comparison run at global saturation, and the shared missing-query restriction. These theorems handle adaptive Boolean trees, including early leaves and repeated reads. `AffineRadius.lean` is unchanged from the previous round and included as a dependency.
- The passage from physical words to full 10-cube total trees, the finite census normalization and list-to-subset cancellation, and the no-representative case of the local bound are written reductions. The 54,264-profile census runs in Lean and in Python independently, but is **not** a kernel proof of the exhaustive canonical enumeration. The explicit full-coverage/single-witness bank is kernel checked.
- `Witness.lean` kernel-checks the rank-two witness’s two missing masks, half-agreement count, and nonzero discrepancy Walsh numerator. The 1,024 affine fits and the GF(8) local witness numbers are checked by `witnesses.py`. The affine fit bound, modulo-affine interpretation, and injectivity reductions are as above; no axioms are postulated and no `native_decide` is used. No measurements or energy conclusions.

~~~sh
set -euo pipefail
lean --trust=0 -DwarningAsError=true -o AffineRadius.olean AffineRadius.lean >/dev/null
LEAN_PATH=. lean --trust=0 -DwarningAsError=true Germ.lean | cmp - lean-axioms.txt
lean --trust=0 -DwarningAsError=true --run Census.lean | cmp - census-check.txt
lean --trust=0 -DwarningAsError=true Witness.lean | cmp - witness-axioms.txt
python3 -B verify.py | cmp - exact-check.txt
python3 -B witnesses.py | cmp - witnesses-check.txt
sha256sum -c SHA256SUMS
~~~
