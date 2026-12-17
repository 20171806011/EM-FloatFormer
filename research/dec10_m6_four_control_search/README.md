# M6 four shared controls: routing works, but these candidates do not close the gap

The [previous round](https://github.com/20171806011/EM-FloatFormer/commit/2392dfc870424670a201ffab0d05a36ffa0bd490) excluded three shared linear controls. Its routing witness did not require the *whole summaries* to have a common low-dimensional projection. Here all three summary cells, including any affine term, are functions of four specified linear controls. The seven raw cells remain systematic. The model asks for exact parity after storage, with at most three binary cell reads.

| Whole-summary bank | Adaptive / fixed queries | Maximum whole-word affine agreement | Important limit |
|---|---:|---:|---|
| Coordinate gates plus third table | **71 / 65** | **56/128** | Not balanced two-to-one; collision menu empty |
| Same first two gates, third replaced by 0 | 71 / 65 | 72/128 | Fails old global ceiling |
| GF(4) product on coordinate controls, with third 0 | 64 / 64 | 56/128 | Passing old ceiling is not sufficient for adaptive benefit |
| Mixed linear controls with balanced third table | **78 / 66** | **64/128** | Passes the new balanced collision-direction test; fails old saturation |
| Pinned affine ten-cell reference | 120 / 120 | 128/128 | Higher total than any displayed example |

Four shared controls can support adaptive advantage even for some questions the pinned affine bank cannot answer. The strongest candidate passes a new structural test but fails an earlier necessary condition. No candidate increases total coverage over 120 or decides the general 10-or-11 question.

## 1. Strictly subcritical coordinate controls, six adaptive-only masks

Let a,b,c,s be raw bits x0,x1,x2,x3. Set h=a⊕b⊕c, u=ab⊕c, v=bc⊕a, and store f0=h⊕su, f1=h⊕(1⊕s)v, f2=w(a,b,c,s) in slots 7,8,9. With (a,b,c,s) in low-to-high order, F=f0+2f1+4f2 is:

    [0,5,7,6,7,2,2,3,4,7,3,1,2,1,1,3]

After reading s (slot 3), read f0 if s=0 or f1 if s=1; the answer is h. This solves mask 7 in two reads, or mask 15 by XORing s at no extra read cost. Either query can be XORed with one extra raw bit, giving 23,31,39,47,71,79. Each of the six has an incompatible pair of sources with identical readouts for **every** fixed triple of slots. Masks 15 and 79 are absent from the specified affine reference; 79 is adaptive-only at depth three for this bank.

On the 16 controls, no three-output affine fit matches more than seven entries, and one attains seven. Fixing x4,x5,x6 converts any full-bank comparator to an affine fit per control slice; keeping all raw slots and extending the attaining fit yields exact global agreement 56/128. On a control hyperplane the bound is at most seven of eight (extend a local fit); on any other source hyperplane every control has an equally sized fibre, so the prior local threshold 56/64 is also respected. Yet labels 1,2,3,7 each occur three times; the code is not balanced. The new collision menu for these coordinate controls is empty; even without that condition, a query involving all three outside raw bits and a nonzero control parity cannot fit in three reads.

## 2. Mixed controls: genuine adaptive gain, but an explicit saturation failure

Change h to a⊕b, u=ab⊕c and v=(a⊕b)c⊕a. Use the following whole-control masks in low-to-high order:

    (15,64,20,32)
    F = [0,1,7,2,4,7,1,6,4,3,3,5,5,2,6,0]

Thus s=x5, b=x6, a=x0⊕x1⊕x2⊕x3, c=x2⊕x4. After reading s, choose slot 7 or 8 as above to obtain h. Mask 79 is h (adaptive two reads, also fixed three), 15 is h⊕x6, 107 is h⊕s⊕x2, and 127 is h⊕s⊕x4. These last three require adaptive choice at depth three. Full coverage is 78/66, with pinned affine misses 15,79,107,127 recovered; adaptive-only masks are 15,47,71,75,77,78,95,103,107,109,110,127.

Every label occurs twice. Collision directions {3,7,9,12,14,15} belong to the companion structural filter's allowed set {3,6,7,9,11,12,13,14,15} for this projection. But the previously established saturation criterion excludes full coverage. An affine fit with control parameters (11,14,29), where bit 4 encodes its offset, agrees on 8 of 16 controls or 64 of 128 stored words. Its slope dictionary is (1,2,4,8,16,32,64,111,116,59). Agreement sign (positive on matches) has Walsh numerator −32 at raw mask 64. Both 23 and 87 are missing from that affine dictionary and differ precisely by 64. That is forbidden by the [earlier saturation theorem](https://github.com/20171806011/EM-FloatFormer/commit/e5849168f8585a83c109153e67bf9664bfb8aeb4).

## Bounded search and controls

- For the first two gates in §1, quotient third-output complementation by w(0)=0: 32,768 tables. Exactly 32,704 have three independent nonlinear directions modulo affine functions; 22,080 of those have fit ≤8/16 and 768 have fit ≤7/16. All 768 attain 71/65.
- For §2's first two gates, each pair of outputs has four preimages. Choose two per pair for w=1. Modulo complement there are 648 tables; 644 have three independent nonlinear directions. Of those, 340 have fit ≤8/16, none ≤7/16. Pure coordinate control has no allowed collision direction, so none of the 340 can pass there. On **the specified mixed projection**, 16 pass the allowed-direction filter, and **all 16** have explicit saturation obstructions. This does not exclude other four-control gates or projections.
- The GF(4) product comparator uses table [0,0,0,0,0,1,2,3,0,2,3,1,0,3,1,2]. Both it and the strictly subcritical routed bank agree at most 56/128 with any affine fit, but only the latter benefits from adaptive reading.
- The C++ coordinate count is exact: if k selected coordinates lie outside the four controls, every correct path must read those k raw bits. Fixing those coordinates to constants leaves a tree of depth ≤3−k after removing outside reads. Conversely a control tree extends by those k raw reads and XOR. The same holds for fixed addressing. Thus the full count is N3+3N2+3N1+N0 for local counts Nd. The Python oracle directly checks 128 rows without this reduction; the mixed example uses only the full oracle.

## Lean and reproduction

FourControls.lean kernel-checks seven positive routes on all 128 rows, impossibility of fixed triples for six of those (720 incompatible pairs), plus the exact 7/16 affine cap on controls using a proved pair prefilter. Mixed.lean kernel-checks four positive routes, the doubleton multiplicities, collision membership in the stated menu, and its explicit saturation witness (64 matches, missing 23/87, Walsh numerator −32). The companion result derives the menu. The affine lift and full coverage counts are not end-to-end Lean proofs; the family enumerations and the 16-case rejection are exact CPU runs.

~~~sh
set -euo pipefail
g++ -O3 -Wall -Wextra -std=c++17 search.cpp -o /tmp/emff-m6-four-search
/tmp/emff-m6-four-search | cmp - search.txt
/tmp/emff-m6-four-search balanced | cmp - balanced.txt
python3 -B verify.py ../dec10_m6_candidate_grader | cmp - independent.txt
python3 -B saturation.py | cmp - saturation.txt
lean --trust=0 -DwarningAsError=true FourControls.lean | cmp - axioms.txt
lean --trust=0 -DwarningAsError=true Mixed.lean | cmp - mixed-axioms.txt
sha256sum -c SHA256SUMS
~~~

No measurements, GPU, native_decide, or proof placeholders.
