# M6: rank-five summaries and the shape of a label

**Question.** Store seven raw Boolean source coordinates and three arbitrary Boolean summaries of one common rank-five affine projection. A parity is revealed only after storage. The decoder makes at most three addressed bit reads, adaptively and with unlimited computation. Every answer is required exact on all 128 source words. The unrestricted rank-five problem is **open here**. This note gives a structural constraint and a genuine rank-five counterexample to one tempting *sufficient* condition, not to the existence of a different successful bank. The [rank-at-most-four obstruction](https://github.com/20171806011/EM-FloatFormer/commit/cf608fc4b63c8308742a982d6c17e06d5269189f) is used only for the simple no-common-direction consequence below.

Write W for the two-dimensional kernel, C=F₂⁷/W for the 32 controls, and s:C→F₂³ for the complete stored label. An affine offset is absorbed into s. A raw coordinate has **zero type** if its restriction to W is zero, and **nonzero type** otherwise (three possible types). Call q high if wt(q)≥4. The first reduction, valid for all type multiplicities, concerns **giving the entire label for free**. It is necessary for the actual three-probe bank, not by definition sufficient.

## 1. The exact local two-read criterion

For any fixed label, the available source set A is a union of whole W-cosets. Every exact three-probe path for a high query uses a summary read: if it were all raw, flipping an unread support coordinate would reverse q without changing the path. Fix this complete label, simulate its summary answers without a raw cost, and truncate at depth two raw (arrange unreachable leaf values arbitrarily). The resulting two-read raw tree is exact on A; no assertion is made about any different label.

For any union A of W-cosets, a parity q has an exact two-read raw tree **iff** at least one of these holds:

1. On all of A, q coincides up to one fixed offset with a raw parity supported on at most two coordinates.
2. There is a zero-type coordinate i: on each of A∩{x_i=b}, the query coincides with a possibly different single raw coordinate or a constant, up to a sign/offset fixed on that branch. An empty branch is vacuous.

Both conditions give the stated raw trees directly. For necessity, if the reader starts with a zero-type coordinate the two depth-one subtrees give (2). No root and early stops are included in (1) and (2) via constants. If the first raw coordinate i is nonzero on W, fix just its answer zero. Every fiber in A has such an input, since a single w∈W with w_i=1 interchanges the sides. On the zero side the remaining tree computes a Boolean function of at most one raw coordinate x_j; any such function has the affine form a+βx_j (β=0 if the branch stops). Thus q+β x_j=a on that whole side. For a source x in the other side, apply this equality to x+w to get

$$q(x)=a+βx_j+(q(w)+βw_j)x_i.$$

The formula then holds on both sides because x_i=0 on the first side. It uses at most two fixed raw reads. This argument is valid even if the first answer would have selected an unrelated second coordinate.

If no raw coordinate has zero type, (1) alone is necessary and sufficient on **any** such A. More generally it is necessary and sufficient inside a cell refined by all zero-type raw values: zero roots cannot split that refined cell. For an affine hull of A with direction U, (1) holds exactly when q and a short raw mask agree on U. Indeed an affine linear parity relation holds on a set iff it holds on that set's affine hull. This gives the local criterion in terms of the whole class, not just pairs of controls.

## 2. No zero types forces four-point affine planes

If no raw coordinate has zero type and a label class in C has affine dimension at least three, the affine hull of its lift has direction U containing W and with dimension at least five. Restrict U to any five-dimensional linear subspace V. There is a high q whose restriction to V is **not** realized by a short mask. Here is a pure counting proof, valid for any V of dimension five in F₂⁷.

Let K=V⊥, so there are 32 cosets of size four, and short representatives number 1+7+21=29. If K contains a word of odd weight, choose a coset with no short representative. Exactly half of this coset is even, hence it contains an even mask of weight at least four. If K contains only even words, parity stays constant on each coset; the only odd short representatives are seven singletons. Their cosets cover at most 28 odd words. There are seven singletons and 22 distinct odd high words (the 21 weight-five and one weight-seven masks). At least one of the latter therefore has no short representative. This case matters: a missing restriction alone might only be represented by weight-three masks, so the high part is not proved by 29<32 alone.

Local exactness on the class would force a short representative on U, hence on V, a contradiction. Every label class therefore contains at most four controls. Since 32 controls must fit in eight labels, every label occurs exactly four times and each of its four-element classes is an affine plane. Any nonzero direction d contained in **all** eight plane directions would make s invariant under d, making it factor through at most four independent affine controls, ruled out by the pinned earlier result. So candidate plane directions must have trivial total intersection, not merely distinct labels.

These necessary conditions do not imply a global reader that can access its needed label information within the budget. As a further limitation when some raw types are zero, a full label can be split by one such raw coordinate before selecting a second one; the argument forces the dimension bound only on a refined class with its zero-type values fixed.

## 3. A genuine rank-five bank passing every local test

Mask convention: source coordinate i is bit 2^i (i=0,...,6). Take W=span(125,126)={0,3,125,126}. There are no zero raw types, with three multiplicities (1,1,5). The labels are the following sets of quotient representatives; the full source class includes their translates by all w∈W.

| Label | Control representatives |
|---|---|
|0|0, 5, 9, 12|
|1|17, 20, 24, 29|
|2|1, 4, 16, 21|
|3|8, 13, 25, 28|
|4|32, 41, 49, 56|
|5|37, 44, 52, 61|
|6|33, 36, 40, 45|
|7|48, 53, 57, 60|

Their directions are spans of (5,9), (5,17), or (9,17) in C, with trivial total intersection. The source-level period group of the summary is **exactly W** (checked on all 128 displacements), so there is no different choice of at most four linear controls through which this bank secretly factors. The label is nonlinear: s(1)=2, s(8)=3, s(9)=0 and s(0)=0, violating the affine identity.

All **512** combinations of high query and complete label meet the two-raw requirement exactly (independent CPU and Lean); among all 155 two-dimensional control directions for this W, 65 satisfy this local test and 90 do not (CPU census). Despite passing every local two-raw test, this 10-slot bank answers just **98/128** masks in real three-read depth, **34/64** of the high masks. In particular q=39 fails, also by kernel reduction. The exact reader oracle marks a state terminal iff the parity is constant on every remaining source; otherwise it tries every slot whose binary output splits that source set and requires both subproblems at depth d−1. Constant slot reads are never needed for a solution: skip them and use the known answer, with one more read still available. This recurrence is complete for adaptive exact trees. Passing a test supplied with a full label is weaker than physically addressing three bits.

## 4. Why the zero-root caveat is real

Use instead W=span(e₅,e₆), so x₀,x₁,x₂,x₃,x₄ are constant on each fiber. Let one label's class consist of the union A where **q = x₀ + x₁ + x₂ + x₃ equals x₁ when x₀=0, and x₂ when x₀=1.**

Read x₀, then the appropriate x₁ or x₂: exact. All 28 fixed raw pairs (including repeats) each have two members of A agreeing on those raw values but giving opposite q. Thus no fixed two raw addresses suffice, even with arbitrary nonlinear readout. This is a class-level example, not a bank for universal three-read access.

## Reproduce and scope

```sh
export MATHLIB_DIR=/absolute/path/to/built/mathlib4
bash verify.sh | cmp - LEAN_CHECK.txt
```

Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. `Root.lean` kernel-checks the nonzero-root flattening over any fiber shift, the unary Boolean and split converse, the two numeric capacity inequalities and the same-direction period lemma. `Witness.lean` kernel-checks nine finite statements including the complete local pass, exact period group, q=39 impossible under the exact recurrence and the incompatible pairs for every fixed two addresses in the zero-root example. Ordinary `by decide`, no custom axioms, placeholders or native evaluator. The affine quotient counting argument, full label/tree connection, exact oracle interpretation and external rank≤4 application are explicitly written bridges, not a claimed end-to-end Lean theorem. `census.py` independently counts all 128 global queries, the 155 plane directions and 23 classification profiles of rank-two annihilators as corroboration. No data, measurement, model host, or hardware claims.
