# Internal checks and proof boundary

Reproduction uses Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, both pinned by [the predecessor workspace](https://github.com/20171806011/EM-FloatFormer/blob/17b1c3ae7463493b89ad7b158db8e18ab64d3c4f/research/m2_dec08/lake-manifest.json). Two modules, 14 declarations, are compiled with warnings as errors and independently replayed with `leanchecker -v`. The [actual log](LEAN_CHECK.txt) prints the entire axiom output: only `propext`, `Classical.choice`, and `Quot.sound`. No declaration is deferred with `sorry`.

|File|Actual Lean scope|Written scope|
|--|--|--|
|[HalfShift.lean](HalfShift.lean), 6|Measurability of the exchange; exact interval preimages under translations; equality of the actual pushed-forward real Lebesgue measure on an interval; closure under finite sums of preserved measures; exact query/action relative gap with either orientation|Instantiating each interval exchange for measurable source/seed-dependent schedules and coupling two copies of the real noise experiment; the retained-set Gaussian/curvature argument and target-pair Jacobian.|
|[PieceBudget.lean](PieceBudget.lean), 8|Global reciprocal/tangent on all strictly positive slopes; sum over arbitrary surviving pieces (no slope cap); weighted L¹ comparison via Bochner integrals; finite telescoping variation; conditional and averaged variance floors; exact scalar closure and all binding power exponents|Combining Gaussian scores, inherited Fourier/Schur bound with the per-message piece partition, risk transfer, Markov/tails, and asymptotic exponent inference.|

No claim of a full continuous theorem inside Lean. Independent [exact-rational Python checks](check.py) cover finite piece budgets, high-slope and weighted cases, conditional partner permutations on multiple different partitions, and exponent arithmetic. They are checks, not a substitute for the continuous written proof.

To reproduce from the pinned ancestry and a working Lean toolchain:

~~~sh
cd research/m2_dec08
lake exe cache get
cd ../m2_piecewise_score
sh replay.sh | cmp - LEAN_CHECK.txt
python3 -B check.py | cmp - CHECK.txt
~~~

Set `M2_MATHLIB_DIR` to a separate checkout of the pinned Mathlib with its dependency cache to reproduce without relying on the sibling build directory.
