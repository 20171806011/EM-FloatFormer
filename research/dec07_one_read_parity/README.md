# Every pair is separable; one late coordinate read still leaves nearly n bits to cache

## Model and result

The encoder sees x in F₂ⁿ and transmits a fixed-length b-bit message before knowing the query. The query q in F₂ⁿ asks for the parity q·x. The decoder knows q and the message, may read **at most one original coordinate** xᵢ, and must answer every (x,q) exactly, with unrestricted remaining computation. Resolution, source distribution and quantum or noisy reads are not part of this model.

**Exact optimum: b = n − floor(log₂(n+1)).** Moreover, every encoder achieving this bound must partition the cube into affine k-flats for k = floor(log₂(n+1)). The affine directions need not be the same across cells. In each such flat the original coordinates, restricted to its direction space, must include every nonzero linear functional.

For n=7, three bits of the state can be deferred, but four must be cached. For n=1,023, exactly ten can be deferred and 1,013 must be cached. For every pair x ≠ x′, some coordinate separates them. Thus a graph with an edge only when **no** coordinate could separate the pair has no edges, yet the memory requirement is nearly n. This does not contradict the classical fixed-side-information characteristic graph: here the action for a message and query must work for the **whole** message cell.

## Written proof

Fix a nonempty cell S and s₀∈S; let W be the span of x+s₀ over x∈S, and d=dim W. Normalize the restriction of any parity to S by subtracting its value at s₀. Every functional on W extends to an ambient parity (extend a basis of W to a basis of F₂ⁿ), and two functionals on W inducing the same normalized cut on S agree on its spanning set {x+s₀}. Thus S has exactly 2ᵈ distinct normalized cuts from the parity queries.

A one-bit decoder's answer is constant, the bit itself, or its complement. Hence on S, the only realizable normalized cuts are zero plus the n normalized coordinate cuts. Consequently 2ᵈ≤n+1 and |S|≤2ᵈ≤2ᵏ. Covering 2ⁿ states requires at least 2ⁿ⁻ᵏ cells. For equality, all 2ⁿ⁻ᵏ cells must have size 2ᵏ, so each equals its own affine span and the nonzero cuts must all occur among the coordinates. This argument allows arbitrary nonlinear encoders.

For achievability, form an n×k binary matrix B whose rows contain every nonzero k-vector once, with zeros in spare rows. The image W of B has dimension k because all unit rows occur. Partition F₂ⁿ into cosets of W; cache the coset label, b=n−k bits. With canonical representative a and unknown t, x=a+Bt. On query q compute w=Bᵀq. If w=0, output q·a. Otherwise choose the row i equal to w. One coordinate read gives xᵢ+aᵢ=w·t, so output q·a+xᵢ+aᵢ.

For comparison, if the single coordinate must be chosen from the message **before** q, every answer taken together must recover x; each message can contain at most two source states. Sending n−1 bits and always asking for the remaining bit is tight for n≥1. If the apparatus can directly read an arbitrary requested parity rather than only coordinates, the cache can be zero. Counting observations without specifying *what can be observed* misses these separations.

### More than one read on an affine cell

On a fixed affine cell a+W and a fixed query, even an adaptive exact coordinate decision tree of depth ℓ can be replaced by a nonadaptive selection of at most ℓ coordinates. Choose any reachable leaf, and let J be the coordinates on that path. For w∈W with all wⱼ=0 on J, adding w to the leaf's starting state follows the same path. The target parity must therefore vanish on the common kernel, which says its restriction to W is in the linear span of those coordinate restrictions. Consequently reading J nonadaptively and XORing the selected bits (with the known offset) works on the whole cell. This does not rule out adaptivity advantages for nonaffine cells, noisy reads, or other query families.

## Verification and related work

The Lean file proves the single-bit normalized-cut rule, the injection of distinct cuts into assigned slots, parity bilinearity and the transpose identity, simplex-image decoding identities, pairwise separation, log₂ budget arithmetic, and the indistinguishable-path obstruction. The general finite-space basis-extension/cardinality argument, global coset enumeration and span/annihilator implications above remain a **written proof**, not a fully formalized end-to-end Lean claim. Exact Python additionally checks every nonempty cell for n≤4 and every source/query pair for the explicit encoder at n≤10, including the maximal-cell condition.

Connection to [Witsenhausen, *The zero-error side information problem and chromatic numbers*](https://ieeexplore.ieee.org/document/1055607/): the fixed-side-information formulation differs from selecting one coordinate using a cell label and late query. The positive construction uses the classical [binary simplex generator](https://ece.rutgers.edu/sites/default/files/2024-06/548%20Syllabus%20Error%20Control%20Coding%20Theory%20Emina.pdf#page=94). Related systematic data structure context is [*Systematic Data Structure Lower Bounds via the Query-With-Sketch Model*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.41/LIPIcs.CCC.2026.41.html), which discusses prefix parity and different probe bounds. This is a bounded calibration model for the project's memory/observation question, not a claim of literature priority or an RF/energy result.

```bash
# Lean 4.19.0, Python 3.12
lean --trust=0 -DwarningAsError=true OneRead.lean > /tmp/one-read-lean.log
cmp lean.log /tmp/one-read-lean.log
python check.py > /tmp/one-read-checks.json
cmp checks.json /tmp/one-read-checks.json
```
