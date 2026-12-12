# Scope and verification

## Relationship to earlier work

The [root-only pricing result](https://github.com/20171806011/EM-FloatFormer/blob/a809e5d189d82baf6e90743f9317cbabb53a5d42/research/causal-root-exposure/README.md) assumes all receipt probabilities positive. Its clipped responses, headrooms and descent are adapted here. With holes one must keep zero-weight members for the response comparison and drop them for reports. The added conclusions are the exact mixed-support rule, pairwise-to-group theorem for arbitrary finite depth, and finite graph and receipt realizations. The [earlier forced-start test](https://github.com/20171806011/EM-FloatFormer/blob/16b834a3872460aaa79d312795cd6aac3b287744/research/causal-economic-signature/README.md) uses a stronger evaluator; it does not license entry into counterfactual subtrees in this problem.

[Active-evidence amplification, function-compression discussion](https://github.com/20171806011/EM-FloatFormer/blob/b58ea39b663e0f4e091f55098d44ae30c7ecda95/research/causal-active-evidence-amplification/MODEL.md) already explains graph coloring for partially specified deterministic answers at zero measurement horizon. No priority claim is made for graph coloring, partial answer tables or biclique covers. The new test here permits arbitrary finite adaptive purchases under an explicit all-price decision contract. The receipt-count comparison requires the narrower fair, perfect-to-the-informed-observer model in [TAGS.md](TAGS.md).

No result here asserts the same criterion under arbitrary losses, approximate performance, fixed or dependent tariffs, hidden state-dependent menus, finite later registers, hard per-path constraints or unrestricted post-composition. All histories are legitimate inputs at one cut. These examples do not estimate a physical kernel or demonstrate sensor performance.

## Lean coverage

Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and [mathlib snapshot](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Namespace `Holes`. The earlier positive-support definitions and proofs were adapted in this standalone source, not imported as black-box characterizations. Counts below are reports, **not** counts of novel results.

| Module | Named theorems | Scope |
|---|---:|---|
| Mechanism | 36 | Basic stop and price calculus, nonnegative stochastic rows, conditional loss, legality only on positive-probability receipts, strict threshold isolation. |
| Cutoff | 30 | Clipped comparison with nonnegative weights, identifying positive slopes, charge splitting, action and one-child tests. |
| Recursion | 21 | Suffix optimality on support, propagation of all clipped responses, construction of valid policies without impossible-branch obligations, `exact_frame`, `root_iff`. |
| Compatibility | 18 | `group_iff` for arbitrary proofs, `economic_pairs`, individual attainability, loopless symmetric conflict graph, `coloring_iff` for every deterministic encoder, `wildcard_iff` and `shared_slope`. |
| Tags | 20 | One-read clash characterization, normalized row construction, support and fair-bit identities, equivalence `receipt_iff` for any finite tag type. |
| Representation | 17 | Conversion to bicliques, two-column padding, realization of every finite graph, matching plus isolate construction, injection lower bound `matching_lower`, two colors necessary and sufficient with a nonempty matching. |
| **Total** | **142** | All named theorems have checked axiom reports. |

Formal statements use common finite action and receipt types at internal nodes. A group is an arbitrary subset with an anchor member, not a prior. A policy is a public-trace script chosen for a full tariff; the theorem does not require the anchor to be the true history. The placeholder outputs on a purchase do not count as terminal claims. The formal color statement compares assignments to any type of names, not a library graph-coloring algorithm. Signed covers and graph representations are propositions on finite label types, with an explicit cardinality inequality for the matching lower bound.

**Written steps.** Identifying the minimum number of names with a chromatic number or cover minimum, minimizing over tag alphabets, the fixed-bit generative interpretation of the balanced rows, the elementary small examples including the fixed-quote negative control, the finite-group private-lottery argument, and the all-tariff geometry of the oracle are not packaged as separate Lean declarations.

[verify.sh](verify.sh) rebuilds from source in a temporary directory with `--trust=0 -DwarningAsError=true`, checks every axiom report against `propext`, `Classical.choice`, `Quot.sound` and replays each local module with `leanchecker -v`. [LEAN.txt](LEAN.txt) records the ordinary pass. `--fresh` additionally runs `leanchecker --fresh -v Replay` over all transitive imports.

## CPU verification

[oracle.py](oracle.py) uses exact fractions and integer arithmetic. It compares the recursive condition to an independent complete-plan method adapted from the root-only audit:

1. Enumerate every deterministic stop/buy shape, following all public receipt slots. For each member, its bill at optimal conditional forecasts is affine in the tariff vector: the weighted terminal risks plus the fee for each purchase multiplied by its reach probability. The direct method uses **no** Bellman recursion for optimal values. At a zero-reach stop it imposes neither forecast nor witness constraints, including when an earlier receipt on that path is impossible.
2. A shape is eligible only if all positive-reach members at each reached stop have one forecast and an intersecting witness menu. Strict propriety is essential. If no shape is eligible, common optimality fails. Otherwise compare the minimum summed bill over eligible shapes to the sum of individual minimum bills. The difference is nonnegative, and zero exactly when one eligible shape attains every informed optimum. Recorded `gap_exact_reports` values only quantify this comparison at one failing tariff, not the regret of arbitrary approximate reports.
3. It suffices to check vertices of the unit tariff box subdivided by **both** the individual and the eligible summed bill-equality hyperplanes. On each closed cell both minima are affine. The code uses integer cofactor determinants to enumerate all intersections of enough independent planes, retaining those in the box. This includes tied boundaries and is not a price grid.

A second combinatorial check examines every labelled simple graph on one to five vertices, **1,099 graphs**. All $3^n$ ternary columns are considered; columns crossing a nonedge are disallowed. Exact bit-mask set cover minimizes ordinary edge coverage and, separately, edge plus both-sign incidence coverage. Domination pruning only removes a mask contained in another equally priced allowed mask. For each optimal signed code the program constructs balanced probabilities, checks fixed-bit calibration, and independently compares plan eligibility to graph independence for every nonempty subset: **32,767** cases and **98,301** vertices. It also solves minimum cover over the directly feasible subsets to count old names. The tag count exceeds the ordinary biclique number by 0, 1 and 2 in 1, 710 and 388 graphs respectively.

The separate support and dynamics audit has **584** subset cases and **22,413** vertices, including three purchases, changing targets, dead actions, a positive-slope conflict, and the missing-versus-positive proof example. Every test agrees with the direct oracle. Exactly one tested group passes all its pairs but fails jointly: the binding-proof triple with $e=1/128$. [EXACT.json](EXACT.json) records the results and small witnesses. The verifier checks the manifest and byte-compares the regenerated CPU and ordinary Lean outputs. These counts describe finite deterministic tests, not frequencies under a population model.
