# Reproduction, formal scope, and neighboring results

## Reproduction

All material here is synthetic. No network, data download, external service, GPU, or paid dependency is used by the scripts.

```sh
bash verify.sh --cpu       # hashes + independent exact CPU replay
bash verify.sh             # also fresh outputs for each local module and checker
bash verify.sh --fresh     # also recheck the aggregate and all imports
```

Use Python 3.11+ and, for the latter two, Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and built [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with its dependencies. Set `M2_TOOLS` to the absolute directory containing `lean-4.36.0-linux` and `mathlib4`, or supply absolute `PATH` and `LEAN_PATH` entries. The scripts install nothing. Source hashes are in [SHA256SUMS](SHA256SUMS). The CPU and ordinary Lean records are byte-compared against [EXACT.json](EXACT.json) and [LEAN.txt](LEAN.txt). `--fresh` is an extra kernel check, not a cached success flag.

## What is proved

The validator compiles local sources in a temporary directory at `--trust=0 -DwarningAsError=true`, checks the axiom report of every named theorem against the allow-list `propext`, `Classical.choice`, `Quot.sound`, and replays each compiled module with `leanchecker`. [Replay.lean](Replay.lean) imports both endpoints transitively. **136 named Lean theorems**, in namespace `Reference`. The main implications are connected to actual machines rather than assuming those machines induce an admissible packing.

| Lean modules | Checked content |
|---|---|
| [Mechanism](Mechanism.lean), [Risk](Risk.lean) | Old likelihood, full support, posterior from the latent recursion, fresh-reference masses, normalized risk from raw joint losses, pointwise optimality and forced decisions. |
| [ReferenceGap](ReferenceGap.lean), [Dyadic](Dyadic.lean), [Necessity](Necessity.lean) | Passive risk identity, all digit blocks, density and `full_old_iff`, including arbitrarily accurate witnesses for the supremum. |
| [Writer](Writer.lean) | Machine interface, arbitrary suffix collisions, single-cut three-by-three encoding and `post_required` for any finite post alphabet. |
| [Residues](Residues.lean), [Packing](Packing.lean), [Separation](Separation.lean) | Realized continuation tests, inverse transform, reachable witness words, direct injection from paired indices to bins and machine names: `packing_bound`. |
| [Denominator](Denominator.lean), [Quadratic](Quadratic.lean) | Rational necessity for arbitrary finite pre alphabet and unrestricted post type, reduced-denominator lower bound, integer descent and finite-scale quadratic-irrational obstruction. |
| [Count](Count.lean), [Arrangement](Arrangement.lean), [Intercept](Intercept.lean) | Weak-sign planar count from interpolation, all suffix digit forms, affine thresholds and active-test sufficiency. |
| [Canonical](Canonical.lean), [Exact](Exact.lean), [TieFree](TieFree.lean) | Representative compiler, canonical minimality, `exact_iff`, finite passive `passive_iff`, no ties if $3\nmid d$, hence `optimal_width` in that regime. |
| [ShortCuts](ShortCuts.lean), [Contraction](Contraction.lean), [Law](Law.lean) | Short-test indexing and count, uniform trajectory and every-suffix mismatch bound, actual approximate machine, `matching_exact`, `approx_count`, `sqrt_obstruction`, `matching_approx` and explicit inversion constants. |

`Fits`, `FiniteRisk` and `PassiveRisk` use a post alphabet of exactly three names. Sufficiency uses those same three. The direct lower bounds `reduced_bound`, `exact_only_rational`, `packing_bound` and `sqrt_obstruction` do not assume three post names. `Works` is the per-word conditional excess inequality. `Rational` means a positive natural multiplier turns $w$ into an integer; `Reduced` picks the least such multiplier. The proof uses classical representatives, not a proposed numerical procedure for deciding rationality of a measured real.

The probabilistic specification starts from the finite sensor and latent-mass recursions in Lean. Their generative interpretation, physical permission to intervene, irrelevance of extra independent passive draws, and extension of the passive pointwise lower bound to randomized mixtures are explained in [MODEL.md](MODEL.md). There is no formal claim that real instrumentation supplies these kernels. The exact finite **numerical minima** below and all computer enumerations are independent CPU evidence, not Lean computations. No general theorem about randomized online widths, unknown prior minimax, measured analog precision or other analytic filters follows.

## Independent exact CPU check

[oracle.py](oracle.py) uses only integers, rational fractions, and signs of numbers $u+v\sqrt 2$ (opposite signs are compared by squaring integers). It neither parses Lean terms nor samples.

* **Raw joint check.** At seven accuracies, for each of the 341 words of length at most four, propagate the joint hidden masses while explicitly summing the ordinary hidden port. Enumerate all 16 response tables and the passive subfamily. Compare the optimum, gap, old likelihood, posterior, fresh reference and terminal policy to the formulas. This includes 24 tied receipt-question cells at $w=5/6$. A finite maximum can be strictly below the proven supremum.
* **Exact quotient by another construction.** For $w=a/d$ store four integers $s_{r,b}=\lfloor3d L_{r,b}\rfloor$. Initially all equal $\lfloor3d/2\rfloor$. Put $a_0=a,a_1=d-a$, and $B_0=B,B_1=1-B$. Then
  $$s'_{r,b}=\left\lfloor(s_{r,1-b}+3a_r A+3(d-a_r) B_b)/2\right\rfloor.$$
  This follows from flooring after adding an integer and halving. The selected bucket is $\lfloor s_{r,0}/d\rfloor$. Breadth-first closure starts at the initial tuple and includes every successor on all four letters. Each edge is checked against that state's independently propagated dyadic representative. The result is a finite complete writer. Partition first by current tables and then by (old class, classes of all four successors) until unchanged. At depth $k$ classes mean equality of all tables through suffix length $k$ by induction. Stability proves equality for all finite continuations. Thus the stabilized count is the canonical width, not just the number of floor tuples. The file stores 20 such computations and quotient digests. For $d\le5$ the quotient is cross-checked against raw latent enumeration through depth three.
* **Irrational, finite forced-width witnesses.** At $w=1/\sqrt2$ take the 256 four-letter histories. For each evaluate every continuation through depth four, mark reports forced by margins strictly greater than $8\varepsilon$, and greedily retain histories pairwise incompatible with all those already retained. Recheck a common suffix, receipt and question for each pair. At $\varepsilon=1/4096$ this gives 152 names and 11,476 witnessed pairs; at $1/65536$ all 256 survive, 32,640 pairs. These are lower certificates even for a horizon of eight; they are not general finite-horizon minima.
* **Irrational, actual writers.** Independently construct reachable representative tables by enumerating short suffix reports directly, not the intercept arrangement. For $K=4,8$ check each writer on all 21,845 words through depth seven. There are respectively 238 and 901 reachable names, with nonzero excess on 215 and 6 words. The worst value is recorded as $[u,v,D]$ meaning $(u+v\sqrt2)/D$. The all-word cap comes from the proof, not extrapolation of this finite run. Direct short-test signs form a possibly coarser partition than the Lean `view`, but enforce precisely the two invariants used in [the approximation proof](PROOF.md).

Selected tie-free widths from the CPU check:

| $w$ | current tables | reachable floor tuples | exact minimal online names |
|---|---:|---:|---:|
| $1/2$ | 3 | 24 | 13 |
| $3/4$ | 9 | 396 | 185 |
| $4/5$ | 9 | 717 | 325 |
| $45/64$ | 9 | 104,004 | 46,313 |
| $1$ | 9 | 9 | 9 |

For $3\mid d$ the oracle is conservatively labelled **canonical only**, even if a separate argument might exclude ties at particular weights. The label `lean_no_tie_condition` reports just the sufficient arithmetic criterion.

## Neighboring results and boundary of this claim

* [Unknown calibration](https://github.com/20171806011/EM-FloatFormer/blob/1a39f93611f9ec7a5e605023796e292effe2a240/research/dec09_unknown_calibration/README.md) already identified a controlled-equivalence obstruction and the value of a separate calibration cue. [Observation coupling](https://github.com/20171806011/EM-FloatFormer/blob/038cdba572760da95b86ad08f38b33cc22ac45e1/research/dec06_observation_coupling/README.md) already separated predicting observations from interpreting them. The present result is not a novelty claim for either idea. It computes the conditional price and causal representation cost together over an unbounded all-stop stream.
* [Active evidence](https://github.com/20171806011/EM-FloatFormer/blob/b58ea39b663e0f4e091f55098d44ae30c7ecda95/research/causal-active-evidence-amplification/README.md), [closed covers](https://github.com/20171806011/EM-FloatFormer/blob/5b3a2f70efd0ec3425a611af78c1eaae33b17dca/research/causal-sufficiency-closed-covers/README.md) and [labelled lifting](https://github.com/20171806011/EM-FloatFormer/blob/57610a26d04eceb02ede23976440285c6e2d71e1/research/causal-labelled-lifting/README.md) distinguish fixed-cut strategy sufficiency from implementability. Here the active menu is just one fixed reference or skip, not adaptive selection between multiple reads. The arithmetic of realized future thresholds quantifies a particular infinite-horizon obstruction.
* [Spectral memory, filter example](https://github.com/20171806011/EM-FloatFormer/blob/6c868d6c4346e3bbe9de6ea2762f91e8d58c1e51/research/causal-spectral-memory/FILTER.md) uses a different report and probe task. Here the posterior dynamics are analytic but the optimal binary response jumps at a threshold. This is not a counterexample to smooth-loss spectral rates. Neither a rotation clock nor a marginally stable update is involved.
* Digit automata recognizing linear inequalities have a substantial literature; see Boigelot, Rassart and Wolper, [On the Expressiveness of Real and Integer Arithmetic Automata](https://orbi.uliege.be/handle/2268/74876) (1998). This package does not claim a new general automata principle. Its results concern this specific intervention, loss, contraction and quantitative online realization problem.
