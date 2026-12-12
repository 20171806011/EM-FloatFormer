# Proof and replay boundaries

## Lean record

There are **84 named theorems** in 13 source modules, plus `Replay.lean` importing the entire package. The names, axiom reports and module replay markers are recorded in [LEAN.txt](LEAN.txt). [FRESH.txt](FRESH.txt) is the command trace for the clean Lean-only regeneration with the additional aggregate replay.

| Module | Count | Formal scope |
|:--|--:|:--|
| [Tree](Tree.lean) | 5 | Weighted action fibers, sign-averaged edge, complement symmetry and balance. |
| [Peel](Peel.lean) | 5 | Local subtree replacement, descent of flatness, `fair_iff` for arbitrary horizon. |
| [Cells](Cells.lean) | 7 | Every fixed trace's source mass, exact uniform divisibility and fair seed-bit criterion. |
| [Access](Access.lean) | 3 | Strip public inputs and replay an extractor, `causal_iff` for the stated access relation. |
| [Committed](Committed.lean) | 6 | Fixed-word edge cancellation, first-test necessity and reuse, `pre_iff` for positive horizons. |
| [Moves](Moves.lean) | 10 | Six moves, dominance, conditional high and low values, finite averages. |
| [Channel](Channel.lean) | 6 | Raw-sign marginal, conditional channel, pointwise optimal reporting and marginal neutrality. |
| [Envelope](Envelope.lean) | 7 | Four-world minimum bound and attaining orientation averages. |
| [Two](Two.lean) | 6 | Controller, precommitted value `oblivious_iff`. |
| [Adapt](Adapt.lean) | 7 | Public inverse or constant first move, `adaptive_iff`. |
| [Guard](Guard.lean) | 8 | Conditional fiber guarantees, `local_iff` and numerical specializations. |
| [Joint](Joint.lean) | 10 | Positive protection forces useful buying, joint sufficiency and ceiling, `joint_iff`, jump algebra. |
| [NoSign](NoSign.lean) | 4 | First raw sign forgotten by both sides, `no_sign_iff`. |

The named theorems are counted once, not once per replay. The code compiles with `--trust=0 -DwarningAsError=true` and replays each module with `leanchecker -v`. Every named theorem is paired with a `#print axioms` report. Allowed dependencies are only `propext`, `Classical.choice` and `Quot.sound`. The aggregate command `leanchecker --fresh -v Replay` replays all constants in the imported environment from an empty environment. This is the Lean kernel's replay tool, not a second proof assistant or independently implemented kernel.

The tree formalization starts with finite real-weight sums and a sign-averaged edge. Nonnegative source weights and positive total mass are needed for the probabilistic reading; the algebraic identities can hold under weaker hypotheses. Likewise, the purchase algebra sometimes needs only $\rho\le1/2,c\ge0$, while $0\le\rho$ is essential for the experiment. Strict positivity of the channel conditional on the **truth** is proved only for $d<1/2$; fairness of its public marginal and optimality of the sign report still hold at $d=1/2$.

**Written, not end-to-end Lean:** interpretation of the tree as the repeated sensor process, translating scores to accuracy, packaging the weighted path cells into an unrestricted partition and its converse, the exact all-$K$ two-round sub-benchmark shortfall, and the interpretation of the concrete cyclic test menu. No general optimality claim is made below the benchmark at arbitrary horizon. Numerical results for specific access menus below the benchmark are computations.

## Independent exact CPU checks

[oracle.py](oracle.py) uses Python integers and rational arithmetic. It does not import Lean, read its outputs, train a model, use floating point scores or sample random runs. [EXACT.json](EXACT.json) records the results.

* **Channel:** 144 report-map checks at $d=0,1/16,\ldots,1/2$, accounting for both action values, both target-coordinate values and every deterministic map of a binary sign.
* **Weighted sources:** 15 two-round laws, including uniform sizes 1 through 8. For a fixed first question and $m$ source atoms there are $2^{5m}$ reachable-table specifications: one first bit per atom and four second bits per atom indexed by the sign and second question. The atom already determines its first action. Identical public-fiber payoff vectors are merged with multiplicity. Exact integer bin-packing separately checks the one-split and four-cell criteria. The all-$K$ shortfall formula is checked on the eight uniform instances.
* **Restricted causal access:** 12 games (two menus, three access rules, two horizons), totaling 1,046 memoized game states counted separately across games. A mask's bit $j$ is the test at source point $j$. The first menu contains the three binary digits; the second appends XOR of the two higher digits. Rule 0 allows reuse, rule 1 removes the selected test, rule 2 removes the cyclic successor after output one. Both orientations are legal. For each state keep every non-dominated achievable vector of four world-specific worst edges. Combine independent successor policies by vector addition across visible actions and signs. For each pair of legal question responses, take the world-wise minimum across the two questions. All operations are monotone in successor vectors, making dominance pruning exact. The same program must support all four coordinates, not a separately optimized program per world. A separate recursion tests bisection feasibility.
* **Optional read:** 58 exact parameter pairs. In units of $1/48$, $r=48\rho$ runs over $0,4,\ldots,24$, and $48c$ runs over the distinct values in $\{0,r/4,r/2,3r/4,r,5r/4,32,48,60\}$. For each fixed first question there are $4\cdot 6^8=6{,}718{,}464$ specifications: four first maps, six choices at each $(b,z,j)$. All are counted with multiplicity, without discarding even a dominated purchase. This is **779,341,824 first-question branch tables**, not that many independent programs, experiments or individually executed simulations. The complete two-question controller can combine any pair of first-question tables; their histograms coincide by checked symmetry.
* **Independent selector checks:** 356,352 scores are evaluated literally over all 16 public selector maps on a deterministic family of programs. A further 601,344 sign-forgotten tables are directly scanned, both first questions included, with no sign index.

The adaptive histogram sums conditional payments over hidden points sharing an action and sign **before** minimizing over the public second question. It then sums over visible branches **before** taking the worst of the four fixed worlds. In the precommitted histogram, minimization over the second question is delayed until after summing branches. The joint check retains the worst conditional guarantee of the same program. Expected formulas enter only in comparisons after the payoffs have been computed. The result file includes a deterministic digest over all priced payoff histograms and their parameter metadata, plus representative points.

## Environment and commands

* Python 3.10+ standard library, Bash, and Lean **4.36.0** (Linux x86-64 release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`).
* Prepared mathlib source snapshot `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` as identified by the source archive root. Source archive SHA-256 `0fe05bcc667f0b0dbcd7e7e10f4614a474eb6715bac250182d0281bb7c9c876f`; `lake-manifest.json` SHA-256 `11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5`. Dependencies must already have their compiled artifacts.
* Use `M2_TOOLS` pointing at a directory containing `lean-4.36.0-linux` and `mathlib4`, or provide `lean` and `leanchecker` on `PATH` with absolute `LEAN_PATH` entries for mathlib and its dependencies. `MATHLIB_ROOT` overrides the mathlib directory. The wrapper performs no download or installation.

```sh
bash verify.sh --cpu   # manifest then byte-for-byte exact CPU replay
bash verify.sh         # plus a clean compile, axiom checks and per-module replay
bash verify.sh --fresh # plus the aggregate replay of the entire import closure
```

Compiled local modules are created only in a fresh temporary directory. The Lean record includes the exact release banner, so a different platform build may fail the byte match. The maintainer-only `--emit-lean` option regenerates the Lean record instead of checking hashes and CPU results; it is not the full verification command. The SHA-256 manifest is an integrity aid, not a standalone authenticity signature.
