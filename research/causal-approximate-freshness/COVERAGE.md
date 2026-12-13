# What was formally proved and what was computed

## Lean 4 coverage

There are **104 named declarations** in 13 proof modules plus [Replay.lean](Replay.lean). Five declarations in [Tree.lean](Tree.lean) are the unchanged common base from [the exact-benchmark package](https://github.com/20171806011/EM-FloatFormer/blob/1c337a8d0d6e0f32d30af3c96ca720b9946da78a/research/causal-adaptive-freshness/Tree.lean). Counts below include helper lemmas and do not double-count separate kernel replays.

| Module | Count | Scope |
|:--|--:|:--|
| [Tree](Tree.lean) | 5 | Weighted source fibers, selector and plan trees, signed edge, fixed-world complement. |
| [Stop](Stop.lean) | 10 | Shared public stopping comparison, charge, accumulated absolute bias, deficit bridge. |
| [Orient](Orient.lean) | 11 | Reorienting tests and reindexing their continuation trees via a two-coordinate potential. |
| [Support](Support.lean) | 7 | Conditional light paths, collision induction and clipped charge bound. |
| [Hard](Hard.lean) | 6 | Finite-power estimates; support lower bound $k\le2304\,T D^2$. |
| [Tail](Tail.lean) | 11 | Counts, integer bracketing and exact finite padded test plan. |
| [Moment](Moment.lean) | 5 | Exponential moment and the two-tail rounding inequality. |
| [Sandwich](Sandwich.lean) | 3 | `hard_sandwich` proves the two-sided law on the original finite plan and selector trees. |
| [Entropy](Entropy.lean) | 10 | Source and revealed information, binary entropy chord and `shannon_lower`. |
| [Parity](Parity.lean) | 13 | Alternating policy, arbitrary orientation-specific continuation selectors, no-tape lower/upper and one-bit upper. |
| [Sampler](Sampler.lean) | 13 | Explicit fresh-draw/stop witness tree, exact expected cost, globally averaged score against any fixed world and adaptive selector. |
| [Budget](Budget.lean) | 6 | Integer ceiling, all-bit and one-bit alternatives, finite `expected_upper`. |
| [Plateau](Plateau.lean) | 4 | Support exhaustion, plateau lower bound for arbitrary weights, exact uniform hard-bit `plateau_iff`. |

The code measures expected hit excess with the sign-averaged recursion; nonnegative weights and positive total mass give its probability interpretation. Some purely algebraic bounds require fewer assumptions. The ambiguous phrase “fair bits available” is avoided in the proofs: a weighted static point, a uniform set of seed indices and a causal draw are different objects.

**Formal boundaries.** The hard sandwich and plateau are proved for plan trees using the defined signed edge and finite seed sets. The finite source entropy proof uses unnormalized natural-log sums and an explicit factor $\log 2$. The sampler witnesses use a separate restricted, directly specified fair-draw semantics: a new bit is emitted as the current action, or an alternating suffix is run. `gate_score` quantifies over every adaptive selector, not a common future selector for all orientations. It makes no conditional guarantee given both public orientations.

The equivalence to a physical sign channel, the information-theoretic interpretation of the sign-conditioned action tree, the prefix-cylinder argument for arbitrary almost-surely terminating expected samplers, the stopped-string source representation, the conversion from finite bounds to uniform asymptotics, the scalar stopping DP identity, and the direct final-sign refinement in [HARD.md](HARD.md) are written arguments. They are not asserted to be a single end-to-end Lean formalization of measure-theoretic sampling. Nothing here bounds storage, computation, latency, physical entropy production or sensor energy.

## Independent exact arithmetic

[oracle.py](oracle.py) and [exact_game.py](exact_game.py) use Python integers and rationals, with no randomized sampling, numerical logarithms or floating-point score comparisons. They do not read the Lean files or generated result records. Numerical claims are recorded in [EXACT.json](EXACT.json).

* **28 complete finite minimax games.** Horizons 1–3 with 1–8 uniform atoms, and horizon 4 with 1–4 atoms. For each local information set store the non-dominated vectors of four world-specific worst edges available from a **single** continuation plan. A split by action size is sufficient by uniformity and unrestricted test access. Add independent public-child tables across action/sign branches with the correct weights. At a question node take coordinatewise minima of the two question responses; at the root optimize the minimum over the fixed worlds. All child-plan combinations are represented, not four separately optimized controllers. Coordinatewise dominance is safe because all these operations are monotone. The first question's two scalar optima agree by symmetry. Scores are in exact units of $1/(K2^T)$ for the deficit. The resulting values are compared with the independent stopping recursion, not obtained from it.
* **12,288 stopping states** for $1\le K\le512$, $1\le T\le24$, plus 49,152 clipping checks. These are games of choosing a stopping test, not additional full minimax games.
* **192 fixed programs**, 1,868,352 recursive visits including empty branches, across four laws and horizons 1 through 6. Each program uses a prescribed deterministic function of its full public history, question and private point. The oracle constructs the paired stopping scores, evaluates the four-world worst tree, checks clipped-path mass and collision inequalities, and checks the entropy inequality by exponentiating integer-weight logarithms into exact integer products.
* **160 integer-tape constructions**, 66,446 memoized states, with all $r<T$ through $T=16$ and selected cases through $T=128$. Direct binomial counts and the final-sign policy are used rather than the general Lean potential transformer. The selector can exploit the last visible sign before it selects its question: minimization precedes sign averaging.
* **2,048 orientation/world cases** through horizon 128 plus the no-tape and one-bit policies, and **12,384 fixed-world gate evaluations**. The latter cover every possible mark count for prefix lengths 2 through 7 and every suffix length 1 through 12. The adaptive selector may react separately to the two orientation labels.
* **33,445 budget checks**, all integer budgets for $1\le T\le257$, plus selected larger horizons through 1,048,576. These last checks use exact ceiling and cost arithmetic; they do not enumerate the exponentially many execution paths at those horizons.

The digests in [EXACT.json](EXACT.json) summarize the full ordered check tables. The executable also checks every inequality while regenerating the record. The fixed program checks are deterministic tests, not a statistical confidence interval or proof by sampling.

## Reproduction

Use Python 3.10+, Bash and a prepared Lean 4.36.0 / mathlib tree. The recorded Linux x86-64 release commit is `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The mathlib source archive root identifies commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; its archive SHA-256 is `0fe05bcc667f0b0dbcd7e7e10f4614a474eb6715bac250182d0281bb7c9c876f` and its `lake-manifest.json` SHA-256 is `11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5`. Dependencies must be built already.

Set `M2_TOOLS` to the parent directory of `lean-4.36.0-linux` and `mathlib4`, or put the two Lean executables on `PATH` and provide absolute mathlib and package `LEAN_PATH` entries. `MATHLIB_ROOT` can override the mathlib location. No install or network access is performed.

```sh
bash verify.sh --cpu   # verify hashes and recompute the exact CPU record
bash verify.sh         # additionally compile from source and replay every local module
bash verify.sh --fresh # also recheck the aggregate and its entire transitive import closure
```

Compiled local modules are built in an isolated temporary directory. The recorded banner is checked byte-for-byte; another platform build may differ. The proof modules use `--trust=0 -DwarningAsError=true`. Each named theorem has an axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`. All modules, including the aggregate, receive a `leanchecker -v` replay. The final `leanchecker --fresh -v Replay` starts from an empty Lean kernel environment. It is not an independent kernel implementation.

[LEAN.txt](LEAN.txt) records theorem dependencies and module replay results. [FRESH.txt](FRESH.txt) records the Lean-only regeneration and aggregate replay. The maintainer flag `--emit-lean` regenerates that record and skips hashes and CPU checks; it is not full verification. [SHA256SUMS](SHA256SUMS) is an integrity manifest, not an authenticity signature.
