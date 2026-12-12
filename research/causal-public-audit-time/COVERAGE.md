# Scope and reproduction

## Lean

The [record](LEAN.txt) covers **167 named theorems in 21 proof modules**, plus a separate aggregate [Replay](Replay.lean). This is a count of named statements including helpers, not a claim of 167 independent research results. There are 129 new statements. The 38 inherited statements and their four source modules are unchanged from [the preceding no-launch package](https://github.com/20171806011/EM-FloatFormer/blob/e8d827bfff7581362844823672cac1fdde1976d5/research/causal-approximate-freshness/README.md).

| Modules | Count | Scope |
|:--|--:|:--|
| [Tree](Tree.lean), [Stop](Stop.lean), [Entropy](Entropy.lean), [Parity](Parity.lean) | 38 | Inherited weighted fibers, sign-averaged edges, paired selectors, entropy chords and parity potentials. |
| [Split](Split.lean), [Capacity](Capacity.lean) | 14 | Weighted two-child minimization, finite support recursion and lower bound on arbitrary plans. |
| [Audit](Audit.lean), [Launch](Launch.lean) | 23 | Four-world identity, Bellman envelope for flexible / fixed audit schedules, averaging over publicly observed launch labels, total and audit lower bounds. |
| [Word](Word.lean), [Compose](Compose.lean) | 9 | Constructive finite word of bounded support with nonnegative conditional drift and constant conditional next drift; same word, different policies against arbitrary adaptive observation trees. |
| [Fixed](Fixed.lean), [Frontier](Frontier.lean) | 20 | Reference paths, entropy and fixed-cut lower bound, saturation and exact total edge of a single greedy selector in each world. |
| [Uniform](Uniform.lean), [Rigidity](Rigidity.lean), [Cells](Cells.lean) | 23 | Strict chord and entropy equalities, uniformity, propagated zero slack for all reference queries, equal question types, support halving or preservation, terminal rule. |
| [Opportunity](Opportunity.lean), [Sensitive](Sensitive.lean), [Trade](Trade.lean) | 16 | When a fair opportunity remains, endpoint lower bounds, and `fixed_stop_lower` for every fixed-cut optimizer on at most $2^r$ positive points with $0<r<T$. |
| [Rotation](Rotation.lean), [Calendar](Calendar.lean), [Achieve](Achieve.lean) | 24 | Row/column counts, explicit sealed and visible policies, fixed and predictable audit upper bounds summed over public labels and orientations. |

**Conventions.** The weighted lower-bound model uses `Plan` and `Ask` trees. Sign probabilities are averaged; atom weights are summed, with no need to divide at empty nodes. `risk` computes the evaluator's optimal signed miss-minus-hit by backward induction. `exactAt j` names a cut with $j$ stages remaining *after* the audit. `best t m` uses capacity $m+1$. In `fixed_stop_lower` the statement $2+\max(4D,1-4D)\le8d$ uses fixed deficit $D$ and audit deficit $d$. Positive launch labels and positive source points suffice by deleting null points. The finite sums in `achieved_fixed` and `achieved_stop` require division by $8T$: $4T$ equally likely launch labels and two signed units per hit. The proof uses $r+1$ fair slots there, so that the interior case has at least one.

**Boundaries.** The upper witnesses have their own directly defined semantics: `Word` with a `Watch` evaluator for the two orientations of a word, and a visible / sealed fair-draw calendar for the timing tradeoff. Both quantify over response-dependent evaluator trees. The conversion from weighted words to a static leaf source, from a sequence of fresh fair actions to a presampled uniform tape, and the equivalence of these upper models to the corresponding lower-model strategies are written arguments. For the word policies the observation pair is the recoverable word symbol and sign; for the calendar it is the actual action and sign. The physical sign channel reduction, conversion of the Bellman recursion to policies, normalization, endpoint and no-launch corollaries, and strict separation example with its integer comparison are not claimed as one end-to-end Lean theorem. No asymptotic or physical-resource identification follows from the finite formalization alone.

## Independent exact CPU checks

The Python files use integers, rational arithmetic and finite enumeration, with no calls to Lean or stored answer tables. [EXACT.json](EXACT.json) records table sizes, digests and selected values.

* [vector_game.py](vector_game.py) solves **255 complete one-audit games** for all positive integer weight partitions of total mass up to 10, 9, 5, 2 at horizons 1, 2, 3, 4 respectively. It enumerates all action bipartitions of the current atoms for each question, combines separate child plans at both public signs and both actions, and takes coordinatewise maxima for the evaluator's question and take/wait choices. The four coordinates keep one world throughout. Dominated vectors can be dropped because all combinations are monotone. For the no-launch answer minimize the maximum; for public launch minimize the four-world mean. The latter is both a lower bound for any mixture and attainable by rotating a single program by all four public sign pairs, which permutes worlds transitively. This search does not use the scalar recurrence to optimize. The largest retained frontier has 1,287 vectors.
* [oracle.py](oracle.py) checks **1,536 scalar states** ($T=1,\ldots,12$, $K=1,\ldots,128$) against the uniform integer stopping lower bound. A separate **1,332-state** scan minimizes over every integer split of mass and support on fixed denominator grids, for $T\le6,\ K\le12,\ K\le d\le24$. Grid equality with the arbitrary-weight optimum occurs in 698 states. Exact finite values are not a floating-point fit.
* [assay.py](assay.py) computes all three losses for the same program. Hidden-world and fixed-index maximizations are **after** public-label averaging. It checks both orientations on **128 constructed word laws** ($T\le8,K\le16$), with 26,704 memoized visits. The maximum denominator is 104. A further **100 history-sensitive programs** use four weight laws, five public-transcript tests and horizons 1–5; they trigger 93,134 visits with exact bias-envelope inequalities.
* **119 calendar regimes** cover $1\le T\le14,\ 0\le r\le T$ with both the sealed construction and the all-orientations-exposed control. They require 124,768 visits. Through $T=7$ there are also 70 checks against an independent implementation that explicitly partitions the presampled private points, taking another 63,464 visits.
* A separate counting dynamic program covers **144,548,572 labeled square binary matrices** across all 21 nontrivial $(T,k)$ pairs for $2\le T\le7$. Row and column sums are $k$. It maximizes the number of sorted rows without assuming any cyclic construction and verifies the maximum $\min(r,k)$. These are matrix counts represented by memoized residual column states, not 144 million distinct controller simulations.

The finite loops above specify the frozen test suite. An exploratory search of still larger Pareto frontiers was stopped for cost; it is not needed for any recorded assertion.

## Reproduction

Use Python 3.10+ and Bash. Full checking needs an already built Lean 4.36.0 / mathlib toolchain. The recorded Linux x86-64 release commit is `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The mathlib source archive root identifies commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; the archive SHA-256 is `0fe05bcc667f0b0dbcd7e7e10f4614a474eb6715bac250182d0281bb7c9c876f` and its `lake-manifest.json` SHA-256 is `11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5`. Set `M2_TOOLS` to the parent directory of `lean-4.36.0-linux` and `mathlib4`, or supply absolute `PATH` and `LEAN_PATH` entries to the executables and prebuilt libraries. `MATHLIB_ROOT` can override the mathlib location. No network or installation is performed.

```sh
bash verify.sh --cpu    # payload hashes, regenerate exact records in memory
bash verify.sh          # also build and replay every local module
bash verify.sh --fresh  # also recheck the transitive closure of Replay
```

The modules are built in an isolated temporary directory with `--trust=0 -DwarningAsError=true`. Named theorem axiom reports allow only `propext`, `Classical.choice` and `Quot.sound`. Each local module, including the aggregate, has a `leanchecker -v` replay. The final `leanchecker --fresh -v Replay` starts from an empty Lean kernel environment, not a separately implemented kernel. The banner is compared byte-for-byte; another platform build may differ.

[LEAN.txt](LEAN.txt) contains axiom and local replay results. [FRESH.txt](FRESH.txt) records the Lean-only regeneration with fresh transitive replay. The maintainer flag `--emit-lean` skips checksums and CPU regeneration and is not full verification. [SHA256SUMS](SHA256SUMS) is an integrity manifest, not an authenticity signature.
