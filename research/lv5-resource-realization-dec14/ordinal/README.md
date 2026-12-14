# Stable decisions are not stable evidence

An exact finite result about **one common monotone calibrator**, proper loss, and paired target/nuisance/wording interventions. It uses only declared mathematical experiments, not any trained model or project data. See [PROOF.md](PROOF.md).

## What decides feasibility?

First choose the reporting scale: absolute calibrated probability or log likelihood evidence with a separately known prior correction. Bound the common map's range and, if desired, its slopes between observed raw scores. Encode each allowed slope and text/nuisance contrast as a **directed bound on score differences**. Each cell's proper-loss tolerance gives an interval of valid calibrated reports; same raw score means same output.

One bounded map exists iff there is no negative directed cycle and for every reachable pair of raw knots,
\[
  \text{lower report bound at destination}
  - \text{upper report bound at source}
  \ \le\ \text{directed shortest-path bound}.
\]
The minimum over upper endpoints plus path distance actually **constructs** the same map for every role and wording. Desired prior-corrected calibrated evidence must additionally be physically compatible: the true likelihood ratios have to match across the specified invariant comparisons for zero excess. With exact invariance and monotonicity only, there is also an exact greedy optimum for the number of discrete retained score levels.

## Two sharp obstructions

1. **Different wording scales, identical true evidence.** Each wording by itself perfectly orders a range of increasing probabilities and always chooses the correct Bayes action. The largest decrease across a raw comparison is \(O(1/n)\). Nevertheless the invariant pairs interleave, so any **single** calibrator with exact wording invariance incurs at least **\(1/8\)** worst probability error, or **\(1/64\)** worst Brier excess, for every \(n\). If allowed discrepancy between wordings is \(\eta\), the exact worst probability error is \(\tfrac12\max\{1/[4(n-1)],\,1/4-(n-2)\eta\}\). This holds with fixed bounded output range, Lipschitz constant 1 and preserved decision sign. Context-specific maps cost access to the wording and can achieve zero loss.
2. **Identical whole decision/truth path, different likelihoods.** Two strictly noisy worlds have equal joint laws of labels and all permitted binary decision paths (including same-target nuisance switches and fixed-noise target flips); their marginal raw-cache-path laws also match. Yet the best exactly invariant confidence has minimum mean excess Brier **0** in one world and **\(9/512\)** in the other (worst probability gap \(3/16\)). Observing joint calibration labels *with* the auxiliary observations would distinguish them; merely verifying decision correctness and invariance would not. Even a context-aware reader cannot attain both invariance and zero proper excess in the informative world.

**What would falsify the result on declared test cells?** Prespecify an allowable graph, the stable target, effect budget, and simultaneous uncertainty bands on new labeled cells. A destination posterior lower bound exceeding a source upper bound plus the path's permitted change and twice the fit tolerance **rejects existence of any allowed map**. Sufficiently dense Bayes cost-threshold tests also identify the posterior, but a model's answer at a changed threshold cannot be assumed Bayes-correct. The design, joint-confidence requirements, alternative likelihood scale, and boundaries are in §5 of the proof. No test was run on any empirical data.

## Reproduction

CPython 3.10+ with no `-O`. For kernel checks, put the actual binary directory of the stock Lean 4.36.0 Linux x86-64 release first on PATH (not an elan wrapper). No external dependencies or network are used by the scripts.

~~~sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
python3 -B exact.py > "$out/exact.json" && cmp exact.json "$out/exact.json"
python3 -B verify.py > "$out/lean.log" && cmp lean.log "$out/lean.log"
~~~

The exact Python checks compare feasibility against integer enumeration for 279,936 graph/endpoint combinations (including signed arcs and negative cycles), verify 7,776 discrete-level configurations, directly check both worlds and their observational equivalences, and check the closed-form frontier and explicit bounded map at five wording ladders up to 101 positive levels. The example matches the full permitted joint decision/truth path without matching the more informative joint law of labels and auxiliary scores.

| Lean file | Kernel scope |
|---|---|
| Potential | For a closed finite distance table, pairwise-interval necessity and sufficiency with explicit minimum formula; sharp uniform radius inequalities at doubled units; signed path and negative cycle obstruction. |
| Chain | Telescoping comparison lower bound, forced collapse, quadratic Brier identities, robust prospective certificate with simultaneous confidence bounds. |
| Matched | Exact equality of noisy action-path marginal masses in the witness, invariant mean Brier minimizer on the scaled reports, threshold-cell identification, matched-odds cross multiplication. |

There are 28 named kernel-checked statements using `--trust=0`; ordinary replays per module and combined ordinary/`--fresh` are logged. The graph closure existence algorithm including unreachable pairs, real proper-loss intervals, full probabilistic and threshold coupling assembly, bounded ladder construction and discrete-level greedy proof are **written and independently tested where finite**, not asserted as one fully mechanized theorem.

**Transfer:** remove the assumption that invariant decisions or individually ordered wordings imply compatible quantitative evidence. In an explicit model, cost-interval geometry on a graph gives necessary *and* sufficient realizability and a prospective rejection test. **Limit:** if likelihoods, cell labels, allowable comparisons, or score scale are not defined, those conditions do not certify behavioral calibration. Continuous nonquadratic model behavior is not inferred.

Primary context: [Gneiting & Raftery's proper scoring rules](https://sites.stat.washington.edu/raftery/Research/PDF/Gneiting2007jasa.pdf) and [Stout's weighted \(L_\infty\) isotonic regression](https://web.eecs.umich.edu/~qstout/pap/LinfinityIsoReg.pdf). The graph/interval techniques build on known approaches; no novelty priority is claimed.

