# Reproduction and checked scope

Lean 4.36.0, mathlib pinned at fc4f59e577feb1a4956671bc04ac18aaaf8cd842, same as the [earlier M2 Lake project](../m2_dec08/lake-manifest.json). With a built pinned mathlib, use either its Lake environment (running the replay within the environment via an absolute script path) or an exact LEAN_PATH:

    cd ../m2_dec08
    lake exe cache get
    lake env bash "$(realpath ../m2_crossanchor_reuse/replay.sh)" > /tmp/m2-crossanchor-lean.log
    cmp /tmp/m2-crossanchor-lean.log ../m2_crossanchor_reuse/LEAN_CHECK.txt
    cd ../m2_crossanchor_reuse
    python3 -B check.py | cmp - CHECK.txt

The replay compiles warning-as-error and replays each new module via leanchecker. The log has 13 declarations and only the usual propext, Classical.choice and Quot.sound axioms.

* MergeRisk.lean: exact centered finite weighted sums, exact weighted least-squares excess risk, pair variance identity, support thinning of a fitted risk, quadratic cost transfer to approximate affine predictors, and transfer from slope/intercept coefficients to source/grid coordinates. The two-dimensional pair formula uses the scalar identity on each coordinate.
* MergePacking.lean: weighted near/far capacity for any finite hidden branch set and real squared distances, positive-mass normalization, absorption of a tunably small weighted budget, weighted Markov, and non-power-law count closure. The uniform rate exponent certificate is an algebra check; the actual uniform limit for arbitrary h(r), Δ(r) is proved in writing.
* [RISK.md](RISK.md): actual continuous nested conditional variance decomposition, global transfer of physical Gaussian score on the original source, uniform curvature risk, and integration over the common interval are written proof. The continuous conditional-expectation integrals are not replaced by a finite-fibre experiment.
* [PACKING.md](PACKING.md): assigning weight to disjoint physical rectangles, averaging positive mass over seeds and all bins, and assembling the bounds are a written proof. No statement claims end-to-end formalization of the continuous protocol.
* check.py independently sums exact rational weights over finite genuinely nonuniform anchors and arbitrary merge assignments, testing the actual clipped geometry rather than just an exponent solver. A separate numerical quadrature integrates two hidden physical branches through Gaussian noise at three tasks; merging increases the real average risk even when the prediction lines cross. This diagnostic supplies neither a uniform lower bound nor any physical hardware result.
