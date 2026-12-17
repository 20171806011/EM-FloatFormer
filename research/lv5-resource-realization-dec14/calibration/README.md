# Finite certificates for unknown causal models

CALIBRATION.md contains the model and written proofs. The substantive
transfer is not another noise curve: a no-alias spectral condition
turns a finite-interface Bayes solution into the minimax controller,
and also transfers each expected resource constraint. An exact
confidence-weighted optional-read price joins two different stages.
Finite export loses an irreducible directional factor even with a
consistent 3+ bin calibration instrument. A same-direction confidence
collision has a strictly positive, explicitly counted price.

## Replay, no network

With Python 3.11+ and real binaries from stock Lean 4.36.0 Linux x86-64
first on PATH (not version manager shims), in this folder:

    sha256sum -c SHA256SUMS
    set -o pipefail
    python3 -B exact.py | diff -u exact.json -
    python3 -B verify.py > /tmp/calibrated-causal-replay.log
    diff -u lean.log /tmp/calibrated-causal-replay.log

Lean trust=0 replays all modules; every named theorem's allowed
dependencies are inspected. leanchecker ordinary replays each module;
--fresh verifies the top transitive chain. The scope is the **finite
rational algebra**: support/two-point lower bounds, binary-channel
composition, cubic price and strictness, coefficient and alias
identities, and all witness cost/price inequalities. The measure,
abstract group-action selection, physical-noise integrations and
sign geometry remain written. CPU exact.py uses Q(sqrt(3)) trigonometric
coefficients, not floats. It checks full and coarsened 21-histogram
controllers, seven no-alias plans (226 histograms), and the exact
three-bin aliasing converse under the discrete worst-orientation
prior (six histograms). Replays do not constitute independent
verification of the general written theory or hardware evidence.
