# Finite controllers, continuous receipts

Read TRANSFER.md for the uniform iff, two-sided resource transfer, exact
polynomial compiler, obstructions and the sharp deterministic affine
gate cost. Read ACTIVE.md for the active noisy problem, optimal sensing
rule, structural threshold and a digital witness. These are theoretical
results and exact arithmetic stress tests, not measured physical data.
The quantitative extension, where included separately, is written only.

## Independent replay

In this directory, with standard Python 3.11+ and the stock Linux x86_64
Lean 4.36.0 toolchain's bin directory first on PATH (real binaries, not
a version manager shim), use:

    sha256sum -c SHA256SUMS
    python3 -B exact.py | diff -u exact.json -
    python3 -B verify.py > /tmp/continuous-lean-replay.log && diff -u lean.log /tmp/continuous-lean-replay.log

Use a shell with pipefail for the comparison. No network or external
Python modules are needed. The replay uses temporary object files,
kernel trust 0, a named-axiom allowlist, ordinary leanchecker on every
module and --fresh on the top module importing the chain. The log records
the actual tool build and source hashes; a pinned binary hash mismatch is
a portability failure, not evidence against the theorem.

## Scope

Lean checks a **rational, finite algebraic spine**, not the entire real
analysis. 85 named theorems include helper lemmas:

* Cut (15): weighted binary decisions, lost L1 and net inequalities.
* Gate (18): finite expectations, equality by moments, error propagation,
  regret sandwich, interval and centered-mass algebra.
* Frontier (16): sensor algebra, supporting tangents and price.
* Sorted (13): finite tail bundles, sorted cells and matching certificate.
* Margins (15): weighted overlap, and algebra of threshold tilts.
* Witness (8): kernel-decided finite digital instance and its gain.

The integral reduction, measure regularity, matching, compactness,
polynomial envelope, affine-body geometry, comparator recursion, derivation
of the real risk identities, minimax and sign-rank arguments remain written.
No external numerical oracle proves a Lean statement. exact.py independently
checks all 3^8 and 4^8 first tables (best fair terminal decisions) against the
sensor prices in the eight-bin example, a six-gate controlled rollout on 324
paths, 3,456 tilt checks, 24 digital task cases, 455 prefix roundings with
2,639 variation tests, weighted-vs-fair and varying-dimension obstructions.
This enumeration tests a prediction and does not derive the general result.
