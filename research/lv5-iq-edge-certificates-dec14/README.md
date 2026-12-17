# Exact I/Q edge certificates and their limits

These CPU-only results analyze ideal block occupancies, motivated by the
[frozen I/Q reader](https://github.com/20171806011/EM-FloatFormer/tree/68f8f36357a24eb9cd8d9936de318cb5d10ece70/research/lv5-falsification-dec14).
No new physical recording or model run was made. The reader's 0.036
implementation-to-implementation transfer budget is not a bound from ideal
occupancy and cannot be substituted for a calibrated absolute residual.

| Module | Fixed model and result | Reproduce |
|---|---|---|
| [Joint edges](joint/README.md) | Unknown start and end; a reliable label written before noisy observation. On 64 rows of 128 samples, the least fixed label width is 7 bits with no row-tick ambiguity and 14 bits at the first ambiguity (8,255 labels). The exact alphabet theorem is formalized, with separate written and CPU checks for streaming and late queries. | See linked module; 58 named Lean results |
| [Affine tail](affine/README.md) | Correct known start, sign and phase; bounded common unknown gain and pedestal, with independent zero/full anchors. At fixed unit gain in the example, the sharp residual threshold changes from 1/256 to 1/512. One admissible observation permits exactly 127 and 129 but not 128. | See linked module; 29 named Lean results |
| [Fresh threshold questions](threshold/README.md) | Fixed gain with uncertain pedestal. Given the exact feasible set and an additional noiseless threshold-comparison channel, K possible endpoints take ceil(log2 K) adaptive questions in the worst case, versus K−1 simultaneous ones. The cap on K is sharp in the stated regime. | See linked module; 9 named Lean results |

The label and comparison theorems price **different resources in different
models**. Neither licenses substituting more computation for independently
verified edge truth, or using the convex hull of a disconnected feasible set
as its list of candidates. Report separately which assumptions are validated
before applying either result to physical observations.

All three directories include manifest, exact audit, captured Lean results,
and replay commands. Use Lean 4.36.0 and distinguish kernel-checked statements
from the written modeling and implementation arguments in the module READMEs.
