# One-read caching with unknown common phase

The [binary bridge theorem](../dec06_postquery_bridge/README.md) survives an arbitrary unknown calibration shift shared by all coordinates of the bank actually read. There is **no extra cache cost** for that shift. For continuous phases, one bridge means one *quantized angle*, not one bit: its cost is log₂(1/ε) + O(1) for worst-case circular error ε radians.

## Finite-group theorem

Both banks X and Y range independently over all vectors in a finite group G of order q. Each query (i,j) asks for X_i Y_j⁻¹. A read returns Xg or Yh, coordinatewise right multiplication by one arbitrary unknown group element. There is only one read; the shifts for the two possible reads need not match. Read contents are exact after this shift. The cache encoder sees the original X,Y but not the shift. Define k as the minimum of max(|S|,|T|) over bipartite vertex covers (S,T) of the query graph. The minimum number of cache messages is q^k (thus ⌈k log₂ q⌉ fixed bits). If the choice must occur before the question, even if it can depend on the cache, replace k by the smaller number of incident vertices on either side. The empty graph needs nothing.

**Upper bound.** Pair the selected coordinates across the cover. Store X_s Y_t⁻¹ for each pair. For any leftover, store its ratio to the first paired coordinate on its own side, e.g. X_i X_s⁻¹ or Y_j Y_t⁻¹ rather than a literal. If the cover has an empty side, use any coordinate of the corresponding bank to link to the first selected coordinate in the opposite bank, then store relative ratios for the rest. A nonempty query graph guarantees both banks exist. There are exactly k symbols. As in the clean result, either choose Y when i∈S or X when j∈T.

Reading Y and multiplying Y_t h on the left by X_s Y_t⁻¹ produces X_s h. A second stored relative ratio optionally transfers to X_i h. Reading X and using the inverse link does the reverse. The final ratio cancels the common right multiplier: (X_i h)(Y_j h)⁻¹=X_i Y_j⁻¹. No commutativity is required. For early choice take the cover consisting of just the incident coordinates in the opposite bank.

**Lower bound.** Take the shift to be the identity. In any cache cell, success reading X on query (i,j) implies Y_j is uniquely determined by X, because cancellation by known X_i fixes it; success reading Y implies the corresponding property for X_i. Thus the two recoverable sets cover the graph. Keeping X and only the Y coordinates outside T, or keeping Y and only the X coordinates outside S, each injects the cell into at most q^(|L|+|R|−|T|) or q^(|L|+|R|−|S|) points. Every cell has at most q^(|L|+|R|−k) states, so the q^(|L|+|R|) states require at least q^k messages. If the read choice is fixed before the query, one recoverable set must include every incident vertex of its side, which yields the early bound.

## Continuous U(1): matching leading rate

Use angles modulo 2π and worst-case circular distance. For 0<ε≤π/4 set Q=floor(π/(2ε)) and M=ceil(2π/ε). The minimum fixed cache b(ε) satisfies

`ceil(k log₂ Q) ≤ b(ε) ≤ ceil(k log₂ M).`

In particular, b(ε)=k log₂(1/ε)+O(k+1), with a universal additive constant times k+1. The same bounds hold with the early k above when the read is chosen before the query.

* **Lower:** Restrict both banks to the Q equally spaced phases, with identity shift. All true targets also belong to that cyclic subgroup; its spacing is at least 4ε. Nearest-point rounding of any successful output is the exact subgroup target. The finite-group lower bound then applies to the original message alphabet and routing.
* **Upper:** Quantize every stored link to its nearest one of M equally spaced phases. This causes at most π/M≤ε/2 angular error per link. The output uses at most two links, possibly inverted, and exact read angles in the same shifted frame. Inverting does not change circular error; summing the errors by the triangle inequality gives at most 2π/M≤ε. The M^k possible link tuples can be packed into a fixed binary message of the stated size.

For the two opposing stars with n vertices per bank, the leading coefficients are therefore **1 versus n**, even when the chosen bank can have any common phase rotation. This is not an absolute phase estimate, and the analog read is exact modulo that rotation. Quantizing individual readouts or corrupting them independently is a different model: for example in the binary single-link code, if the two distinct observed bits used by a query flip independently with probability p, the answer flips with probability 2p(1−p); if they always flip together, it never does. This is a calculation for that decoder, not an optimal error bound. For physical context see the distinction between common phase error and inter-carrier interference in [ETSI TS 102 991 §10.5](https://www.etsi.org/deliver/etsi_ts/102900_102999/102991/01.02.01_60/ts_102991v010201p.pdf#page=111). No capture, hardware calibration, energy use or ICI robustness is inferred here.

## Verification

`LEAN=/path/to/lean ./reproduce.sh` repeats the Lean 4.19.0 kernel run and exact Python checks. The eight audited Lean declarations cover two directions of frame transport, gauge cancellation, both unpaired paths, two ratio-cancellation steps for the converse, and a natural-number two-link budget. The group identities are from the explicitly declared standard group laws. The finite counting argument and the continuous packing, quantization and metric bounds are written above, not end-to-end formalized. The Python regression exhaustively checks 560,844 finite group decodes on C₂, C₃ and noncommutative S₃ over several bank sizes and all pairs of selected subsets, with matching protocol checks for both directions of legal routing. A seeded test checks 320,540 quantized decodes in exact integer ticks. Neither test replaces the general written proof.
