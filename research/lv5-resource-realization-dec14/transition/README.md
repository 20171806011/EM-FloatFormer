# One bit leaves the packet; how many bits must execute the transition?

This package studies the computation cost omitted by a causal model that treats a whole packet as a free transition argument. The canonical packet is a stream of uniform binary vertex labels of an explicitly given graph. Its answer is the mod-2 sum of products on edges, observed through an independent, strictly positive bit-flip truth noise. The target is average classification risk, compared with the full raw input but not the hidden noise.

**Results in this access model**

| Question | Answer |
|---|---|
| How much survives the atomic transition? | One bit is necessary and sufficient at Bayes risk for a nonconstant predicate. |
| Which quantity determines what can be forgotten while reading it? | The cross-adjacency rank over \(\mathbb F_2\) determines one-pass workspace within one data bit. The exact label count at a cut is computed by linear equations on the kernel of that crossing map. |
| Does the best state partition require a huge next-state lookup table? | Not here. Gaussian elimination compiles a single online implementation with just \(r_*+1\) live data registers plus predictable control, in \(O(N(r_*+1)^2)\) explicit bit operations. \(r_*\) is maximum cut rank in the prescribed order. |
| Can scans compensate for workspace? | At any cut of rank \(r\), \(p\) complete scans with \(S\) work bits satisfy \((2p-1)S\ge r+2\log_2(1-2e)\) at nominal error \(e<1/2\). The matching example meets the bound within one data bit at \(e=0\); one scan needs exactly \(n\) bits on \(n\) block-ordered pairs. |
| Can a different order always remove the gap? | No. A side-\(m\) square grid needs \(\Omega(m)\) peak live bits for *every* fixed one-pass order at fixed positive advantage. Row-major gives \(O(m)\), so the optimum over orders is \(\Theta(m)\), while the seal is one bit. |
| If reads are plentiful, is one work bit always enough? | No. Even allowing any fixed reread schedule, the best one-bit error for \(n\) matched interactions is exactly \(\tfrac12(1-(n+1)/2^n)\), before truth noise. |

One live bit has only two possible transformations for a given input value that preserve its old contents (identity and flip); the alternatives erase it. The last possible erase leaves one affine restriction, which is why arbitrarily many such steps do not let it compute a the parity of two or more independent matched interactions. The finite-width failure is not a claim about unrestricted RAM, uncounted scratch, or input-dependent addresses.

[PROOF.md](PROOF.md) gives the model, proofs, constructive updates, access tradeoff and limits.

## Reproduction and formal scope

No network, paid resources, data archive or dependencies are required besides Python 3.10+ and the stock Lean 4.36.0 Linux x86-64 binaries (actual binary directory first on PATH, not an elan wrapper). Use Python without optimization.

~~~sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
python3 -B exact.py > "$out/exact.json" && cmp exact.json "$out/exact.json"
python3 -B verify.py > "$out/lean.log" && cmp lean.log "$out/lean.log"
~~~

`exact.py` tests every graph on up to five vertices with two listed affine masks, including repeated masks. It evaluates 67,732 input traces of the **explicit gate compiler** and counts exact state classes at 13,008 cuts by independent residual-function enumeration. The exact correction term matters in the checks: 1,666 widths are strictly between the two adjacent powers of two. Other checks cover 531 small linear matrices and 4,165 in-place test vectors; 36,408 complete split-scan traces; 276 one-message encoders with a bit; all balanced cuts on square grids of side 2, 3 and 4; and all 21,216 reachable truth tables of one-bit fixed-read programs on the two-edge witness. The numerical checks corroborate parts of the analytical claims and are not an empirical workload benchmark.

The verifier compiles with actual Lean `--trust=0` and warnings as errors, checks the allowed axiom declarations (`propext`, `Classical.choice`, `Quot.sound`), runs ordinary `leanchecker` separately and checks the merged source bodies in ordinary and `--fresh` mode. Merging removes only the first import line of each module and uses one `Std` import.

| Lean module | Kernel-checked content |
|---|---|
| Residual | Equality of linear-plus-offset residuals from zero and unit suffixes; necessary equality for merged prefix states; Boolean offset identities; exact dot product under aligned chunk splits. |
| OneBit | Permutation updates and resets; affine restriction on the last-reset branch for arbitrary fixed schedules; obstruction for any function nonaffine on every literal slice; a complete two-interaction instance. |
| Walsh | Binary Walsh butterflies and Parseval at all lengths; integer Cauchy–Schwarz. |
| Tape | Squared signed-pair bound via full-rank Walsh transform; alternating protocol trace rectangles and terminal local output; scan transfer arithmetic. |

Written (not claimed kernel-checked as one package): arbitrary-rank factorization and real spectral norm, Gaussian elimination compilation correctness and costs, exact cardinality calculation on quadratic fibers, uniform-noise and random-seed arguments, conditional correlation recursion, grid packing, and all assembly of these pieces into full streaming theorems.

## Context and transfer

Related primary references are [Bryant on ordered decision diagrams](https://www.cs.tufts.edu/comp/150FP/archive/randall-bryant/bdds.pdf), [Oum on graph cut rank and rank-width](https://mathsci.kaist.ac.kr/~sangil/pdf/vertexminor.pdf), [Chor and Goldreich's inner-product based communication bound](https://epubs.siam.org/doi/10.1137/0217015), and the [formalized quadratic rectangle inequality](https://www.cslib.io/cslib-frontier/Cslib/Computability/Circuit/Frontier/Correlation.html) in CSLib Frontier. Rank and rectangle methods are not claimed as novel. The package combines precise residual classes, small uniform gates, weighted transcript bounds and one-bit behavior under one explicitly priced access interface.

**Assumption removed:** full-packet evaluation is no longer free. **Transferable principle:** bound the information crossing each internal access cut, and separately compile the required residual updates from a canonical representation with a stated instruction budget. **Fundamental limit:** crossing rank and the one-bit obstruction rely on specified access and state. A general theorem needs to control efficient nonlinear updates or state which such updates cannot be compiled; a count of labels or an exponential transition table gives no such control.

