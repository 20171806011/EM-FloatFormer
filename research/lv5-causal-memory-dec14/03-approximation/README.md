# The cost of unpaired evidence

**Result.** The same collection of noisy measurements can yield the same full-information decision and yet require radically different online memory. In a regular two-stream comparison model the governing quantity is not how many digits have arrived in total. It is the largest number of **relevant, not-yet-paired digits** at any one cut. How many digits are relevant depends on whether error is averaged over histories or controlled for each realized history.

### Main result

Two $n$-digit streams arrive most-significant digit first in any prescribed interleaving, with a final noisy tie probe. Each early read includes a noisy routing cue; the next probe is chosen from the current finite label. A wrong route degrades the primary sensor and a separate late target. A single controller has to support both possible late questions. If $i,j$ digits have been seen at a cut, put
\[
 d_b=\max_{\rm cuts}|\min(i,b)-\min(j,b)|.
\]
For a positive, bounded-density family with posterior comparison margin of order distance-to-boundary raised to $\kappa>0$, the optimum persistent bits equal $d_b+O(1)$, uniformly in depth and interleaving. Use $b=\log_2(1/\varepsilon)/(\kappa+1)$ for mean excess and $b=\log_2(1/\varepsilon)/\kappa$ for maximum conditional excess, rounded down and clipped at $n$. In the latter, even randomization averaged *inside* each record cannot improve the order. A clipped-integer comparator implements the construction without a saved transcript. A weighted Bellman recursion separately identifies the unrestricted common-action testing distance; this distance alone is not a bounded-memory compiler.

**A test that changes the verdict.** With 17 reads, eight total intermediate names, $r=257/256$ in the logistic family and the second target held at its benchmark, paired order is exact. Blocking the same signal digits needs 512 names for exactness. At eight names the optimum blocked **average** excess is about **0.3782 percentage points**; the optimum **worst deterministic posterior** excess is about **24.08 points**. One machine achieves both minima. Two mutually exclusive acquisition orders can even reverse rank by a linear number of bits when the error criterion changes.

### Adaptive order and clock boundary

Suppose every legal trajectory must at some time have $D_0$ more X digits than Y digits. A fixed order requires $D_0+O(1)$ bits for exact decisions. If the next stream is also a decision and only the current step is public, the optimum is
\[
 D_0-\log_2\min(D_0,n-D_0+1)+O(1).
\]
A selector still present in the pending digits chooses the excursion time; the clock and the **counted** phase tag then recover it while backlog peaks. A prefix-dependent forbidden-word recurrence shows why arbitrarily many future steps cannot save arbitrarily many more bits. There is no free action history. Without a clock, when the controller itself must request the terminal read at the correct time, adaptive and fixed costs both become $\log_2(n+2^{D_0})+O(1)$. In an exact reachable-state check with $n=23,D_0=16$, the adaptive construction uses **15 bits** against the best fixed order's **17**.

- [Main proofs, precise criteria, continuous limit, prior context and limits](PROOFS.md)
- [Acquisition-order reversal and adaptive-burst theorem](ADAPTIVE.md)
- [Finite rational audit](evidence/rational.txt) and [controller checks](evidence/burst.txt)
- [Kernel replay: causal and grid modules](evidence/kernel.txt) and [burst arithmetic](evidence/kernel-burst.txt)

**Scope.** All-depth general testing bounds, then resource laws for the specified family. No general equivalence theorem for arbitrary stochastic control or a claim of empirical host improvement. The approximation theorem concerns fixed interleavings; the data-dependent order theorem concerns exactness. The two results should not be conflated. The primary gain is the structural cut profile and its explicit online and clock-dependent witnesses, not rediscovery of variable ordering, scalar quantization or product-TV bounds.

**Verification.** Eight Lean 4.36.0 modules; 72 main and 7 burst named statements. Two isolated replay groups each compile at `--trust=0 -DwarningAsError=true` and run `leanchecker --fresh`, with complete axiom reports. The word-to-model assembly, full scheduler proof, randomized-path argument and asymptotics are written; the proof notes identify exactly what is checked. A finite CPU audit is not a proof of generality.

From this directory, run `python3 -B audit.py` and `python3 -B burst.py` (standard library). Check the package with `sha256sum -c SHA256SUMS`. With the matching official Lean binaries on PATH and the prebuilt Mathlib checkout in [the lock](toolchain-lock.json), run `MATHLIB_ROOT=/path/to/mathlib python3 -B verify.py` to check both CPU logs and both fresh kernel transcripts. No network, paid compute, trained models or personal data required.
