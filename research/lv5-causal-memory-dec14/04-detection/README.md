# What must be measured to certify a memory obstruction?

A field audit can answer **whether a past payload matters** without learning **how to use that payload**. This is a statistical identification result for a specific noisy feedback class, not a universal solution of causal realization.

Consider a bank of $d\ge 1$ random pad blocks between a payload receipt and the terminal read. Each block has a required anchor and two other bits. There are $N=4^d$ possible interaction masks. The true mask is fixed and unknown. Under one mode, knowing the old payload is useless; in the other, every pair of distinct payloads with the same old pad can be separated by **the same future receipts**. Exact optimum takes four versus $2^{n+1}$ intermediate labels for an $n$-bit payload, $n\ge2$. Yet every proper controlled read projection agrees, including the audit targets. Even an unlimited supply of unlabelled full records does not resolve the difference.

The audit has independent, truth-labelled trials. It retains $b$ bits **from the pad blocks**, not counting common side fields or the independent truth label. Set $B=2^{b-1}$, $1\le b\le2d+1$. Write $\rho$ for the generator’s known signed reliability, $0<\rho\le1/2$. At worst-case error at most $1/4$, with the trial channels precommitted but actual probe routing adaptive within each trial:

| What must the audit decide? | Sharp order of labelled trials |
|---|---:|
| Identify the obstruction, arbitrary $b$-bit streaming records | $\Theta((N/B)\rho^{-2}\log(2B))$ |
| Identify the same obstruction, affine $b$-bit records | $\Theta((N/B)\rho^{-2}\log(2N))$ |
| Learn a controller to U-excess strictly below $\rho/4$, even allowing nonlinear records | $\Theta((N/B)\rho^{-2}\log(2N))$ |

The **one-bit** audit can be as simple as carrying the XOR of each block’s anchor and the AND of its two other bits. It takes $\Theta(N/\rho^2)$ labelled trials, rather than the affine $\Theta(N\log N/\rho^2)$. It cannot recover the mask from that bit alone. This is an *identification-versus-implementation* separation, not an argument that one bit suffices to drive the device. Both costs are still exponential in $d$ at a fixed audit budget.

**A small example.** Two blocks, a five-bit payload and reliability $1/2$ give 16 possible masks. Multiply the signed truth contrast by the signed one-bit checksum, and average. Average the same product again, now with the addressed old sign $(-1)^{A_J}$ as an extra factor. In the easy plant the population means are $(\pm1/8,0)$; in the hard plant they are $(0,\pm1/8)$. The sign is unknown, but the nonzero coordinate tells us whether exact deployment needs 4 or 64 intermediate labels.

**A sharp per-record constraint.** In the relevant conditional-expectation Gram matrix, the sum of the $N$ directional energies is at most $B$. A streaming checksum plus the first $b-1$ free raw bits allocates exactly $B/N$ to *every* direction. This holds also when the last retained bit splits a pair. Capturing a proper subset of read blocks cannot substitute for this joint observation.

- [Proof, lower bounds and scope](PROOFS.md)
- [CPU checks](evidence/rational.txt) and [Lean kernel replay](evidence/kernel.txt)
- Baseline: [finite-read gluing, commit 7a4d0c2e](https://github.com/20171806011/EM-FloatFormer/commit/7a4d0c2e887582ec761d1db3f169c47ba837d19f)

Reproduce with Python's standard library: `python3 -B audit.py`. For the pinned Linux Lean 4.36.0 binaries and prebuilt Mathlib tree in `toolchain-lock.json`, set `PATH` to include Lean and run `MATHLIB_ROOT=/path/to/mathlib python3 -B verify.py`. This checks hashes, CPU transcript equality, every proof file from an empty directory at trust zero, per-module checker replay, the axiom list and the combined fresh replay. Verify distribution files with `sha256sum -c SHA256SUMS`. No measurements on a physical device, training data or GPU work are implied. No priority claim.
