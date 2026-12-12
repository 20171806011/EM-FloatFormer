# Finite-horizon memory for uniform conditional risk

For **integer $p\ge2$, real $0<\delta<1$, integer $H\ge\delta^{-1}$, $0<\alpha\le1/2$, $\eta=0$**, take the [analytic single-read experiment](MODEL.md) with no clock and iid private writes through fixed transition matrices. Let $S=\delta^{-2p/(p+2)}$. The minimum number of persistent pre-read names is

$$
\boxed{\displaystyle
\Theta_p\left(\min\left\{H,\ \delta^{-p},\
S\left[\ln\frac{2+H/S}{\alpha}\right]^{p/(p+2)}\right\}\right).}
$$

**The guarantee:** for each predetermined word of length at most $H$, the probability over one actual write trajectory of *any* prefix exceeding the conditional loss cap $31/32+\delta^2/32$ is at most $\alpha$. Each conditional loss already averages over physical truth, observation and late question. The auditor may inspect the writes when identifying a bad prefix. The input is not chosen in response to them. This is a supremum of per-word probabilities, **not** the probability that one tape handles all counterfactual words.

The [previous result](https://github.com/20171806011/EM-FloatFormer/blob/69cfe568c12b8a07a64a4dfca526207d8a9cb24a/research/causal-private-write-memory/README.md) separated fixed-word expected loss from a simultaneous all-word tape guarantee. Here the length and allowed chance of failure are explicit. At $p=2$ and fixed reliability, going from horizon $\delta^{-1}$ to $\delta^{-2}$ multiplies the order of private memory in **names** by $\sqrt{\ln(1/\delta)}$, not by $\delta^{-1}$.

* [Model and theorem](MODEL.md). Same two post-read labels throughout. All four letters remain legal; loads preserve a contracted part of the old physical state.
* [Lower bound](FIRST-HIT.md). A first-exit window theorem for arbitrary finite homogeneous Markov chains, proved by finite elimination of returns. One fixed load/idle ray forces the lower probability bound.
* [Upper bound](ENCODER.md). Aligned intervals above a threshold and a random grid below it. A two-sided exponential bound and an age-dependent potential pay for entering the grid without summing a per-date failure bound over the entire stream.
* [Matching scales and inversion](INVERSION.md). Explicit window ceilings, block counts, gain range and deterministic endpoints.
* [Formal scope, commands and independent oracle](COVERAGE.md). 120 new named Lean theorems, 257 reused. The scale inequalities connect to the actual protocols; the asymptotic inversion is written. A finite interior certificate brackets the private optimum between 131 and 188 bits where deterministic memory requires at least 197. This is an exact arithmetic comparison, not a hardware budget.

Run `bash verify.sh --cpu`, or `bash verify.sh --fresh` with the pinned tools. No empirical data, hardware inference or positive-speed-gap extension is claimed.
