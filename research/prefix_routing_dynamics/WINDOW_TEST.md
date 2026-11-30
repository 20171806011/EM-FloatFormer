# A finite-window spectral test in the token coordinates

For row states, use ordered right products. Let $P_{a:t}=A_a\cdots A_t$ and let the empty prefix be $I$. Define the window dissipation matrix
$$
 W_{a:b}=\sum_{t=a}^{b}P_{a:t-1}
 \big[(1-\alpha_t^2)I+\alpha_t^2\beta_t(2-\beta_t)k_t k_t^\top\big]
 P_{a:t-1}^\top.
$$
All quantities can be computed from a frozen trajectory's gates and keys, even when the factors fail to commute. This test addresses the homogeneous physical contrast propagated through that trajectory.

**Identity.** $W_{a:b}=I-P_{a:b}P_{a:b}^\top$. Indeed the bracket equals $I-A_tA_t^\top$ since the key has unit norm. Each summand is the difference between two consecutive prefix Gramians. Summation telescopes. Thus for physical contrast row $x$, $xW_{a:b}x^\top$ is exactly the energy removed in that window. The key-dependent part of each summand is the squared overlap with the *transported* row $xP_{a:t-1}$ times $\alpha_t^2\beta_t(2-\beta_t)$. Discarding the transported factors can misassign the loss to a later token whose key never saw the unperturbed physical direction.

**Lossless directions.** If every $\alpha_t=1$ and $0<\beta_t<2$, then $\ker W_{a:b}=\bigcap_t k_t^\perp$. In fact, zero loss requires equality term by term. Orthogonality to the first key leaves the row fixed, so induction gives ordinary orthogonality to all subsequent keys. Conversely each common orthogonal direction is fixed. A single $\alpha_t<1$ makes the complete product strictly contractive in spectral norm, since all other factors are nonexpansive.

**Uniform exponential stability, with necessity.** For arbitrary finite-dimensional admissible exogenous streams defined on all intervals of interest, uniform constants $C<\infty,\rho<1$ with $\|P_{a:b}\|_2\le C\rho^{b-a+1}$ exist iff there are a fixed window length $N$ and $\delta>0$ with
$$
 W_{a:a+N-1}\succeq\delta I
$$
for every available length-$N$ window. Necessity follows by choosing $N$ with $C\rho^N<1$, then $\delta=1-C^2\rho^{2N}$. Sufficiency follows by partitioning into complete windows, each of norm at most $\sqrt{1-\delta}$, and a remaining nonexpansive suffix. If $\delta=1$, every full window has zero product; any $\rho\in(0,1)$ works with an adjusted constant. Short horizons are covered by changing $C$. This theorem requires neither a fixed periodic sequence nor normality of any product.

**Accelerated erasure.** For a physical subspace with basis columns $E$ and two suffix trajectories, all its rows retain at least as much norm after intervention iff $E^\top(\bar W-W)E\preceq0$. A strictly positive eigenvalue gives a physical direction with strictly greater energy loss. The associated quadratic form splits into local token contributions by the defining sum, so it provides an observable intervention diagnostic. The analogous final-read SNR test includes the readout and noise geometry, as derived in [DYNAMICS.md](DYNAMICS.md). When future keys are state dependent, compute separate suffixes for each input; the fixed-trajectory Gramian alone measures only the direct propagation contribution.
