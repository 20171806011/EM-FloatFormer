# Noisy-history frontier: scaling and a sharp alignment obstruction
### Written supplement, separate from the frozen exact finite core

The circuit of results is as follows. The finite core identifies an optimal persistent message for any finite experiment whose posterior superlevel sets have a single interval order. This supplement derives a simultaneous large-alphabet/large-read limit and gives a graph-theoretic boundary for arbitrary alignment. The limit, Bayesian noise coupling, and graph reduction below are written proofs, not Lean or hardware claims. The core checks the finite interval theorem and the per-color rational inequality used in the boundary.

## 1. A sharp many-read scaling law

Let a uniformly distributed latent index $X$ take $n$ values on the midpoint grid
$$\theta_i=a+\frac{(b-a)(i+1/2)}{n},\qquad
0<a<b<1,\quad i=0,\ldots,n-1.$$
Observe $t$ independent Bernoulli outcomes with parameter $\theta_X$. No read may use hidden encoder information other than the stored label and the decoder's declared outputs. The memory holds one of $r$ labels. Successful decoding identifies the index, not just a neighborhood in parameter space. Let $P^*_{n,t,r}$ be optimal average-world and average-noise success at this budget.

Put $L=b-a$. In the simultaneous regime $t\to\infty$, $\sqrt t/n\to0$ and $rL\sqrt t/n\to\lambda\in[0,\infty]$,
$$\boxed{
P^*_{n,t,r}\longrightarrow
F(\lambda)=\frac1L\int_a^b
 \left[2\Phi\!\left(\frac{\lambda}{2\sqrt{\theta(1-\theta)}}\right)-1\right]d\theta .
}$$
Here $\Phi$ is the standard normal cdf and $F(\infty)=1$. For fixed target error $0<\varepsilon<1$, the smallest support is
$$\boxed{
r^*_{n,t}(\varepsilon)\sim
 \frac{\lambda_\varepsilon}{L}\frac n{\sqrt t},\qquad
 F(\lambda_\varepsilon)=1-\varepsilon .
}$$
Thus at this scale the optimal log memory support drops by $\tfrac12\log_2 t$ relative to order-$n$ support at a fixed finite read horizon. This is an asymptotic in the stated dense grid, not a claim about time, entropy of a device, or hardware energy.

### Proof

The exact finite formula in the core applies, since $\theta_i^s(1-\theta_i)^{t-s}$ is positive log-concave on the grid. The modal envelope is not just an upper bound: $i\bmod r$ and conditional MAP attain it for every count $s$ before or after the asymptotic.

Let $z=s/t$. Uniformly for $z$ in an interior interval $[a+\delta,b-\delta]$, the posterior calculation uses
$$\ell_z(\theta)=z\log\theta+(1-z)\log(1-\theta),\quad
 V_z=z(1-z),\quad u=\sqrt t(\theta-z).$$
Write $v_{t,z}(u)=\exp[t(\ell_z(z+u/\sqrt t)-\ell_z(z))]$. On $|u|\le M$ and for fixed $\delta,M$,
$$v_{t,z}(u)=\exp(-u^2/(2V_z)+O(M^3/\sqrt t))$$
uniformly. This is the derivative-zero Taylor expansion at $z$; the third derivatives are uniformly bounded in a compact interval strictly inside $(0,1)$. Over the full candidate support $[a,b]$, the second derivative $\ell_z''(\theta)=-z/\theta^2-(1-z)/(1-\theta)^2$ is at most $-1$, giving the envelope $v_{t,z}(u)\le e^{-u^2/2}$.

For an explicit grid argument, extend each lattice value as constant on its full cell of mesh $\Delta=L\sqrt t/n$ in the $u$ coordinate. The resulting piecewise constant function, zero outside the union of the cells, converges uniformly in $z\in[a+\delta,b-\delta]$ in $L^1(du)$ to $g_z(u)=\exp(-u^2/(2V_z))$. To see this, apply the uniform local Taylor expansion on a compact interval, use $\Delta\to0$ and uniform continuity, and then bound both tails by integrable Gaussian envelopes (with a shift $\le\Delta/2$ for the grid values). For large $t$ the original parameter endpoints lie outside any fixed $u$ compact uniformly in this $z$. The posterior normalization therefore converges after scaling to $\sqrt{2\pi V_z}$, uniformly bounded away from zero.

The largest $r$ grid weights can be chosen as one consecutive block: $\ell_z'$ has the sign of $z-\theta$, so a lower interior weight never separates two larger ones; ties can be taken by an adjacent extension. The mass of a block times $\Delta$ is the integral of the piecewise constant function over an interval of length $r\Delta$. The maximal Gaussian mass over intervals of this length is the centered one, by symmetry and monotone tails. The closest centered lattice block is feasible and has center displacement at most $\Delta/2$ for large $t$ if $\lambda$ is finite. The $L^1$ approximation bounds errors in *all* such intervals simultaneously. The conditional optimum, divided by the total posterior mass, thus converges uniformly on this interior to $2\Phi(\lambda/(2\sqrt{V_z}))-1$. For $\lambda=0$ the same bound gives zero; for $\lambda=\infty$ use monotonicity and any finite $\lambda'$ and then $\lambda'\to\infty$.

Finally, under the actual benchmark history, $S/t-\theta_X$ tends to zero in probability uniformly over the grid, by $\operatorname{Var}(S/t\mid X)\le1/(4t)$. The uniform grid law converges to the uniform law on $[a,b]$. Excluding a $\delta$ neighborhood of the endpoints costs $O(\delta/L)+o(1)$, after which the uniform approximation applies. Let $\delta\downarrow0$. The integral is continuous strictly increasing from zero to one. Monotonicity of the exact finite success in $r$ and bracketing the unique inverse prove the storage asymptotic.

## 2. The same one-read law can require order-$n$ memory at arbitrarily large read budget

Keep the identical grid and single-read mean $\theta_X$. Instead draw one random $Z\sim {\rm Beta}(A\theta_X,A(1-\theta_X))$ with fixed $A>0$, then use that same probability for the entire iid-conditional read history. Conditioned only on $X$, distinct outputs have covariance $\operatorname{Var}(Z\mid X)=\theta_X(1-\theta_X)/(A+1)>0$. All finite read strings remain strictly possible. The core's exact finite curve still applies by affine-factor log-concavity.

For every $t$ and $n$ a genie exposing $Z$ dominates any read history: a decoder knowing $Z$ and the stored label can recreate the legal history without access to $X$. Writing $f_\theta(z)$ for the beta density, even its per-output upper envelope gives
$$ P^*_{n,t,r}\le \int_0^1 U_r\big(n^{-1}f_{\theta_i}(z):i<n\big)\,dz
  \le \frac rn \int_0^1 \sup_{\theta\in[a,b]}f_\theta(z)\,dz .$$
The final integral is a finite constant depending only on $A,a,b$. Indeed the inverse beta normalizers are bounded on $[a,b]$, and the envelope is a constant times $z^{Aa-1}(1-z)^{A(1-b)-1}$, which is integrable. Thus for any fixed target $\varepsilon<1$ the optimum support is $\Theta(n)$, uniform over **all** read budgets; the matching order upper bound stores the index. This contrasts with the smaller order $n/\sqrt t$ above despite identical one-read sensor channels, priors and target functions.

For each fixed finite $n$, the genie envelope is also the actual limit as $t\to\infty$. The density $f_\theta(z)$ is log-concave in $\theta$: its log numerator is affine in $\theta$ and the beta normalizer is log-convex by Hölder's inequality applied to its integral. Hence the cyclic encoder attains the envelope at every $z$. Under this common fixed encoder the infinite read tape identifies $Z$ almost surely by the strong law. Conditional laws of $X$ given $Z$ and the memory label are not further updated by that tape, because the noise is conditionally independent of $X$ given $Z$. The posterior probabilities given the finite growing history and the label converge by the bounded martingale convergence theorem to those given $Z$ and the label. Taking the maximum over finitely many candidates commutes with this limit, then use bounded convergence. No rate of this fixed-$n$ convergence is required for the uniform order-$n$ lower bound.

## 3. A sharp Max-Cut boundary with full support and fixed row profiles

Fix a finite nonempty simple graph $G$ with $n$ named vertices. Let $r\ge2$ and append $r$ auxiliary possible latent states, with no graph edges incident to them. Put $N=n+r$ and take the prior uniform on all $N$ states. The late context is a graph edge $e$. Its single binary read obeys
$$K_e(+\mid x)=
\begin{cases}
h=\tfrac12+\alpha(N-2),&x\in e,\\
l=\tfrac12-2\alpha,&x\notin e,
\end{cases}
\qquad
0<\alpha<\min\{1/[2(N-2)],1/4\}.$$
The $-$ outcome is the complement. All values are strictly between zero and one, both outcomes have marginal $1/2$, and all contexts have identical sorted posterior row spectra: the threshold group $e$ has cardinality two, its complement has cardinality $N-2$. If graphs have the same number of vertices and named edge contexts, their priors, support families, response marginals, and individual context success curves are identical. Only the row-alignment incidence relation changes.

For a fixed encoding, let $j_e$ be the number of colors on the two endpoints. In each color the sum of the two conditional-report likelihood maxima (before division by $N$) is at most $1+(h-l)$ if the color occurs in $e$, and at most $1$ otherwise. This holds by cases: if both an endpoint and a nonendpoint have this color, the pair is $(h,1-l)$; if exactly one such type occurs the pair sums to one; if empty the sum is zero. Give the auxiliary states distinct colors. Then the complement of every edge contains all $r$ colors, so equality holds in every term and every context, for *any* coloring of the graph vertices. Thus the conditioned-on-context success of a common palette is exactly optimized by its edge cuts, with
$$P_e(e_{\rm code})=\frac rN+\alpha j_e
=\frac rN+\alpha(1+1\{e\text{ is cut}\})$$
under the saturated auxiliary labels, and at most that value for any alternative implementation.

With an arbitrary declared probability distribution $\pi$ on graph edges, the exact common-encoder average optimum is
$$\boxed{\frac rN+\alpha\big(1+\max_f\sum_e\pi_e
        1\{f\text{ divides the endpoints of }e\}\big)}.$$
For uniform contexts this is precisely Max-$r$-Cut divided by $|E|$. The average optimum cannot be improved by a lottery already independent of the state and known to the encoder and decoder. The deterministic worst-context optimum is $r/N+2\alpha$ if $G$ is $r$-colorable and $r/N+\alpha$ otherwise. A separately charged public lottery leads instead to the maximum, over distributions of cuts, of the minimum cut probability of a named edge; those are different objectives. Worst-row conditional success and worst-record decoding probability are not given by these two context expressions.

When $r=2$, even exact uniform-context optimization is as hard as [Simple Max-Cut in Garey, Johnson, and Stockmeyer](https://doi.org/10.1016/0304-3975(76)90059-1), despite one passive binary noisy read and identical local row spectra. When $r=3$, even whether the deterministic worst-context row envelope is attainable contains 3-colorability. This rules out a universal scalar threshold inventory solution for arbitrary alignment, not all efficient approximations or all broader structured classes.

Small exact example: a path on four vertices and a triangle plus isolated vertex have the same $(n,|E|)=(4,3)$. For $r=2$, two auxiliaries, and $\alpha=1/16$, the optimal context averages are $11/24$ versus $7/16$; deterministic worst-context values are $11/24$ versus $19/48$. The complete core replay checks both by enumerating the six-state encoders, independently of the reduction. This example changes only the overlap pattern of the high posterior threshold pair, not the detector's strength.

### Reproduction boundary

The core's exact rational script checks the finite witnesses and the Lean bounded row identities. The optional `asymptotic_probe.py` in this supplement only evaluates the exact finite binomial expression and limiting Gaussian integral using floating-point arithmetic at three grid sizes. It is a diagnostic, not a proof or a hardware observation, and the proof does not assume its numerical results. All error objectives above remain tied to the declared Hamming target and fixed legal observation contract.
