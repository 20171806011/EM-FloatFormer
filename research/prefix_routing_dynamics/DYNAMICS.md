# Ordered perturbations and simultaneous erasure

States multiply transitions on the right. Empty products are identities. For a closed-loop stack the input change below is the total change of the input to this layer, including upstream changes. The map from adapter weight to these inputs must also be differentiated.

## Exact finite-displacement and tangent laws

Write $B_t=\beta_t v_t k_t^\top$, $K_t=k_tk_t^\top$, $A_t=\alpha_t(I-\beta_tK_t)$. Bars denote perturbed quantities, $\delta f=\bar f-f$, and $\bar\Phi_{i:j}=\bar A_i\cdots\bar A_j$. For matched initial states the following identity holds at every perturbation size:

$$
\delta S_T=\sum_{s=1}^T (S_{s-1}\delta A_s+\delta B_s)\bar\Phi_{s+1:T}.
\tag{1}
$$

Indeed $\delta S_s=\delta S_{s-1}\bar A_s+S_{s-1}\delta A_s+\delta B_s$. Iterate this identity. Interchanging which path supplies the prefix gives the equally exact formula with $\bar S_{s-1}$ and $\Phi_{s+1:T}$. Unequal initial states add $\delta S_0\bar\Phi_{1:T}$ in the first formula.

For any row $w$,

$$
\|wA\|^2=\alpha^2(\|w\|^2-\beta(2-\beta)(wk)^2).
\tag{2}
$$

Expand the square using $k^\top k=1$. Thus $\|A\|_2\le\alpha$ with equality in dimension at least two. For unit keys $k,l$, $\|ll^\top-kk^\top\|_2=\sqrt{1-(l^\top k)^2}\le\|l-k\|$ by diagonalization on their span. Subtracting the two formulas for $A,B$ one factor at a time gives

$$
\|\delta A\|_2\le |\delta\alpha|+\alpha(|\delta\beta|+\beta\|\bar K-K\|_2),\qquad
\|\delta B\|_F\le |\delta\beta|\|\bar v\|+\beta\|\delta v\|+\beta\|v\|\|\delta k\|.
$$

For the first inequality split $\bar\alpha(I-\bar\beta\bar K)-\alpha(I-\beta K)$ at $\alpha(I-\bar\beta\bar K)$. Consequently a nonasymptotic bound is the sum of $(\|S_{s-1}\|_F\|\delta A_s\|_2+\|\delta B_s\|_F)\|\bar\Phi_{s+1:T}\|_2$ in (1). Each gate, key or value increment is bounded by its segment Lipschitz constant times $\epsilon$. Keeping the ordered factors in (1) retains directionality lost in the norm bound.

At differentiability points denote directional derivatives along $u$ by $a,b,w,c$ for $\alpha,\beta,v,k$ respectively ($k^\top c=0$). Define $G_s[u]=S_{s-1}DA_s[u]+DB_s[u]$, where

$$
DA[u]=a(I-\beta K)-\alpha bK-\alpha\beta(ck^\top+kc^\top),\qquad
DB[u]=bvk^\top+\beta wk^\top+\beta vc^\top.
$$

The derivative of (1) is $J[u]=\sum_sG_s[u_s]\Phi_{s+1:T}$. For fixed finite $T$ and continuously differentiable maps the remainder is $o(\max_s\|u_s\|)$ at zero. A uniform quadratic remainder requires additional smoothness. For $C^1$ paths the exact finite error is also $\int_0^1 J(h+\tau\Delta)[\Delta]d\tau$, with states and suffixes recomputed at each $\tau$. For merely Lipschitz gates use (1), including at corners.

## Necessary and sufficient tests for three stability criteria

1. **Uniform first-order input gain.** Let $J_{s,T}u=G_s[u]\Phi_{s+1:T}$ and $V_s$ be the allowed linear space of token perturbations. For independently selectable $u_s\in V_s$, $\max_s\|u_s\|\le1$, the exact induced gain equals

   $$
   C_T=\max_{\|Z\|_F=1}\sum_s\|\Pi_{V_s}J_{s,T}^*Z\|_2.
   $$

   Dualize the Frobenius norm and choose each $u_s$ parallel to the projected adjoint. Thus bounded gain over a family of horizons/streams is equivalent to $\sup C_T<\infty$. For a tied adapter with tangent $u_s=D_s\xi$ and Euclidean parameter budget, the exact criterion is $\sup\|\sum_s J_{s,T}D_s\|_{2\to F}<\infty$. Over convex input domains a uniform derivative bound throughout the domain is equivalent to a uniform Lipschitz bound for the nonlinear map, by integration and differentiation (on the relative interior with continuous extension). Tokenwise contraction controls homogeneous errors and misses these inhomogeneous terms.

2. **No accelerated memory loss, finite perturbation.** Fix a row-code subspace with orthonormal basis columns $E$ and future inputs independent of the written amplitude. The difference between states encoding two prefixes propagates homogeneously if all suffix writes and gates match between those two prefixes on each path. Every encoded contrast then retains at least its baseline squared norm if and only if

   $$
   E^\top(\bar\Phi\bar\Phi^\top-\Phi\Phi^\top)E\succeq0.
   $$

   This is precisely the quadratic form inequality on all input contrasts. For a fixed output matrix and positive definite additive noise covariance replace the central identity between each product and its transpose by $Q\Sigma^{-1}Q^\top$. This tests the corresponding observable SNR. Retention of at least $c>0$ of initial energy is equivalent to $\inf_{\|u\|=1}\|\bar\Phi^\top Eu\|^2\ge c$. If suffix gates or writes depend on the encoded amplitude, use the full tangent or the full pair of state paths in (1).

3. **No clean-language drift.** For categorical softmax heads with finite logits, chain KL is zero iff the centered logit difference vanishes at every token on almost every baseline history. Apply the chain rule and strict positivity of conditional KL away from identical distributions. For a smooth tied parameter, at fixed finite horizon and vocabulary, the KL Hessian is the sum of expected $D\ell_t^\top(\mathrm{diag}(p_t)-p_tp_t^\top)D\ell_t$, where $D\ell_t$ includes state, query, and direct paths. Its kernel gives exactly the directions with zero quadratic coefficient. Strict prefix gating gives zero clean perturbation for every parameter. A bound on gate gradients independent of the memory subspace and prediction head cannot be necessary and sufficient for both endpoints: constant logits or a residual in the common gate nullspace are counterexamples.

## One key rotation, two losses

Take $d_k=2,d_v=1,\alpha=\beta=1$, $e=(1,0)^\top$, $u_\theta=(\cos\theta,\sin\theta)^\top$, $k_\theta=(-\sin\theta,\cos\theta)^\top$. Let $P_\theta=I-k_\theta k_\theta^\top=u_\theta u_\theta^\top$. A constant shallow feature 1 is mapped to displacement $\eta$ on the angle coordinate (rank one). Different token types specify the smooth key projections or fixed maps below. These can also be position-specific as in the model. With discrete token types one can interpolate angles by smooth bounded cutoff functions of the type coordinate. Take $0<\gamma<\gamma+\eta<\pi/2$ with $\theta=\gamma$ in the baseline and $\theta=\gamma+\eta$ under injection. $\eta$ may be arbitrarily small. The same residual is applied everywhere; constant projections ignore it.

**Physical prefix.** From zero, a single token with $v=X,k=e$ writes $Xe^\top$. In each two-token question block the retained rays are first $u_\theta$, then $e$, with $v=0$. On both paths the commutator $P_\theta P_0-P_0P_\theta$ has norm $|\sin\theta\cos\theta|>0$. One product returns an $e$-parallel row whereas the reversed one generally does not. The norm of each factor is exactly one. From $e^\top P_\theta P_0=\cos^2\theta\,e^\top$, after $m$ blocks the read $q=e$ has signal amplitude $X\cos^{2m}\theta$. The prefix writes are identical. With $X\sim N(0,1)$ and independent terminal noise $N(0,\sigma^2)$, $\sigma>0$, the information is

$$
I(X;Y)=\tfrac12\log(1+\sigma^{-2}\cos^{4m}\theta).
$$

Subtract the Gaussian entropies of output and noise. For every $m\ge1$ both the information and SNR strictly decrease after injection. The SNR ratio is $(\cos(\gamma+\eta)/\cos\gamma)^{4m}$. Its numerator's SNR derivative in $\eta$ at zero equals $-4m\tan\gamma$ times baseline SNR. The strict loss concerns a noisy observation; an attenuated nonzero amplitude in exact arithmetic still determines the source. A rational pair of retained rays is $(4/5,3/5)$ and $(3/5,4/5)$.

**Language.** For clean text with no physical prefix, repeat a three-token clock independent of generated symbols. Clear the state with $k=e$, then $k=e_2$, both with $v=0,q=0$. These orthogonal erasers have zero product. On the third token write $v=1,k=k_\theta$, and read $q=e$. Use binary logits $(y_t,0)$. Clearing steps yield fair bits on both paths. Every third-step first-symbol probability is $p_\theta=(1+\exp(\sin\theta))^{-1}$. The two clean sequence laws satisfy exactly

$$
D(P_\gamma^{(T_Q)}\|P_{\gamma+\eta}^{(T_Q)})
=\lfloor T_Q/3\rfloor\,D_{\mathrm{Ber}}(p_\gamma\|p_{\gamma+\eta}).
$$

The coefficient is positive for every admissible $\eta$. Its small-$\eta$ expansion starts with $p_\gamma(1-p_\gamma)\cos^2\gamma\,\eta^2/2$. The linear growth is in sequence KL. Experimental empirical mean NLL uses a different denominator and compares against observed text. The witness establishes simultaneous possibility for one adapter, one rotating key map and two panels. Identifying the causal path of the frozen 4B experiment would additionally need interventions. In this witness strict prefix gating removes the clean loss and restores the unperturbed physical suffix.
