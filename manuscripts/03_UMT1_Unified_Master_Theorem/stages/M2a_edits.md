## Theorem II-A. What has to be edited?

### ED0. The proposed universally positive cushion is false

For every $n\ge1$, every $\rho_{\rm edit}>0$ and any of $G=\{1\},C_M,U(1)$, take $n$ independent fair signs and a nuisance phase $g\in G$ with its uniform law. Observations reveal the signs and phase; the group rotates the nuisance. Require a deterministic archive to answer any delayed position with zero error. Even with independent randomization the minimum is $2^n$ labels: conditional on almost every public seed, a positive-probability mixture of two distinct sign words in one label would make a distinguishing position ambiguous. Equivalently the signs must be a function of the label and seed. Store precisely the sign word. All further ports, if present, are independent of the source and one another, with strictly positive prices. They have zero value for both criteria at every history; depth zero and one-step stopping are sufficient.

Keep the answer branch immutable. A revised score for question $j$ changes by $\theta_j X_j$ with $\|\theta\|_2\le\rho_{\rm edit}$. When a correction is requested at index $i$, any common prescribed signed coefficient $|y|\le\rho_{\rm edit}$ is realized by $\theta=y e_i$. It changes the response in a **source-dependent** direction and preserves every old answer and every other score exactly. At baseline the revised head may have score $-y_0 X_i/2$ for all $i$ with fixed $0<y_0\le\rho_{\rm edit}$, so the edit $y_0 e_i$ actually reverses a binary decision. No retained data beyond the archive are used; the request is not the hidden sign. Everything is invariant pathwise. A nontrivial covariant output can also be obtained by multiplying by a separately supplied current frame, if that is an explicit free input.

Thus zero slack, zero excess error, no premature stops, and a positive useful protected radius coexist. If a strictly positive realized slack is required, additionally split one label using an additional observed invariant nuisance coin at encoding (not a public tape), giving rate increment $\ln(1+2^{-n})/n\to0$; or allow any positive budget increment without using it. Conversely a scalar edit with protected response $u$ required to stay exactly zero cannot achieve target change $u\ne0$ even with unlimited memory. Rescaling the edit coordinates can also change a parameter radius with no change in behavior. An architecture-independent number depending only on the group, question names, tolerance and parameter norm cannot be positive in general, nor can all systems succeed just because their archives are large. The missing inputs include the response geometry and the information not already determined by protected decisions.

**ED0a (no cushion despite a useful paid experiment and a nontrivial frame).** Fix one per-site task and repeat it at blocklength $n$. Use the same exact protected sign word $X^n$, but add iid fair signs $Z_i$ independent of it. The old service also predicts the queried $Z_i$ under FW1's prices and panel with $0<t<\beta<1$ and $d\ge2$. The panel is fresh, but the encoder may even see $Z^n$. Require mean paid loss at most $(1-t)/2$. Store only $X^n$. The prior at each panel is fair, so FW2 buys the whole panel strictly profitably for risk and for its matched nats price, with sound decisions at every reached history at lookahead $d$. The terminal sign mean is $\beta S_i$ where $S_i$ is the product of the $d$ replies. The paid target is met exactly. This does not weaken the original label lower bound: exact recovery of all $X_i$ is still required from the label alone. The base specification on a site and the product question rule are fixed throughout.

Give the editor one fresh GX1 pilot of positive energy for a new independent frame $g$ on $C_M$ or $U(1)$. For a correction requested at $i$, use the covariant response
$$
 \theta_i X_i S_i Q_g,\qquad Q_g=E(g\mid\text{pilot}),
 \quad \|\theta\|_2\le\rho_{\rm edit}.
$$
At baseline take zero. For a polarity $y=\pm1$ the request is to estimate $y c X_i Z_i g$, with fixed $0<c\le\min(1,\rho_{\rm edit}/\beta)$. The update $\theta=yc\beta e_i$ realizes exactly the posterior mean, changes no other site, preserves both old branches and gives squared error $c^2(1-\beta^2 E|Q_g|^2)<c^2$ by GX1. Neither $Z_i$ nor $g$ is supplied to the editor. All sign ports may use invariant pairs and the pilot rule transforms pathwise. Thus even with $\delta=\Phi(\beta)>0$, strict profitable continuation, a genuinely noisy output frame, a nonzero desired change and $K=d+1$ independent of length there is no positive necessary overhead. The same redundant-label split mentioned in ED0 is independent of $Z^n$ and so also works here. This is an existential counterexample, not a claim that every minimum-size encoder supports every edit.

### ED1. Exact protected linear inverse and local stability

Use Euclidean coordinates (a positive definite cost is whitened first). Let a finite linear edit $u$ satisfy $Hu=0$ for all exact protected and equivariance constraints, and let the target change be $Au$. If $Z$ has orthonormal columns spanning $\ker H$, set $K_e=AZ$ and
$$
 \sigma=\min_{\|s\|=1}\|K_e^\top s\|,\qquad \rho=\rho_{\rm edit}.
$$
Use a nonempty target dimension; a missing row direction gives $\sigma=0$. Exactly the requests $y$ with $K_e K_e^\dagger y=y$ and $\|K_e^\dagger y\|\le\rho$ are possible. The unique minimum-cost edit is $ZK_e^\dagger y$ for feasible $y$. The largest centered target ball has radius $\rho\sigma$, positive for $\rho>0$ exactly when
$$
 {\rm rank}\binom H A-{\rm rank}\,H=\dim y.
$$
Here $K_e^\dagger$ inverts the restriction to the orthogonal complement of the kernel onto its image and sends the orthogonal complement of the image to zero. These statements follow because $u=Zv$, every solution for $v$ is the minimum solution plus an orthogonal kernel vector, and the support in direction $s$ is $\rho\|K_e^\top s\|$ by Cauchy–Schwarz. Separation gives the ball criterion. Projecting the stacked image onto its first component gives the rank difference. The same argument treats shared channels by stacking their rows **before** computing the nullspace.

For a $C^1$ response $(C,T)$ vanishing at zero with derivatives $(H,A)$ suppose the exact protected set near zero has a $C^1$ coordinate chart $\varphi$ at zero with derivative $Z$. Then $\sigma>0$ is equivalent to a local $C^1$ right inverse through zero on this set, and to solvability for every sufficiently small $y$ with $\|u\|\le M\|y\|$ for some finite $M$. The infimum amplification is $1/\sigma$ for $\sigma>0$. Indeed $f(v)=T(\varphi(K_e^\dagger v))$ has derivative identity at zero. On a small closed ball its difference from identity is Lipschitz with constant $\eta<1$ by integrating the derivative. Iterating $v\mapsto y+v-f(v)$ stays in that ball for $\|y\|\le(1-\eta)$ times the radius and converges by the geometric-series bound to the unique fixed point there. The solution is Lipschitz in $y$ with constant $1/(1-\eta)$; substitution in the first-order expansion gives derivative $Df(v)^{-1}$, continuous since the derivatives stay within $\eta$ of identity. The lifted derivative at zero is $ZK_e^\dagger$, whose norm is $1/\sigma$ (equivalently use the unit-ball support criterion). Conversely, for each unit $s$ let $y=ts$, take $t\downarrow0$ and extract a convergent subsequence of $u/t$. Its limit lies in $\ker H$, maps to $s$ and has norm at most $M$. This proves necessity and the best asymptotic constant. A tangent nullspace alone is not enough: $C(u)=u^2$ has derivative zero but isolates zero.

### ED2. A finite-step certificate with the quantifiers in the right order

On $\|u\|\le\rho$ with positive input and output dimensions, consider **all** $C^{1,1}$ responses $F$ with $F(0)=0$, $\|DF(0)-J\|\le\eta$, and derivative Lipschitz constant at most $L$. Here $\eta,L\ge0$ and matrix norms are induced Euclidean norms. Exact protections already eliminated by structure need not be charged again. For a request $b$ write
$$
 \begin{aligned}
 g(r)&=\eta r+Lr^2/2,\qquad h_s(a)=\max_{0\le r\le s}(ra-g(r)),\\
 d(r)&=\max_{\|z\|=1}(z^\top b-r\|J^\top z\|).
 \end{aligned}
$$
Let $S_r=\{u:\|u\|=r\}$. For the residual $\|F(u)-b\|$ the following three optima are exact:
$$
\begin{aligned}
 v_-&=\inf_F\min_u\|F(u)-b\|
    =\min_{0\le r\le\rho}[\operatorname{dist}(b,JS_r)-g(r)]_+,\\
 v_*&=\sup_F\min_u\|F(u)-b\|
    =[\min_{0\le r\le\rho}(d(r)+g(r))]_+\\
    &=[\max_{\|z\|=1}(z^\top b-h_\rho(\|J^\top z\|))]_+,\\
 v_+&=\min_u\sup_F\|F(u)-b\|
    =\min_{\|u\|\le\rho}(\|Ju-b\|+g(\|u\|)).
\end{aligned} \tag{ED2}
$$
These are respectively possibility, retuning after identifying the model, and delivery from the given bounds alone. For a narrower true class the outer class still gives safe one-sided tests, not necessarily equalities.


**Proof.** Integration gives $\|F(u)-Ju\|\le g(\|u\|)$. For $u\ne0$, $w=u/\|u\|$, every point of this error ball occurs via $F(x)=Jx+v(\eta w^\top x+L\|x\|^2/2)$, $\|v\|\le1$. This proves $v_-$ and $v_+$; zero is immediate.

We record the elementary fixed-point fact used here. A continuous self-map of a nonempty compact convex body in finite dimension has a fixed point. Embed the body in a simplex and first project to the body by nearest point, unique by strict convexity of squared distance and continuous by compactness and uniqueness. On the simplex subdivide repeatedly by face barycenters: simplices of one subdivision correspond to nested faces, covering by ordering barycentric coordinates and expressing a point via their successive differences times face sizes. The mesh shrinks at least by the factor $d/(d+1)$ in dimension $d>0$ since for nested faces one barycenter is a mixture of the other and the remaining vertices. Unless already fixed, label each vertex $x$ by a coordinate $i$ with $x_i>F_i(x)$ in barycentric coordinates. The label belongs to its face. The number of fully labeled small simplices is odd: induct from dimension zero, counting incidences of facets carrying precisely the first $d$ labels. Interior facets count twice; on the boundary only the facet opposite the last label contributes and the inductive count is odd. Each small simplex contributes zero or two unless fully labeled, when it contributes one. A subsequential limit of fully labeled simplices as the mesh shrinks has $x_i\ge F_i(x)$ for all $i$, hence equality by the unit sum. The extension has image in the original body, so the point belongs to it.

Write $E_r=J\{\|u\|\le r\}$, $D(u)=F(u)-Ju$. The map $u\mapsto J^\dagger\operatorname{proj}_{E_r}(b-D(u))$ sends the $r$-ball continuously to itself. At a fixed point the residual is $\operatorname{dist}(b-D(u),E_r)\le[d(r)+g(r)]_+$: the distance to a compact convex set is the positive part of the largest unit-normal support violation, by the nearest-point inequality. Conversely for a unit $z$ put $a=\|J^\top z\|$ and $w=J^\top z/a$ for $a>0$, zero otherwise. The admissible response
$$
 F(x)=Jx-z(\min(a,\eta)w^\top x+L\|x\|^2/2)
$$
satisfies $z^\top F(x)\le h_\rho(a)$ everywhere. This proves opposite bounds on $v_*$.

For equality we justify the apparent minimax exchange on a **nonconvex sphere**. First suppose $J$ has full row rank. For each $r>0$, all maximizers of $d(r)$ have the same $\|J^\top z\|$. Outside the ellipsoid the closest point gives the unique maximizing direction; on its boundary the normal is unique by the positive definite quadratic boundary equation. Inside let $\delta=-d(r)>0$. The ball centered at $b$ of radius $\delta$ lies inside by support comparison and touches at $b+\delta z$ for every maximizing $z$. In principal axes write the ellipsoid as $D_0 B_r$ for a positive diagonal $D_0={\rm diag}(s_i)$ (diagonalize $JJ^\top$). The contacts are nearest boundary points $D_0v$, $\|v\|=r$. They all solve
$$
 (D_0^2+\lambda I)v=D_0 b,\qquad \lambda\ge-\min_i s_i^2
$$
for a common $\lambda$. To see this, decrease $\lambda$ from infinity: the length of $(s_i b_i/(s_i^2+\lambda))_i$ grows continuously until reaching $r$, or has a limit at most $r$ at the endpoint. In the latter case the right side vanishes on the minimum eigenspace; use that space to fill the missing length. For any other $v'$ on the sphere the increase of squared distance is exactly $(v'-v)^\top(D_0^2+\lambda I)(v'-v)\ge0$, and equality forces the same equation. Thus $\|J^\top z\|=\|D_0z\|=|\lambda|r/\delta$ at all contacts.

Left and right derivatives of the upper envelope of affine functions $d(r)$ are the smallest and largest active slopes: compare with one fixed maximizer, then take a convergent subsequence of maximizers at neighboring radii for the opposite bound. Hence $d$ is differentiable for $r>0$. At a minimizer $r_0>0$ of $g+d$, any active $z$ has the same derivative there, so the convex function $g(r)+z^\top b-r\|J^\top z\|$ is also minimized there, including the one-sided condition at $\rho$. At zero use the unique maximizer for $b\ne0$ or the smallest singular direction if $b=0$. This gives a saddle and equality of the two bounds. For a rank-deficient matrix augment it by columns $\epsilon I$; the two scalar objectives change uniformly by at most $\rho\epsilon$. Let $\epsilon\downarrow0$. The singleton case $\rho=0$ follows directly. $\square$

For example, the largest Euclidean request ball deliverable to tolerance $\tau\ge0$ using a **single action per request for all models** has radius
$$
 \tau+h_{r_\tau}(\sigma_J),\quad r_\tau=\max\{0\le r\le\rho:g(r)\le\tau\},
 \qquad \sigma_J=\min_{\|z\|=1}\|J^\top z\|.
$$
Indeed its full feasible set is the compact convex set of $Ju+v$ with $\|u\|\le\rho$ and $\|v\|+g(\|u\|)\le\tau$. Its support is $\tau+h_{r_\tau}(\|J^\top z\|)$ on unit directions. ED2 gives the possibly larger retunable radius $\tau+h_\rho(\sigma_J)$. In particular $\tau=0$ and strictly positive uncertainty away from zero can preclude all nonzero robust requests despite a positive retunable radius. A finite record without derivative control cannot certify even the derivative in general: on the zero-response path with finitely many nonzero tested points $x_i$, the polynomials $0$ and $Ju\prod_i\|u-x_i\|^2/\|x_i\|^2$ agree at all observations while realizing different derivatives at zero.


### ED3. The transcript itself as a protected edit space

Let $Z$ be a finite **frozen** transcript. Independent edit blocks $u_z$ have $\|u_z\|\le\rho_z$. In a common linear edit the targets and protected outputs are respectively $\sum_z A_z u_z$ and $\sum_z H_z u_z$, where any probabilities are incorporated into the matrices. Require $\|\sum_z H_z u_z\|\le\zeta$ for $\zeta\ge0$. Then the full support in direction $s$ of possible targets is
$$
 \inf_v\left\{\zeta\|v\|+\sum_z\rho_z\|A_z^\top s-H_z^\top v\|\right\}. \tag{ED3}
$$
Indeed add an independent ball of radius $\zeta$ to the protected output and require the sum to be zero. The image of these compact convex inputs in (protected output, directional score) space is compact convex. A point at zero protected output and score strictly above the best separates, and the score coefficient of the upper separating normal must be positive by comparison with the best point. Normalize it to one, compute the support by aligning each input vector, and let the excess tend to zero. The reverse inequality follows by substitution. This also proves the formula for exact protection even if there is no interior feasible point.

Now let $S=\pm1$ be the delayed truth, $W$ the context before the new reads and $Z$ the transcript including $W$. Let $D_Z$ be the Bayes bit error. Suppose each leaf has the same ED1 protected linear map, norm budget $\rho$ per block, and the request is for the **mean signed response** $E[S A u_Z]$, not for the realized truth at each leaf. The exact centered ball radius is
$$
 \mathfrak r_Z=\rho\sigma E|m_Z|=\rho\sigma(1-2D_Z),\qquad m_Z=E(S\mid Z).
 \tag{ED3a}
$$
In fact the achievable set is $E|m_Z|$ times the protected ellipsoid: add independent scaled copies and use symmetry and convexity, or choose a common feasible vector times $\operatorname{sign}(m_Z)$. For measurable contexts the same argument uses $E[m_Zu_Z]\in\ker H$ of norm at most $\rho E|m_Z|$ and the measurable sign rule for attainment. All original outputs constrained by $Hu_z=0$ are unchanged pointwise. Formula (ED3a) yields the exact same-transcript identity
$$
 \mathfrak r_Z-\mathfrak r_W=2\rho\sigma\Delta_{01}.
$$
Apply DR3 **within each starting context**, not by substituting the pooled error for a prior. This identity concerns one design, not two independently optimized modules.

**Exact allocation across contexts.** Put $e_w=\min_s P(S=s|w)$ and $H_{\rm rem}=E h(e_W)-I(S;Z|W)$. If the conditional experiments may be chosen freely, at fixed total information the exact interval for the error improvement (multiply by $2\rho\sigma$ for radius growth) is
$$
 \left[
  \max\{0,D_W-H_{\rm rem}/(2\ln2)\},\
  D_W-E\min(e_W,t)
 \right],\qquad
 E h(\min(e_W,t))=H_{\rm rem},\quad 0\le t\le1/2 .
 \tag{ED3b}
$$
For the lower endpoint, the entropy chord gives the bound. When $H_{\rm rem}\ge2D_W\ln2$, mix the zero-gain experiments at each context's two entropy endpoints in DR3, with a common mixing fraction. Below that level use a common fraction of each chord entropy, attaining the lower endpoint again. For the upper endpoint, the remaining errors $r_w$ obey $0\le r_w\le e_w$ and $E h(r_W)\ge H_{\rm rem}$. For $0<t<1/2$ concavity and monotonicity of $h'$ give
$$
 h(r_w)-h(\min(e_w,t))\le h'(t)(r_w-\min(e_w,t)):
$$
when the cap is active the increment is nonpositive and the slope there is at least $h'(t)$. Averaging proves the lower bound on remaining error. DR3's two-posterior construction attains it for each $w$. Continuity gives a solution $t$; zero entropy or full initial entropy needs only perfect revelation or the constant experiments. Mix the extremizers to fill the interval. With panel constraints this is an outer interval. For example half resolved at one fixed sign and half fair, with only the latter measured through crossover $2/5$, gives errors $1/4,1/5$ and information $(\ln2-h(2/5))/2$. Pooling the priors before DR3 would incorrectly exclude this improvement.

In contrast, with scalar changes $|u_z|\le\rho$ and the **aggregate** protections $E(u_Z\mid W)=0$ on that same output, the maximum $E[S u_Z]$ equals
$$
 \rho\, E\!\left[\min_{v\in\mathbb R} E(|m_Z-v|\mid W)\right].
$$
The minimizer is a conditional median: choose the sign of $m_Z-v$ off its ties, and a fractional sign on ties to give conditional mean zero. The sign construction matches the absolute-deviation upper bound obtained by subtracting $v$. The value lies between $\rho\Delta_{01}$ and $\rho\min\{1-2D_Z,\sqrt{2I(S;Z|W)}\}$. For the lower bound take $u_Z=(\rho/2)(\operatorname{sign}m_Z-E(\operatorname{sign}m_Z\mid W))$ and use $m_W E(\operatorname{sign}m_Z|W)\le |m_W|$. For the upper bounds set $v=0$ or $m_W$ and use M2 and Cauchy–Schwarz. The lower coefficient cannot increase: at a fair root take $m_Z=1$ with probability $t<1/2$, otherwise $-t/(1-t)$, so $\Delta_{01}=t$ and the median value divided by $\rho$ is $t/(1-t)$. This example also explains why freezing a protected **mean** must not be reported as preserving every reference output.

