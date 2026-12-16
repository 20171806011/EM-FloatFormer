**Conjecture 1 has a sharp negative theorem and a constructive positive theorem.** For a single affine scalar write, two separated points cannot both have arbitrarily large normalized sensitivity. The sharp universal bound is
\[
S(z_1)S(z_2)\le \frac{D L_{\rm read}^2}{(z_1-z_2)^2}.
\]
It survives nonorthogonality and positive RMSNorm epsilon. It does **not** prohibit a prompt-dependent linear head from placing a threshold anywhere. One can calculate exactly how much crossing slope and tail margin that head loses.

For the remedy, the proposed paired basis has constant norm and satisfies the claimed skew-bilinear inequality. Hard knots give uniform threshold margins and exact **bin** order. Continuous ramps give exact midpoint crossings and strict order wherever the features change. For hard knots, the \(2K\)-dimensional construction compresses **isometrically to \(K+1\) dimensions**, preserving its threshold margins and order scores. That is my first choice for the Stage 13 Arm O diagnostic.

## 1. Verdict table

Here `PROVEN` refers to the mathematical statement. The separate Lean verification status is in §6.

| Clause | Verdict | Result or counterexample |
|---|---|---|
| Unregularized, orthogonal, nondegenerate ray traces a circle arc with the stated speed | **PROVEN** | Its image is exactly an **open semicircle**. The speed is \(\sqrt D\,ab/(a^2+b^2z^2)\). |
| Global, same-side reciprocal secant, and endpoint compression bounds | **PROVEN** | All three follow from one algebraic norm identity. Positive epsilon preserves them with \(a_{\rm eff}\). |
| High center sensitivity forces large \(b/a\) | **PROVEN** | For \(S(0)\ge\Lambda>0\), \(b/a\ge\Lambda/(\sqrt D L_{\rm read})\) in the draft setting. The regularized centered version uses \(b/a_{\rm eff}\). |
| Off-center bound \(D L_{\rm read}/(\Lambda\delta^2)\) | **FALSIFIED** | Take \(D=2,\ h=e_1+ze_2,\ f(x)=4x_2,\ \delta=1\). Then \(S(0)=4\sqrt2,\ S(1)=2\), while the claimed upper bound is \(\sqrt2\). |
| Universal two-point product law and proposed equality condition | **SHARPENED** | Valid at every pair where normalization is defined. The constant is sharp. Equality for a particular readout also requires it to attain the Lipschitz bound at both points. |
| Replace \(a_\perp\) by \(a_{\rm eff}\) in the **exact** speed formula | **FALSIFIED** | This gives an upper envelope. For a collinear regularized ray the true speed decays as \(|z|^{-3}\), while the envelope decays as \(|z|^{-2}\). |
| Two tail limits imply a 1-bit representation or a mandatory classifier \(\mathbf1[E\ge\mu]\) | **FALSIFIED** | For \(h=e_1+ze_2\), the second normalized coordinate is strictly increasing on all of \(\mathbb R\). A constant frozen readout also gives the same decision in both tails. |
| A single normalized scalar write cannot express a movable threshold | **FALSIFIED** | For \(h=e_1+ze_2\), the head \(w=(-\tau,1)\) has numerator \(z-\tau\) for every \(\tau\). The denominator is positive. |
| Two columns eliminate saturation or forbid inhomogeneous thresholds | **FALSIFIED** | With \(h=e_3+z_1e_1+z_2e_2\), \(w=e_1-\tau e_3\) tests \(z_1\ge\tau\) exactly. At \(z_1=0\), sensitivity to \(z_1\) nevertheless tends to zero as \(|z_2|\to\infty\). |
| Constant-norm features plus orthogonal write columns imply constant hidden norm | **FALSIFIED** | Take \(h_0=e_3,\ R=[e_1,2e_2]\), and feature values \(e_1,e_2\). The hidden norms are \(\sqrt2,\sqrt5\). |
| Standard \(0/1\) thermometer or ordinary linear hats have constant norm | **FALSIFIED** | Thermometer squared norm equals the number of active knots. The hat \((1-t,t)\) has norm \(1\) at \(t=0\) and \(1/\sqrt2\) at \(t=1/2\). |
| A pure bipolar thermometer admits exact bin order through a skew bilinear form | **FALSIFIED** | The extreme bins give \(x\) and \(-x\). Every real skew matrix gives \(x^\top S(-x)=0\). |
| Paired basis has constant norm and a constant RMSNorm gain under a scaled isometry perpendicular to \(h_0\) | **PROVEN** | The normalized embedding is an explicit affine scaled isometry of feature space for each fixed \(h_0\). |
| Every paired step or ramp has both an exact zero at \(c_k\) and uniform margin everywhere | **FALSIFIED** | The step jumps over zero. A ramp crosses zero at its midpoint, with arbitrarily small margin nearby. For a ramp on \([0,2]\) the crossing is \(1\), regardless of any other declared \(c_k\). |
| Paired skew score satisfies the proposed lower bound and avoids antipodes | **PROVEN** | Each block satisfies the inequality independently. Nonzero paired codes lie in the nonnegative orthant and cannot be antipodal. |
| Finite steps or clipped ramps give strict order on **all** unequal real inputs, or guarantee frozen-model decisions | **FALSIFIED** | Two energies below every knot have identical codes. Even with distinct codes, \(f\equiv0\) is a frozen Lipschitz readout that distinguishes none of them. |

## 2. The single-ray theorem

Write \(d=\sqrt D,\ L=L_{\rm read}\). Assume first \(b=\|r\|>0\), and define
\[
v=r/b,\qquad z_*=-\frac{\langle h_0,r\rangle}{b^2},\qquad
p=h_0+z_*r,\qquad A=\|p\|,\qquad C=D\epsilon,\qquad B=\sqrt{A^2+C}.
\]
Thus \(p\perp v\), \(B=a_{\rm eff}\), and with \(u=z-z_*,\ t=bu,\ \rho=\sqrt{B^2+t^2}\),
\[
h(z)=p+tv,\qquad \gamma_\epsilon(z)=d\,\frac{p+tv}{\rho}.
\]
For a Lipschitz readout there need not be a derivative at a specified threshold. Define its pointwise sensitivity by
\[
S(z)=\limsup_{h\to0,\ h\ne0}
\frac{|f(\gamma_\epsilon(z+h))-f(\gamma_\epsilon(z))|}{|h|}.
\]
This equals the absolute derivative wherever the composition is differentiable, and always satisfies \(S(z)\le L\|\gamma_\epsilon'(z)\|\) at regular points.

### Geometry and speed

For \(A>0,\ B>0\), put \(e=p/A\) and \(\theta=\arctan(t/B)\). Then
\[
\gamma_\epsilon(z)=d\left(\frac{A}{B}\cos\theta\,e+\sin\theta\,v\right),
\qquad -\pi/2<\theta<\pi/2.
\]
For \(\epsilon=0\) this is the open semicircle of radius \(d\). For \(\epsilon>0\) it is an open half-ellipse. Nonorthogonality shifts its center in the input coordinate from \(0\) to \(z_*\).

Differentiating gives
\[
\gamma_\epsilon'(z)= db\,\frac{B^2v-tp}{\rho^3},\qquad
\|\gamma_\epsilon'(z)\|^2
=D b^2\frac{B^4+A^2t^2}{\rho^6}
=\frac{D b^2B^2}{\rho^4}-\frac{D b^2 C t^2}{\rho^6}.
\]
Consequently,
\[
\boxed{\quad \|\gamma_\epsilon'(z)\|\le \frac{d bB}{B^2+b^2u^2}.\quad}
\]
Equality holds throughout for \(\epsilon=0\), and at \(u=0\) for every \(\epsilon\). This proves the draft derivative in its original orthogonal setting and identifies the exact regularization correction.

The degenerate cases matter.

- If \(A=0,\ \epsilon>0\), the image is the open segment between \(\pm d v\), and the exact speed is \(d b C/(C+b^2u^2)^{3/2}\).
- If \(A=0,\ \epsilon=0\), normalization is undefined at \(z_*\). It is constant on each open side, with a jump between sides. Assigning a value at the missing point cannot make it differentiable there.
- If \(r=0\), the map is constant wherever defined. For small nonzero \(r\), the relevant quantity is \(b/B\). The peak speed is \(d b/B\), the characteristic input width is \(B/b\), and for \(\epsilon>0\) the peak is at most \(b/\sqrt\epsilon\). A small column can give a broad, weak signal over the entire operating interval.

### Two-point product, sharpness, and the missing square

Let \(u_i=z_i-z_*\) and \(\rho_i^2=B^2+b^2u_i^2\). Expansion gives exactly the proposed identity,
\[
\rho_1^2\rho_2^2-B^2b^2(u_1-u_2)^2
=(B^2+b^2u_1u_2)^2.
\]
Multiplying the two speed envelopes and applying the identity yields
\[
\boxed{
\|\gamma_\epsilon'(z_1)\|\,\|\gamma_\epsilon'(z_2)\|
\le \frac{D}{(z_1-z_2)^2},\qquad
S(z_1)S(z_2)\le \frac{DL^2}{(z_1-z_2)^2}.
}
\]
This proof requires no same-side assumption. In the singular collinear unregularized case, both speeds are zero at every admissible pair.

In the nondegenerate unregularized case, geometric equality holds **exactly** when \(A^2+b^2u_1u_2=0\). This forces \(z_*\) strictly between the points. For instance \(u_1=-A/b,\ u_2=A/b\) attains equality. For positive epsilon the product inequality is strict at distinct points with \(b>0\). Sharpness also holds over scalar Lipschitz readouts. On the circle, take \(m\) to be the intersection of the two tangent lines and \(f(x)=L\|x-m\|\). At each contact point its gradient is aligned with the tangent, so it attains both absolute speeds.

If \(S(0)\ge\Lambda>0\), the universal consequence for \(|z|\ge\delta>0\) is
\[
S(z)\le \frac{DL^2}{\Lambda\delta^2}.
\]
For the orthogonal centered ray \(S(0)\le d L b/a\), giving the draft's necessary leverage condition. The table's linear counterexample follows directly from \(f(\gamma(z))=4\sqrt2\,z/\sqrt{1+z^2}\). More strongly, **the draft bound fails for every \(L>1\)** for some readout. Take \(k=b/a\) and the tangent-intersection readout at \(0,\delta\). With \(\Lambda=S(0)\), the ratio of the actual \(S(\delta)\) to the draft bound is \(L(k\delta)^2/(1+(k\delta)^2)\), which exceeds one as soon as \(k\delta>1/\sqrt{L-1}\).

There is a sharper bound if the high-sensitivity point is known to be the geometric center. Set \(k_0=\Lambda/(dL)\). Maximizing \(dLk/(1+k^2\delta^2)\) over \(k\ge k_0\) gives
\[
S(z)\le
\begin{cases}
dL/(2\delta), & k_0\delta\le1,\\[2mm]
\Lambda/(1+k_0^2\delta^2), & k_0\delta\ge1
\end{cases}
\qquad (|z-z_*|\ge\delta).
\]
The two-point product law is more general. This centered bound is sharper because it uses the location of the speed maximum.

### Finite differences without calculus

Lift \(h(z)\) to \(X(z)=(h(z),\sqrt C)\). Its perpendicular component relative to \((v,0)\) has length \(B\). The physical \(\gamma_\epsilon\) is the orthogonal projection of \(d X/\|X\|\). Thus a chord bound for the lifted circle also bounds the physical chord, with the **original** multiplier \(d=\sqrt D\).

For any nonzero \(X,Y\), expanding the squares gives
\[
\|X-Y\|^2=(\|X\|-\|Y\|)^2+
\|X\|\|Y\|\left\|\frac{X}{\|X\|}-\frac{Y}{\|Y\|}\right\|^2.
\]
Apply this first to the two-dimensional representatives \((B,bu_i)\), whose lengths are at least \(B>0\). On the positive side, rescale them by positive factors to \((B/(bu_i),1)\), whose lengths are at least one. Finally compare the latter vector with \((0,1)\). The three results are
\[
\begin{aligned}
\|\gamma_\epsilon(z_2)-\gamma_\epsilon(z_1)\|
&\le d\,\frac bB\,|z_2-z_1|,\\
\|\gamma_\epsilon(z_2)-\gamma_\epsilon(z_1)\|
&\le d\,\frac B b\left(\frac1{u_1}-\frac1{u_2}\right),
&&0<u_1<u_2,\\
\|\gamma_\epsilon(z)-\operatorname{sign}(u)d v\|
&\le d\,\frac B{b|u|}, &&u\ne0 .
\end{aligned}
\]
Reflection gives the negative-side secant bound. On \(u_2>u_1\ge\delta\), the second bound is at most \(dB(z_2-z_1)/(b\delta^2)\). Every readout chord bound follows by multiplying by \(L\). The alternative squared identity in the question also holds, since
\[
(\rho_1\rho_2)^2-(B^2-b^2u_1u_2)^2=B^2b^2(u_1+u_2)^2.
\]

The epsilon caveat concerns both the constant and equality. The **physical** chord squared is the lifted chord squared minus \(DC(1/\rho_1-1/\rho_2)^2\). The lifted bounds therefore transfer, although the chords can differ. In particular, retaining \(A\) in the numerator of the reciprocal bound fails at \(A=0,\epsilon>0\), where it would predict zero for a strictly changing signal.

## 3. Threshold placement, margins, and two windows

### Optimal homogeneous linear threshold head

Assume \(A>0\). For a desired threshold \(\tau\) write \(s=\tau-z_*\), \(H=\sqrt{A^2+b^2s^2}\), and \(\rho_\tau=\sqrt{H^2+C}\). The unit vector
\[
w_\tau=\frac{A v-bs\,e}{H},\qquad e=p/A,
\]
is perpendicular to \(h(\tau)\). Its score with head norm \(L\) is
\[
g_\tau(z)=Lw_\tau^\top\gamma_\epsilon(z)
=\frac{dLAb(z-\tau)}{H\rho(z)}.
\]
The sign implements **every finite threshold**, including equality if the decision convention is \(g_\tau\ge0\). The same head on the raw hidden vector has score \(LAb(z-\tau)/H\).

Moreover, this head is optimal among all homogeneous heads of norm at most \(L\) that cross at \(\tau\). Such a head must be perpendicular to \(h(\tau)\). Its numerator slope is at most \(L\|\operatorname{proj}_{h(\tau)^\perp}r\|=LAb/H\), attained above. Hence
\[
\boxed{\quad
g_\tau'(\tau)=\frac{dLAb}{H\rho_\tau},\qquad
\lim_{z\to+\infty}g_\tau(z)=\frac{dLA}{H}.
\quad}
\]
For large \(|s|\), the optimal normalized crossing slope falls as \(|s|^{-2}\), and the optimal right-tail score falls as \(|s|^{-1}\). The raw score has slope \(LAb/H\) and grows without bound to the right. At the crossing itself every continuous crossing score has zero margin. These are three different quantities.

The outward margin statement extends to nonlinear readouts. If \(g=f\circ\gamma_\epsilon,\ g(\tau)=0,\ s>0\), the secant theorem gives \(\sup_{z\ge\tau}|g(z)|\le dLB/(bs)\). For \(s<0\) the corresponding outward bound is on the left.

When \(A=0\), a homogeneous linear head only has the scalar direction \(v\). With positive epsilon its only possible isolated crossing is \(z_*\), although an **affine** head with output bias can threshold the strictly monotone scalar at any finite point. With zero epsilon the two open sides each have a single code. For \(A>0\), even the unregularized normalized representation is injective on finite inputs. The “1-bit” description applies to its **two limiting vectors** or to a finite-resolution tail approximation. It does not identify the classifier, its crossing, or the number of distinguishable finite inputs. Under standardization \(z=(E-\mu)/s_E\), the geometric center corresponds to \(E=\mu+s_E z_*\).

One further counterexample is relevant to the remedy. If a skew head is available, the original single ray already admits **strict order at all finite unequal inputs**. Take \(J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)\) on the ordered plane \((e,v)\). Then
\[
\gamma_\epsilon(z_1)^\top J\gamma_\epsilon(z_2)
=\frac{DAb(z_1-z_2)}{\rho_1\rho_2}.
\]
The deficiency is the arbitrarily small score for separated decisions in the tails. A calibrated multi-knot code can improve that margin over the specified bins.

### Two-column injection

Let \(h=h_0+Rz,\ R=[r_1,r_2]\), \(\rho^2=\|h\|^2+C\). Where \(\rho>0\), its normalized Jacobian is
\[
J(z)=\frac d\rho\left(I-\frac{hh^\top}{\rho^2}\right)R.
\]

- **Radial magnitude and angular ratio behave differently.** Along \(z=tq\) with \(Rq\ne0\), the limit as \(t\to+\infty\) is \(d\,Rq/\|Rq\|\). The single-ray theorem gives radial speed \(O(t^{-2})\) away from any singularity. Changing the direction \(q\) by \(w\) changes the limiting code to first order by \(d\,P_{Rq^\perp}Rw/\|Rq\|\). Two independent columns can therefore retain a continuum of angular ratios. A rank-one write loses that extra direction, and \(Rq=0\) gives no radial change at all.
- **One window can crowd the other.** The matrix in parentheses has operator norm at most one, so \(\|\partial_i\gamma_\epsilon\|\le d\|r_i\|/\rho\). Hold \(z_1\) fixed and send \(|z_2|\to\infty\) with \(r_2\ne0\). The sensitivity to \(z_1\) is \(O(1/|z_2|)\). With \(h=ae_3+z_1e_1+z_2e_2\), this upper bound is attained at \(z_1=0\). Orthogonal columns alone do not prevent crowding.
- **An inhomogeneous threshold is a question about the numerator.** On the full two-coordinate domain with positive denominator, an oriented homogeneous head tests \(z_1\ge\tau\) independently of \(z_2\) exactly when it can satisfy
  \[
  w^\top r_2=0,\quad w^\top(h_0+\tau r_1)=0,\quad w^\top r_1>0.
  \]
  Equivalently, \(r_1\notin\operatorname{span}\{r_2,h_0+\tau r_1\}\). The equivalence follows by projecting \(r_1\) onto the orthogonal complement of that span. A baseline independent of both write columns supplies the intercept. With \(h_0=0,\ R=I_2,\ \epsilon>0\), a nonzero \(\tau\) is impossible for such a head. Even when the head exists, a large nuisance window can make its score arbitrarily small for a fixed offset from the decision boundary.

## 4. Constant-norm multi-knot theorem

Let \(K\ge1,\ c>0\), and let \(u_k(E)\in[0,1]\) be nondecreasing. Define the paired code in the question. Its norm calculation is exact,
\[
\|\psi(E)\|^2=\frac{c^2}{K}\sum_k[(1-u_k(E))+u_k(E)]=c^2 .
\]

### Hidden norm, write geometry, and perturbation

Suppose \(R^\top R=\beta^2 I,\ \beta>0,\ R^\top h_0=0\), and \(a=\|h_0\|\). Then
\[
\|h_0+R\psi(E)\|^2=a^2+\beta^2c^2,\qquad
\gamma_\epsilon(E)=\frac{d}{\rho_0}\bigl(h_0+R\psi(E)\bigr),
\quad \rho_0=\sqrt{a^2+\beta^2c^2+C}.
\]
Thus every feature-space chord is multiplied by exactly \(d\beta/\rho_0\). Every unit feature head \(w\) lifts to the unit hidden head \(Rw/\beta\), with score \(d\beta\, w^\top\psi/\rho_0\). This is the precise zero-distortion statement. A step code still has flat bins, and the actual frozen model still has to realize the readout.

A scaled isometry and baseline orthogonality are necessary if constant hidden norm is required for **every point of the feature sphere**. Comparing antipodal inputs first forces \(R^\top h_0=0\). Constancy of the remaining quadratic form on the sphere then forces \(R^\top R=\beta^2 I\). For a particular feature image these conditions are only sufficient. For example, orthogonal paired columns can have equal norms **within** each block and different norms **between** blocks, since each block contributes a fixed sum of squares.

For an approximately perpendicular baseline keep the scaled isometry and set
\[
h_E=h_0+R\psi(E),\quad q_E=\langle h_0,R\psi(E)\rangle,\quad
\rho_E^2=\rho_0^2+2q_E .
\]
Assume \(|q_E|\le\eta,\ 2\eta<\rho_0^2\). The squared pre-normalization norm lies within \(2\eta\) of \(a^2+\beta^2c^2\). More usefully, compare the actual output with the **same hidden vector** under nominal constant gain, \(\bar\gamma_E=d h_E/\rho_0\). Rationalizing the square roots gives
\[
\begin{aligned}
\|\gamma_\epsilon(E)-\bar\gamma_E\|
&=d\,\frac{\|h_E\|}{\rho_E}\frac{|\rho_E-\rho_0|}{\rho_0}\\
&\le
\boxed{\frac{2d\eta}{\rho_0\bigl(\rho_0+\sqrt{\rho_0^2-2\eta}\bigr)}}=:\Delta_\eta .
\end{aligned}
\]
Any \(L\)-Lipschitz readout changes by at most \(L\Delta_\eta\). For a lifted unit threshold probe \(w'=Rw_k/\beta\), subtract its nominal affine offset \(d\langle w',h_0\rangle/\rho_0\). Its step margin is then at least
\[
\frac{d\beta c}{\rho_0\sqrt{2K}}-\Delta_\eta .
\]
The offset matters for a prompt-dependent \(h_0\). A denominator bound alone does not center a physical readout. Also, \(D=2560\) supplies no deterministic small-\(\eta\) guarantee. A baseline can align with one codeword in any dimension. If the write Gram matrix also drifts by \(\|R^\top R-\beta^2I\|_{\rm op}\le\kappa\), use \(2\eta+\kappa c^2\) in place of \(2\eta\) in the **denominator perturbation** bound.

For two simultaneous constant-norm writes there is one further term, \(2\langle R_1\psi_1,R_2\psi_2\rangle\). Mutually orthogonal write subspaces eliminate it. Otherwise this cross term must be included in the perturbation budget.

### Thresholds, margins, and the order inequality

The unit head specified in the question gives
\[
w_k^\top\psi(E)=
\frac{c}{\sqrt{2K}}\bigl(\sqrt{u_k(E)}-\sqrt{1-u_k(E)}\bigr).
\]

- **Step.** With \(u_k=\mathbf1[E\ge c_k]\), the score is exactly \(-c/\sqrt{2K}\) below \(c_k\) and \(+c/\sqrt{2K}\) at and above it. This includes the equality case and gives a uniform signed margin. There is no zero.
- **Ramp.** With \(a_k<b_k\), the unique zero is \((a_k+b_k)/2\). Choose this midpoint to equal the intended \(c_k\). The same full margin holds on both plateaus. No positive uniform margin holds on the whole punctured neighborhood of \(c_k\).
- **Piecewise linearity.** The activation \(u_k\) can be piecewise linear. Its square-root embedding generally is not. In fact a nonconstant affine segment cannot lie on a Euclidean sphere, since the quadratic coefficient of \(\|x+ty\|^2\) is \(\|y\|^2\).

For the order proof take \(p=u_k(E_1)\ge q=u_k(E_2)\), and put
\[
X=\sqrt{p(1-q)},\qquad Y=\sqrt{q(1-p)}.
\]
Then \(X\ge Y\). Cauchy–Schwarz on \((\sqrt p,\sqrt{1-p})\) and \((\sqrt{1-q},\sqrt q)\) gives \(X+Y\le1\). Therefore
\[
p-q=(X-Y)(X+Y)\le X-Y.
\]
This proof includes the endpoints without dividing by \(X+Y\). Summing the block determinants proves the proposed formula and bound for \(S=\bigoplus_k J\),
\[
\boxed{\quad
\psi(E_1)^\top S\psi(E_2)\ge
\frac{c^2}{K}\sum_k\bigl(u_k(E_1)-u_k(E_2)\bigr)
\quad(E_1\ge E_2).\quad}
\]
Here \(S^\top=-S,\ S^\top S=I,\ \|S\|_{\rm op}=1\). The score is **strictly positive exactly when some knot changes**. For steps it equals \(c^2/K\) times the number of knots crossed. For ramps it gives strict order on an interval if every two distinct points in that interval change at least one activation. Clipped tails and uncovered gaps tie.

Strict order on all real inputs can be obtained by including a strictly increasing all-real activation. A uniform positive skew-score margin over all distinct real pairs is impossible for any bounded finite-dimensional code. An infinite bounded image has arbitrarily close codewords, and \(|x^\top Sy|=|(x-y)^\top Sy|\le\|x-y\|\|S\|_{\rm op}\|y\|\). Repeated codewords already give score zero.

### Which construction to use

| Construction | Mathematical guarantee | Engineering consequence |
|---|---|---|
| Pure bipolar thermometer \(\sigma\) | Constant norm and exact step thresholds. Extreme-bin antipodes defeat **every** pure skew bilinear form since \(x^\top Sx=0\). | A two-window linear head can still compare bin counts by subtracting \(\sum_k\sigma_k\) across windows. The impossibility is specific to the skew pairing. |
| Augmented bipolar thermometer | An anchor removes the antipodal obstruction. The balanced version below exactly preserves the hard paired code. | **Best first hard-knot control.** \(K+1\) projection columns per window, exact coordinate threshold heads, and no square roots. Fixed steps allow training of the write matrix, although they provide no useful gradient for knot location. |
| Paired continuous features | Equal-radius blocks, explicit threshold and order probes, and a unit-operator-norm skew head. | Best of these for independently placed smooth thresholds. The raw square-root ramp has unbounded one-sided derivatives at its endpoints. |
| Spherical hats on \(K+1\) ordered nodes | On a cell use \(c(\sqrt{1-t}\,e_j+\sqrt t\,e_{j+1})\). For an interior node \(k\), coefficients \(\operatorname{sign}(i-k)\) give an exact crossing. The dense skew kernel \(S_{ij}=\operatorname{sign}(i-j)\) gives strict order on the covered interval. | Only two active coordinates per input. Useful for local interpolation. The score near a node has no uniform threshold margin, clipped tails tie, and the dense comparison kernel does not have the paired kernel's unit-norm guarantee. |

For the hats, the order proof within one cell is the two-coordinate determinant above. Across distinct ordered cells every occupied index of the higher cell is at least every occupied index of the lower cell, with a strictly positive contribution for distinct energies. This also explains why the covered interval matters.

The most economical exact hard-knot construction is
\[
\phi(E)=\frac{c}{\sqrt2}\left(1,\frac{\sigma(E)}{\sqrt K}\right).
\]
Rotate each hard pair into its sum and difference coordinates. All \(K\) sum coordinates are identical, so a further orthogonal change of basis compresses them into one anchor coordinate. The other \(K\) coordinates are the scaled bipolar signs. This proves the isometry on the span of the code. Explicitly, let \(v_K=\mathbf1/\sqrt K\), let \(n(E)\) count crossed knots, and take
\[
T=\begin{pmatrix}0&-v_K^\top\\v_K&0\end{pmatrix}.
\]
Then \(\|T\|_{\rm op}=1\) and
\[
\phi(E_1)^\top T\phi(E_2)=\frac{c^2}{K}\bigl(n(E_1)-n(E_2)\bigr).
\]
Each sign coordinate still has margin \(c/\sqrt{2K}\). The raw augmented vector \((1,\sigma)\) also works after normalization, but its anchor weighting differs from this exact compression.

For trainable continuous knots, I would use angular pairs
\[
\frac{c}{\sqrt K}\bigl(\cos(\pi s_k/2),\ \sin(\pi s_k/2)\bigr).
\]
A clipped ramp \(t\) followed by \(s_k=3t^2-2t^3\) gives bounded continuous first derivatives for positive width, including at the joins. For \(s_1\ge s_2\) the block order term is \(\sin(\pi(s_1-s_2)/2)\ge s_1-s_2\) by concavity. This retains the lower bound in terms of the smoothed activation. Also, if the task only needs an order **decision**, the difference of single-window sums of coordinate contrasts is already a linear two-window score with the correct sign wherever the codes change. The hardware or frozen backbone need not implement the exhibited bilinear head to pass that particular decision.

## 5. Stage 13 prescription

**Run the representation change on oracle Arm O first, with the original two-column Arm O as the control.** The saved seed-1 report gives Arm O `63.0%` legal generation, `28.0%` challenge exact, `1.6%` threshold-flip both-correct, and `0.0%` direction-flip both-correct. In the separate replacement matrix, oracle query with the B0/B+ learned readout gave `22.0% / 22.8%`, while learned query with the exact comparator gave `52.2%` for both. Those results justify isolating the readout. They do not measure the proposed RMSNorm mechanism or its \(L_{\rm read}\). In particular, the report's flag-leverage statistic is a different quantity. [Arm O results](../../../research/stage12_pilot/results_seed1/STAGE12_A100_ANALYSIS.md#L37) · [Replacement matrix](../../../research/stage12_pilot/results_seed1/STAGE12_A100_ANALYSIS.md#L47)

The implementation distinction is consequential. `rms_norm_zero` implements the stated FP32 regularizer. Its explicit use on `h_in` is on the B0/B+ query path. The energy hook gathers two standardized values, applies `F.linear`, adds the flag and optional format writes, and returns a modified layer output. A downstream transformer with residual paths, several write sites, and energy-dependent hidden states is a richer system than \(f(\gamma(h_0+Rz))\) with fixed \(h_0\). The theorems establish a mechanism and give measurements that can test it. [RMS definition](../../../research/stage12_pilot/bridge_v12.py#L101) · [Query path](../../../research/stage12_pilot/bridge_v12.py#L1125) · [Energy write and residual return](../../../research/stage12_pilot/bridge_v12.py#L1364)

1. **Use the balanced \(K+1\) hard-step code for the first diagnostic.** Choose fixed knots from a prespecified task grid or training-only calibration, including the energy thresholds \(\tau^2\) where that is the task convention. Encode energy only. Keep oracle queries, RF slots, backbone, flag path, format treatment, and existing physical-zero/erasure semantics matched. For cross-window order, use common physical knot coordinates or explicitly account for the two windows' different standardizations. Equal standardized bin numbers need not mean equal physical energy. [Window standardization](../../../research/stage12_pilot/bridge_v12.py#L206) · [Slot construction](../../../research/stage12_pilot/bridge_v12.py#L1151)
2. **Control the joint write geometry and count the parameters.** Use a joint scaled-orthogonal frame with disjoint old/safe blocks, or measure its deviation if trained freely. Per active layer, a dense two-window write costs \(2D\) entries for the original, \(2D(K+1)\) for compressed hard knots, and \(4DK\) for full paired features. Include a parameter-matched control or use fixed frame columns with a budgeted trainable alignment. Match residual write RMS and training budget. Log the Gram error, baseline cross term, cross-window term, actual normalization gain, bin occupancy, and clipped-tail frequency per layer. Excessive write gain can attenuate the prompt even with perfectly constant energy-code norm.
3. **Measure feature access and native decisions separately.** For fixed prompts sweep energy across each threshold, then hold the threshold offset fixed while sweeping the other window. Record the analytic probe margin, the native legal-candidate log-odds, both-correct threshold and direction flips, and free-generation legality. An analytic probe that passes while native decisions fail identifies a downstream access or alignment problem. A probe that already loses its margin localizes a write, calibration, or baseline problem.
4. **Use the pilot's stricter stated target as the promotion rule.** I would predeclare at least `85%` both-correct on **each** threshold-flip and direction-flip family and at least `99%` legal generation before reopening learned-query work. The report also mentions `80%` for starting Step B, so the choice of the stricter threshold is a design decision. Report the denominators and uncertainty separately. The `69.9%` text-numerical ANS result is a legal-candidate diagnostic on a different metric, so it cannot serve as a measured baseline for both-correct flips. Add the smooth angular arm if hard knots establish access but leave within-bin resolution as the limiting factor. [Pilot promotion proposals](../../../research/stage12_pilot/results_seed1/STAGE12_A100_ANALYSIS.md#L68)

## 6. Lean 4.36.0 blueprint and verification boundary

**Two proof kernels were actually compiled.** Using Lean 4.36.0, the local mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the four requested elementary imports plus tactics, and `-DwarningAsError=true`, the stdin run exited `0` for `Stage12Math.C1.lagrange_two_point` and `Stage12Math.C1.quadrature_order`. The latter checks the full square-root order lower bound for \(0\le y\le x\le1\). Both `#print axioms` reports contained exactly `propext`, `Classical.choice`, and `Quot.sound`. The target C1 file is absent in this checkout. The remaining declarations below are a blueprint, with no full-file zero-warning or zero-`sorry` certification claimed. [Stage 10 import precedent](../../../research/stage10/formal/Stage10TheoremSuite.lean#L1) · [Pinned upstream toolchain](https://raw.githubusercontent.com/leanprover-community/mathlib4/fc4f59e5/lean-toolchain) · [Pinned square-root API](https://github.com/leanprover-community/mathlib4/blob/fc4f59e5/Mathlib/Analysis/Real/Sqrt.lean)

Use `namespace Stage12Math.C1`. Represent ambient vectors by `Fin D → ℝ`, define the dot product as a finite sum, and define Euclidean squared norm explicitly. This avoids accidentally using the sup norm on a function space. Represent paired codes by `Fin K → ℝ × ℝ`, with an explicit sum of block squared norms and determinants. Require \(D>0,\ K>0\) and state positive-denominator hypotheses wherever division is used.

```lean
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
```

I recommend the following public declarations for `research/stage12_math/formal/C1_RMSNormSaturation.lean`. Keep normalization algebra, sum rearrangements, and denominator positivity private.

| Public declarations | Exact obligation |
|---|---|
| `centered_ray_decomposition`, `ray_circle_or_ellipse` | Prove the shifted perpendicular decomposition and the normalized coordinate equation. State the open-arc image using a strictly positive perpendicular coordinate, with a separate collinear branch. |
| `ray_difference_quotient_tendsto`, `ray_speed_sq`, `ray_speed_le_envelope` | Prove the actual coordinate difference-quotient limit, identify its Euclidean squared norm, then prove the envelope and the \(Ct^2\) correction. |
| `lagrange_two_point`, `ray_speed_product`, `ray_speed_product_eq_iff`, `readout_sensitivity_product` | Prove the identity, the product at admissible distinct points, its geometric equality condition in the nondegenerate case, and the scalar Lipschitz corollary. |
| `center_leverage_tradeoff`, `one_power_lipschitz_counterexample` | Derive the center lower bound and off-center upper bound. Exhibit the \(D=2,L=4\) failure of the draft constant. |
| `normalized_chord_identity`, `ray_chord_global`, `ray_chord_same_side`, `ray_chord_to_endpoint` | Prove the finite norm identity and the three **regularized physical** inequalities via projection. |
| `collinear_ray_cases`, `threshold_head_optimal`, `threshold_slope_and_tail` | Separate the singular and regularized collinear cases. Give the explicit head, prove the numerator-slope optimum, and establish the exact crossing slope and tail limit. |
| `two_write_radial_limit`, `two_write_crowding`, `two_write_threshold_iff` | State the directional limit for \(Rq\ne0\), the coordinate bound, and the three dot constraints for the full-domain inhomogeneous threshold. The span equivalent can be proved by finite-dimensional projection or an elementary two-vector Gram calculation. |
| `scaled_write_norm`, `scaled_write_chord`, `write_gain_perturbation`, `perturbed_step_margin` | Expand the Gram and cross terms, transfer feature chords, rationalize the actual gain, and retain the affine baseline offset in the margin theorem. |
| `thermometer_sqnorm`, `skew_antipodal_zero`, `bipolar_extremes_indistinguishable` | Prove the \(0/1\) count and the skew obstruction. For a finite matrix, derive \(x^\top Sx=-x^\top Sx\) by swapping sum indices. |
| `paired_sqnorm`, `paired_step_margin`, `paired_ramp_sign` | Prove constant norm, exact step values including knot equality, and ramp sign relative to \(u_k=1/2\). |
| `quadrature_order`, `paired_skew_isometry`, `paired_order_bound`, `paired_order_pos_iff` | Prove the scalar block inequality, norm preservation of the block rotation, the summed lower bound, and strictness iff at least one ordered coordinate changes. |
| `paired_step_order_exact`, `augmented_step_gram`, `augmented_step_order` | Prove exact bin-count score, equality of paired and compressed Gram products, and the balanced anchor construction's identical skew score. |

Two details make the elementary formalization substantive.

First, a formula named `speed` does not establish a derivative. Put \(\rho'=\rho(u+h)\) and rationalize
\[
\frac{1/\rho'-1/\rho}{h}
=\frac{-b^2(2u+h)}{\rho\rho'(\rho+\rho')}\qquad(h\ne0).
\]
For \(B>0\) the right side extends continuously to \(h=0\). The quotient of the full vector is \(d\) times the sum of \(bv/\rho'\) and \((p+buv)\) times that expression. Taking the coordinate limits gives the derivative in §2 with only real square-root continuity and field operations. For the readout theorem one can encode “sensitivity at least \(\lambda\)” by requiring arbitrarily small nonzero \(h\) with difference quotient at least \(\lambda-\xi\) for each \(\xi>0\). This handles Lipschitz readouts at nondifferentiable points without introducing a fictitious scalar derivative.

Second, discharge order before clearing denominators or squaring. Record square-root nonnegativity and `Real.sq_sqrt` under explicit hypotheses. In `quadrature_order` the factorization \((X-Y)(X+Y)=p-q\) and \(X+Y\le1\) cover endpoints without a case split on a vanishing divisor. These two algebraic kernels are precisely the ones that passed the pinned compiler check.

The repository already has the appropriate final verification gate. It requires a one-to-one `#print axioms` report for public theorems and lemmas, checks the axiom whitelist, invokes warnings as errors, and accepts `--files` for a C1-only run. That full-file run is the outstanding machine-verification step. [Stage 12 declaration audit](../../../scripts/ci/stage12_math_lean_audit.py#L203) · [Pinned CI checkout](../../../.github/workflows/stage12-math-lean.yml#L34)