**Conjecture 3 should be split before formalization.** The spherical-square midpoint obstruction, its Jacobian identity, softmax CE convexity, and the linear intertwiner theorem all survive. Four claims need correction: the smoothed wall can have either curvature sign, the Stage 12 spike coefficient is **894.42**, the proposed softmax Frobenius bound is false, and weight sharing alone gives no guarantee about renaming modes in a Qwen prompt.

There is also a stronger empirical result than the reported stability scores. I paired the saved predictions for all 96 original and `7_symm_perm` examples. **B+ selected modes 7 and 2 with its two heads on both sides of every pair. B0 selected mode 2 with both heads on both sides of every pair.** All maxima were unique. Every challenge permutation moves every mode. Thus **each of the four learned heads scored 0/96 on top-1 query equivariance**. This establishes a query failure independently of the readout. [B+ predictions](../../../research/stage12_pilot/results_seed1/predictions/B+_challenge_set.jsonl) · [B0 predictions](../../../research/stage12_pilot/results_seed1/predictions/B0_challenge_set.jsonl) · [Permutation generator](../../../research/stage12_pilot/challenge_set.py#L718)

## Verdict table

| Clause | Verdict | Exact scope |
|---|---|---|
| 1. Fibers and midpoint | **PROVEN / SHARPENED** | Exactly \(2^m\) signed unit preimages. The displayed CE gap is correct. Every target of support at least two admits a strict midpoint witness for every \(0<\varepsilon<1\). Choosing an arbitrary active coordinate can reverse the inequality. |
| 1. Smoothed optimum | **FALSIFIED** in general | \(\hat p=p^*\) minimizes prediction-smoothed CE exactly when \(p^*\) is uniform on its positive support. The general optimizer is thresholded. |
| 2. Zero-coordinate wall | **PROVEN / SHARPENED** | Unsmoothed CE is singular at a missing positive-target coordinate. Smoothing gives an exactly zero normal derivative there. The normal curvature can be negative, zero, or positive. |
| 2. Spike, dead zone, A100 mechanism | **FALSIFIED** as stated | \(\sqrt{\alpha}\) is the peak scale of one gradient term. Its leading coefficient is \(894.42\,p_k^*/\|u\|\). The small-gradient width depends on the threshold, target mass, and radius. Clipping is verified. Spike causation and Adam update starvation are unverified. |
| 3. Vertex and Jacobian claims | **PROVEN / FALSIFIED in part** | The affine bounds and spherical Frobenius identity hold. Softmax also saturates. Its sharp near-vertex Frobenius upper bound is \(2\eta(1-\eta)\), which exceeds the proposed \(\sqrt2\,\eta\) for small \(\eta\). |
| 3. Regularizers | **PROVEN / SHARPENED** | Uniform reverse-KL has a nonvanishing restoring logit gradient and the claimed stationary floor. A sharper optimal floor is available. Shannon regularization also has an interior optimum, with different boundary gradients and a different floor. |
| 4. Softmax CE | **PROVEN / QUALIFIED** | Convex in logits and in a fixed-feature linear head. Interior targets have one minimizing line. Sparse targets have no finite stationary **logits**. Shared empirical weights can still have finite stationary points. |
| 5. Equivariance | **PROVEN / FALSIFIED in part** | The row characterization and invariant-input collapse hold, with a zero-vector qualification. Unseen-mode impossibility is false. A shared scorer is equivariant to reordering its keys. Equivariance to renaming text requires an additional feature/scorer identity. |

## 1. Fibers, midpoint, and the exact smoothed optimum

Write \(t=p^*\), \(q=\hat p(u)\), \(r=\|u\|_2>0\), and \(\alpha=\varepsilon/[d(1-\varepsilon)]\). Up to the additive constant \(-\log(1-\varepsilon)\), the objective is
\[
F(q)=-\sum_i t_i\log(q_i+\alpha).
\]

On the unit sphere, \(q=t\) iff \(u_i=\pm\sqrt{t_i}\) on the support and \(u_i=0\) elsewhere. This gives \(2^m\) points, each generating one ray under **positive scalar multiplication**. This theorem concerns the mathematical map. The implementation substitutes the uniform vector for \(r<10^{-8}\). It initializes \(P_{kj}\) with **standard deviation** \(D^{-1/2}\), hence variance \(1/D\). [Query implementation](../../../research/stage12_pilot/bridge_v12.py#L1135) · [Initialization](../../../research/stage12_pilot/bridge_v12.py#L910)

**KKT solution.** For a unique \(c>0\),
\[
\boxed{\quad q_i^{\rm opt}=(t_i/c-\alpha)_+,\qquad \sum_i(t_i/c-\alpha)_+=1.\quad}
\]
Indeed, \(t_i/(q_i+\alpha)=c\) on positive coordinates, and \(t_i/\alpha\le c\) on omitted coordinates. These conditions suffice by convexity. Normalization uniquely determines \(c\), hence \(q^{\rm opt}\). In particular, even a **positive** target coordinate can be omitted. At \(q=t\), the active ratios \(t_i/(t_i+\alpha)\) agree iff all positive \(t_i\) agree. Sparsity by itself does not decide the question.

**Midpoint.** In the proposed example let \(A=1-\varepsilon+\varepsilon/d\), \(B=\varepsilon/d\). The endpoints predict \((A+B)/2\) on each target coordinate after smoothing. The midpoint predicts \(A,B\). The gap is exactly
\[
\tfrac12\log\frac{((A+B)/2)^2}{AB}>0
\]
by strict AM–GM. The midpoint **squared Euclidean error** is \(1/2\). Coordinate-mean MSE is \(1/(2d)\). The chosen segment avoids the origin. For fixed \(h\ne0\), \(P_i=u^{(i)}h^\top/\|h\|^2\) lifts the entire segment, giving the strict violation for the single-example weight objective.

**Which sign can be flipped?** Start at \(q=t\), flip coordinate \(b\) between the two signed lifts, and take their midpoint. For \(0<t_b<1\), its distribution is \(q'_b=0,\ q'_i=t_i/(1-t_b)\) for \(i\ne b\). If \(b\) maximizes \(t_i\), then \(g_b=-t_b/(t_b+\alpha)\) minimizes the components of \(\nabla F(t)\). Moving mass away from \(b\) gives \(\nabla F(t)\cdot(q'-t)\ge0\). Since the positive-target \(b\)-coordinate changes, \(F\) is strictly convex along this probability segment. Thus \(F(q')>F(t)\) for **every** \(\varepsilon\in(0,1)\).

For an arbitrary fixed active \(b\), the gap tends to \(+\infty\) as \(\varepsilon\downarrow0\), because the midpoint loses that coordinate. At larger smoothing the gap can be negative. Take \(d=2,\ \varepsilon=1/2,\ t=(1/4,3/4)\), and flip the first coordinate. The smoothed midpoint prediction is exactly \(t\), while the smoothed endpoint prediction is \((3/8,5/8)\). The midpoint strictly **improves** CE. For a one-hot target \(e_b\), \(d\ge2\), the separate witness \(e_c\pm e_b\), \(c\ne b\), still proves nonconvexity. For \(d=1\) the map is constant.

## 2. Gradient, spike, and full stationary-set classification

The draft Jacobian and chain rule are exact. For unsmoothed CE, on the finite-loss domain,
\[
L_0=\log r^2-\sum_{i:t_i>0}t_i\log u_i^2,\qquad
\partial_kL_0=\frac{2u_k}{r^2}-\frac{2t_k}{u_k}\quad(t_k>0).
\]
Approaching a nonzero point of the wall with the other active coordinates fixed and nonzero gives \(L_0\to+\infty\), derivative \(-\infty\) from the right and \(+\infty\) from the left. A radial approach to the origin is different because \(L_0\) is scale invariant. The only finite-domain stationary points satisfy \(q=t\).

For \(0<\varepsilon<1\), define \(x_k=u_k/r\) and
\[
T=\sum_i\frac{t_iq_i}{q_i+\alpha},\qquad 0\le T\le\frac1{1+\alpha}.
\]
Then
\[
\boxed{\quad r\,\partial_k L_\varepsilon
=2x_kT-\frac{2t_kx_k}{x_k^2+\alpha}.\quad}
\]
At \(u_k=0\), all mixed Hessian entries in row \(k\) vanish, and \(e_k\) is an exact Hessian eigenvector with eigenvalue
\[
\boxed{\quad \lambda_k^\perp=\frac{2}{r^2}\left(T-\frac{t_k}{\alpha}\right).\quad}
\]
For fixed \(t_k>0\) and small \(\alpha\), this gives the proposed large negative curvature to leading order. The exact sign depends on \(t_k-\alpha T\). For example, at \(u=e_1\) with binary target \((1-s,s)\), the missing second coordinate has **positive** curvature whenever \(0<s<\alpha/(1+2\alpha)\). Also, a point on a wall can have a nonzero gradient along that wall, so calling the whole hyperplane a saddle manifold is incorrect.

**Spike and width.** When \(\sqrt\alpha\le1\), the absolute value of the second term peaks at \(|x_k|=\sqrt\alpha\). There,
\[
r|\partial_kL_\varepsilon|
=\left|\frac{t_k}{\sqrt\alpha}-2\sqrt\alpha\,T\right|.
\]
The full derivative need not peak at exactly the same location. At the Stage 12 settings,
\[
\alpha=1.2500125\cdot10^{-6},\qquad
\sqrt\alpha=0.00111804,\qquad \alpha^{-1/2}=894.42.
\]
The proposed 447 loses a factor of two. Near zero, for fixed \(t_k>0\) as \(\alpha\downarrow0\), the central band satisfying \(r|\partial_k L|\le\tau\) has asymptotic **half-width** \(\tau\alpha/(2t_k)\) in \(x_k\). An unscaled gradient threshold also depends on \(r\). There is no universal positive-width band of identically zero gradient.

**All stationary points for smoothed CE.** Let \(A=\{i:q_i>0\}\).

- If \(t(A)=0\), every such point is a global maximum. Directions within the target-zero subspace are flat, and each positive-target coordinate has negative normal curvature.
- If \(t(A)>0\), stationarity is equivalent to
  \[
  c=T=\frac{t(A)}{1+|A|\alpha},\qquad
  q_i=t_i/c-\alpha>0\quad(i\in A).
  \]
  Each admissible face gives its signed radial copies. The radial eigenvalue is zero. Each omitted coordinate has eigenvalue \(2(c-t_j/\alpha)/r^2\). On active angular directions \(h\) supported in \(A\) with \(h\perp u\), the Hessian quadratic form is
  \[
  \frac4{r^2}\sum_{i\in A}\frac{t_iq_i}{(q_i+\alpha)^2}h_i^2.
  \]
  Thus the remaining eigenvalues are those of this positive diagonal form restricted to the active tangent space.
- Such a point is a global minimum iff every omitted \(t_j\le\alpha c\), precisely the KKT test. A negative normal and an active angular direction give a saddle. At a singleton face with a negative normal, all omitted normals strictly negative give a strict angular local maximum. Otherwise a positive normal or an equality normal gives an increasing direction and hence a saddle. At equality \(t_j=\alpha c\), opening that coordinate alone increases loss at fourth order in \(u_j\), by strict convexity in the mass being moved.

For completeness, the Hessian also has an exact specification **away** from stationarity. Put \(v=u/r,\ Q=I-vv^\top,\ B=\operatorname{diag}(T-t_i/(q_i+\alpha))\), and \(W=\operatorname{diag}(t_iq_i/(q_i+\alpha)^2)\). Then
\[
\nabla^2L_\varepsilon=\frac2{r^2}
\left[B-2(vv^\top B+Bvv^\top)+2QWQ\right].
\]
On any wall the missing-coordinate eigenvalues above split off. The remaining spectrum depends on the active block. Radial scale invariance gives \((\nabla^2L)u=-\nabla L\), so the radial vector is a null direction at stationary points.

**Bounded-gradient losses.** For \(g=\nabla\Phi(q)\),
\[
r|\partial_k(\Phi\circ\hat p)|\le2\sqrt{q_k}\,\operatorname{osc}(g).
\]
This proves an \(O(\sqrt\eta)\) **gradient bound** wherever \(q_k\le\eta\) and the upstream oscillation is bounded. The corresponding normalized coordinate interval is \(|x_k|\le\sqrt\eta\). A threshold for gradient death must still specify the upstream bound, radius, and tolerance.

### What the A100 gradients establish

For batch size \(N\), the B+ auxiliary contribution to projection head \(a\) is exactly
\[
G^{\rm aux}_{P_a}=\frac{0.5}{2N}\sum_{i=1}^N
       \nabla_{u_{ia}}L_\varepsilon\,h_{{\rm norm},i}^{\top}.
\]
The two heads occupy different parameter blocks. Within each block the Frobenius inner product of two contributions is proportional to
\((\nabla L_i\cdot\nabla L_l)(h_i\cdot h_l)\). Opposite signs of a logit alone establish neither cancellation nor reinforcement. Indeed, \(h,-h\) with the same target give **identical** outer products because both factors reverse sign.

The training loop measured gradients **before** a single global clip. Reported update 32 is zero-based step 31, so its auxiliary was on. Reconstructing the clip from the saved norms gives:

| B+ update | Preclip \(\|G_P\|\) | Preclip \(\|G_{R_E}\|\) | Shared multiplier | Postclip \(\|G_{R_E}\|\) |
|---:|---:|---:|---:|---:|
| 16 | 2.0234 | 0.2270 | 0.49115 | 0.11149 |
| 32 | 4.4559 | 0.3570 | 0.22370 | 0.07987 |
| 48 | 0.6747 | 0.6625 | 1 | 0.66254 |

**Clipping materially reduced the gradient passed to Adam for \(R_E\) on those first two updates.** The saved norms aggregate task and auxiliary gradients. They contain neither spike occupancy nor per-loss gradient alignment. Adam also uses first and second moments, so these multipliers do not determine the reduction in parameter updates. The two auxiliary losses were measured on different batches. To test the proposed cause, record normalized active-target \(|x_k|/\sqrt\alpha\), separate per-example and batch task/auxiliary gradients, the clipping multiplier, actual block update norms, and CE on a fixed probe batch. [Auxiliary and microbatch reduction](../../../research/stage12_pilot/train_v12.py#L515) · [Optimizer and logging order](../../../research/stage12_pilot/train_v12.py#L903) · [Saved report](../../../research/stage12_pilot/results_seed1/stage12_report.json)

## 3. Vertex bounds and regularization

An affine energy lies between the smallest and largest \(m_j\). Equality at the lower bound holds exactly for distributions supported on \(\arg\min m\), with the analogous upper statement. Ties give entire extremizing faces. For the spherical map every vertex is stationary for smooth downstream losses. For the affine loss specifically, at vertex \(e_i\) the angular eigenvalues are \(2(m_k-m_i)/r^2\), \(k\ne i\). Thus a vertex can be a minimum, maximum, or saddle. A nonlinear downstream task loss can also favor an interior energy.

**Spherical square.** Summing the squared column norms gives
\[
\|J_{\hat p}\|_F^2
=\frac4{r^2}\sum_k q_k(1-2q_k+\|q\|_2^2)
=\frac4{r^2}(1-\|q\|_2^2).
\]
At \(q_i=1-\eta\), Cauchy–Schwarz on the \(d-1\) tail coordinates gives the sharp upper bound
\[
\|J_{\hat p}\|_F\le\frac2r\sqrt{2\eta-\frac d{d-1}\eta^2}
\qquad(d\ge2),
\]
with equality for a uniform tail. The exact largest absolute entry of column \(k\) is \(2\sqrt{q_k}(1-q_k)/r\), implying both requested column bounds. The \(1/r\) factor is real. Zero weight decay does not establish that the training radii actually grew. Even parameter gradients tangent to a scale orbit need not yield tangent Adam updates.

**Softmax.** Writing \(s=\sigma(u)\), \(J_\sigma=\operatorname{diag}(s)-ss^\top\) gives
\[
\|J_\sigma\|_F^2=S_2-2S_3+S_2^2.
\]
For a binary distribution \((1-\eta,\eta)\), the exact norm is \(2\eta(1-\eta)\). This falsifies \(\sqrt2\,\eta\), including in higher dimensions by approximation with positive tails. In fact, for \(0\le\eta\le1/2\),
\[
\boxed{\quad\|J_\sigma\|_F\le2\eta(1-\eta).\quad}
\]
To prove sharpness, merging two tail masses \(b,c\) increases the squared norm by \(2bc[1-3(b+c)+2S_2+2bc]\ge0\), using \(b+c\le1/2\) and \(S_2\ge(1-\eta)^2\ge1/4\). Iterate to the binary tail. Thus **softmax alone does not fix post-auxiliary collapse**. It removes the signed fibers and the zero-coordinate CE wall, while a bounded-gradient task can still saturate at diverging logit differences.

**Shannon versus uniform reverse-KL.** Let \(R=\operatorname{osc}(v)\), \(\lambda>0\), and \(\bar v=v^\top s\).

- The Shannon term has logit gradient \(\lambda s_k(\log s_k+H(s))\), which vanishes at a vertex. For \(d\ge2\) it is a bounded, nonconstant function on all logit space, so it cannot be convex there. Nevertheless the probability-space minimizer of \(v^\top s-\lambda H(s)\) is \(s_k\propto e^{-v_k/\lambda}\). Its sharp worst-coordinate floor is \(1/[1+(d-1)e^{R/\lambda}]\).
- The uniform reverse-KL is \(\mathrm{LSE}(u)-d^{-1}\sum_k u_k-\log d\). It is convex and its weighted gradient is \(\lambda(s_k-1/d)\). At any stationary logit vector of the combined linear-energy objective,
  \[
  s_k(\lambda+v_k-\bar v)=\lambda/d.
  \]
  **This identity proves denominator positivity**, since \(s_k>0\). It immediately proves \(s_k\ge\lambda/[d(\lambda+R)]\). More sharply, \(v_k-\bar v\le R(1-s_k)\), giving
  \[
  \boxed{\quad s_k\ge
  \frac{2\lambda}
  {d\left(\lambda+R+\sqrt{(\lambda+R)^2-4R\lambda/d}\right)}.\quad}
  \]
  Equality is achieved with \(v_k=R\) and all other energies zero. The probability-space objective is strictly convex and diverges at the boundary, hence has one interior minimizing distribution. The full logit objective need not be convex. Its directional second derivative is \(\sum_i s_i(\lambda+v_i-\bar v)(a_i-s^\top a)^2\), which also shows global convexity for \(\lambda\ge R\).
- A logit penalty \(\beta\|u\|^2/2\) fixes the common-shift freedom and is coercive. It penalizes the magnitude of correct margins as well. For linear energy its stationary equation is \(\beta u_k=-s_k(v_k-\bar v)\), so \(|u_k|\le R/(4\beta)\). AdamW decay on shared weights and a per-example logit penalty are different interventions.
- Persistent target CE supplies a restoring gradient near a **missing positive-target** mode. Pure sparse CE also continually discourages `e0` on training examples where \(t_0=0\). A uniform component supplies a floor pressure on all modes at the cost of biasing sparse predictions toward uniform. The explicit stationary floor above applies to **free logits and linear energy**. Parameter stationarity of a shared nonlinear Stage 13 head does not imply that equation per example.

## 4. Softmax CE and boundary targets

Let \(C_t(u)=\mathrm{LSE}(u)-t^\top u\). Then
\[
\nabla C_t=s-t,\qquad
D^2C_t(u)[a,a]=\sum_i s_i(a_i-s^\top a)^2.
\]
Every finite \(s_i\) is positive. The quadratic form vanishes exactly on constant directions. Integrating on a line proves convexity for every \(t_{\rm mix}\in[0,1]\), with strict Jensen inequality at interior mixing weights exactly when the endpoints differ by a nonconstant vector. The global first-order gap has the useful exact form
\[
C_t(v)-C_t(u)-(\sigma(u)-t)^\top(v-u)
=D_{\rm KL}(\sigma(u)\,\|\,\sigma(v))\ge0.
\]

For an interior target, the finite minimizers are precisely \(u=\log t+c\mathbf1\). For a boundary target, **there are no finite stationary logits**. The infimum is \(H(t)\), approached for instance by taking logits of \(s_\delta=(1-\delta)t+\delta\mathbf1/d\). Every minimizing sequence has \(s\to t\), since its excess loss is \(D_{\rm KL}(t\|s)\). Consequently
\[
u_j-\max_i u_i\to-\infty\quad(t_j=0),\qquad
u_j-u_i\to\log(t_j/t_i)\quad(t_it_j>0).
\]
Only relative divergence is necessary. An arbitrary common shift can change every absolute logit. Label smoothing bounds logit differences at bounded loss. Bounding absolute logits also requires fixing that common shift or imposing a norm constraint.

The convexity lifts through \(u=Ph\) and finite positive-weight empirical averages for fixed features and fixed targets. **The per-example nonstationarity conclusion does not lift.** Two examples with \(h_1=1,\ h_2=-1\) and identical sparse targets have cancelling weight gradients at \(P=0\), a global empirical minimizer. Finally, on \(u_k=0\), the derivative is \(\sigma_k-t_k\). It can vanish at individual points, but the coordinate wall supplies no identity forcing it to vanish for \(d\ge2\).

## 5. What \(S_d\) equivariance proves

Use \((\Pi_\pi z)_{\pi(j)}=z_j\). Equality for every \(h\) gives
\[
P\rho(\pi)=\Pi_\pi P
\iff \rho(\pi)^\top w_{\pi(j)}=w_j.
\]
Thus \(w_0\) is fixed by the stabilizer in the dual action, and \(w_j=\rho(\tau_j)^{-\top}w_0\) for any \(\tau_j(0)=j\). Stabilizer invariance makes this independent of the choice of \(\tau_j\). For equivariance of **softmax probabilities** alone one can weaken the condition: the centered projection \((I-\mathbf1\mathbf1^\top/d)P\) must intertwine. Softmax discards common shifts.

An invariant feature \(h\) therefore gives constant logits for an equivariant \(P\). Softmax returns uniform. Spherical square returns uniform for a nonzero constant logit vector, and the Stage 12 fallback returns uniform at zero.

**The unseen-mode obstruction is one of identification.** For sparse softmax CE with \(t_0=0\), the per-example row gradient is \(s_0h\). Its scalar multiplier is positive. A single-example gradient step lowers that example’s mode-0 logit by a multiple of \(s_0\|h\|^2\). Across examples, feature inner products can reverse the effect, as the cancellation example shows. For smoothed spherical CE, \(\partial_0L=2u_0T/r^2\) has a local tendency toward zero and can itself vanish. Both normalizations couple rows through the loss even when the model imposes no equality constraints on their weights.

Zero-shot success is algebraically possible with independent rows: take permuted features \(h=e_j\) and \(P=I\). The unseen coordinate transfers exactly in top-1, and spherical square transfers exactly in distribution. What training with the mode-0 holdout fails to guarantee is selection of such an extension.

**Shared keys.** For \(s_j=\Phi(H,k_j)\), reordering the key list at fixed \(H\) reorders the outputs exactly. The actual challenge changes \(H\) by rewriting the prompt and keeps the anchor dictionary in canonical order. The identity needed for the challenge is
\[
\Phi(H(T_\pi x),k_{\pi(j)})=\Phi(H(x),k_j).
\]
A sufficient condition is a common action \(U_\pi\) with \(H(T_\pi x)=U_\pi H(x)\), \(k_{\pi(j)}=U_\pi k_j\), and \(\Phi(U_\pi H,U_\pi k)=\Phi(H,k)\), allowing any token reindexing respected by the scorer. A counterexample to the draft implication is a shared scorer that ignores \(H\) and returns a nonconstant function of \(k_j\). It passes every key-list reorder test and fails prompt renaming. Even exact equivariance needs accuracy on orbit representatives to imply accurate transfer.

## Lean 4.36.0 blueprint

I verified the repository auditor’s expected toolchain, full mathlib revision, target filename, and public-theorem axiom checks. The following are proposed statements; no Lean proof was compiled in this audit. [Repository verifier](../../../scripts/ci/stage12_math_lean_audit.py#L14) · [Pinned mathlib commit](https://github.com/leanprover-community/mathlib4/commit/fc4f59e5)

| Public theorem family | Recommended statement |
|---|---|
| `sqSimplex_mem`, `sqSimplex_fiber_equiv_signs` | For \(r^2>0\), simplex membership. Give an equivalence between the unit fiber and sign functions on the **positive-support subtype**, then deduce its cardinality. |
| `smoothCE_min_iff_threshold`, `smoothCE_self_min_iff` | KKT threshold iff global minimum. Deduce uniformity on positive support as the criterion for \(q=t\). |
| `sqCE_midpoint_gap`, `sqCE_flip_argmax_strict`, `linearHead_midpoint_witness` | Exact binary gap, general maximal-coordinate witness, and fixed-\(h\ne0\) lift. State failure of Jensen on an explicit segment avoiding zero. |
| `sqSimplex_partial`, `sqCE_partial`, `sqCE_wall_eigen`, `sqCE_stationary_iff` | Exact indexed derivatives, signed normal eigenvalue, and the two face cases \(t(A)=0\) and \(t(A)>0\). State the spike evaluation as a value at \(x_k^2=\alpha\). |
| `sqJac_frob_sq`, `sqJac_vertex_bound`, `softmaxJac_frob_sq`, `softmaxJac_vertex_bound` | Exact squared identities first. For the sharp softmax bound assume \(0\le\eta\le1/2\). Distinguish finite softmax attainment from sharpness on the simplex closure. |
| `lse_line_second`, `lse_jensen_eq_iff`, `softmaxCE_firstOrderGap` | Weighted variance, strictness modulo constants for interior mixing weights, and the exact KL gap. |
| `softmaxCE_critical_iff`, `softmaxCE_sparse_inf`, `softmaxCE_linear_empirical_convex` | Interior minimizing line, sparse infimum and relative-logit divergence, empirical convexity for fixed features. |
| `uniformKL_logit_grad`, `uniformKL_stationary_floor` | Gradient, denominator positivity, elementary floor, then sharp quadratic floor as a corollary. Assume \(\lambda>0\). |
| `intertwiner_iff_rows`, `invariant_input_constant`, `sharedScorer_reindex`, `sharedScorer_rename` | Separate the key-reindex identity from the text-rename theorem with an explicit covariance hypothesis. |

Use `Fin d` with \(0<d\), explicit coordinate sums or `EuclideanSpace` for the **Euclidean** norm, and \(\sum_{jk}J_{jk}^2\) for the Frobenius square. Give unsmoothed CE a finite-domain predicate or an extended-real definition; Lean’s total real `log` does not encode a \(+\infty\) loss at zero. Keep the fallback as a separate piecewise function. Differentiability claims for its ordinary branch require strict separation from the switching radius. Add `#print axioms` for every public theorem as required by the existing auditor.

## Stage 13 prescription

1. **Use a prompt-only, mode-shared, role-conditioned head.** Cache frozen states from all prompt tokens before the RF write. Mask padding, RF slots, and teacher-forced answer tokens. Offline, pass `"e0"` through `"e7"` through the pinned tokenizer and frozen early layers in identical carrier contexts. Pool each known **anchor input** by the same rule to obtain \(k_j\). At inference, attend from a shared function of \((k_j,\text{role}_a)\) to all prompt states, with a learned absence/null option, then produce one scalar with the same scorer for every \(j\). Apply softmax across the eight modes for each role. Stage 12 uses \((P,P)\) targets for P1/P3 and \((A,B)\) for P2, so role binding matters. [Target construction](../../../research/stage12_pilot/data_loader.py#L643)

2. **Treat frozen anchors as a testable lexical signal.** The pinned tokenizer’s pretokenization rule separates letters from individual digits. Thus `e0` contains letter and digit material, and the same digit also occurs in coefficients and thresholds. The scorer must bind the mode mention to the right coefficient and role. Inspect tokenization in actual carrier contexts, anchor Gram matrices, and rename residuals on complete prompts. Exact realization of all anchor permutations by orthogonal maps would require a Gram matrix with constant diagonal and constant off-diagonal; even that property would leave contextual prompt covariance unproved. I verified the tokenizer configuration, but did not measure frozen hidden-state symmetry or Stage 13 accuracy. [Pinned Qwen tokenizer](https://huggingface.co/Qwen/Qwen3.5-4B/raw/851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a/tokenizer_config.json)

3. **Keep supervision past update 32.** A concrete starting ablation is auxiliary weight \(0.5\) through update 32, taper to \(0.1\) by update 64, and hold through 128. Use softmax log-CE with target \((1-\delta)t+\delta\mathbf1/d\). Compare \(\delta=0\) with a small prespecified value such as \(0.005\) at the same training budget. This implements persistent target CE plus uniform reverse-KL pressure with known relative weights. The small uniform component biases sparse energies, so score energy error and comparator margins alongside CE. These values are proposed experimental settings. Include a prompt-end linear softmax control under the same schedule to isolate the gain from token access.

4. **Test the actual rename and OOD transformations.** Preserve the strict `e0` holdout for a zero-shot claim. Use leave-one-seen-mode-out development to choose the head and schedule. In evaluation, score per-head total variation \( \frac12\|q(T_\pi x)-\Pi_\pi q(x)\|_1\), unique-top equivariance, mass on newly active `e0`, coefficient-weight error, and \((\hat p,C^*)\). A uniform head passes an equivariance-only test, so pair every consistency metric with target accuracy. Condition 8 jointly changes support, term order, decimal precision, multiplication notation, and wording. Add single-change development probes to locate failures. B+ achieved **5/96 exact** and **49/96 legal** on the composite condition. [OOD construction](../../../research/stage12_pilot/challenge_set.py#L805) · [Seed report](../../../research/stage12_pilot/results_seed1/stage12_report.json)

5. **Retain the oracle readout control.** The published stability metric requires both decoded outputs to be legal and to agree on S1 and ANS. Two wrong answers can pass. B+, B0, O, and A achieved **35, 41, 53, and 64 out of 96** respectively. The saved replacement experiment gives B+ **52.2%** for \((\hat p,C^*)\) and **22.8%** for \((p^*,C_\theta)\). These are distinct failures. Keep Arm O and the replacement grid when evaluating the new head. On a 96-pair challenge, the requested end-to-end \(90\%\) gate requires **at least 87 legal agreeing pairs**. No theorem about key sharing, softmax, or the barrier establishes that outcome. [Stability implementation](../../../research/stage12_pilot/run_stage12_pilot.py#L206) · [Replacement results](../../../research/stage12_pilot/results_seed1/stage12_summary.md#L32)