# Conjecture 1 Joint Mathematical Audit (`C1_audit.md`)

**Conjecture 1**: *RMSNorm Ray-Saturation & Leverage–Dynamic-Range Tradeoff vs Constant-Norm Multi-Knot Basis*
**Auditors**: Dedicated C1 Critic/Formalizer + GPT-6.2-Astra (`ultra`, read-only audit recorded in scratch `astra_c1_reply.md`)
**Context**: [STAGE12_A100_ANALYSIS.md](../../stage12_pilot/results_seed1/STAGE12_A100_ANALYSIS.md), [bridge_v12.py](../../stage12_pilot/bridge_v12.py), [Stage10TheoremSuite.lean](../../stage10/formal/Stage10TheoremSuite.lean)
**Lean 4.36.0 Formalization**: [C1_RMSNormSaturation.lean](../formal/C1_RMSNormSaturation.lean) (`namespace Stage12Math.C1`, targeting pinned `mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, verified on GitHub Actions cloud CI)

---

## Executive Verdict

Conjecture 1 splits cleanly into a **sharp negative geometric theorem** (with several imprecise draft clauses **falsified and replaced**) and a **sharp constructive constant-norm multi-knot remedy** (likewise sharpened after falsifying naive thermometer/column assumptions):

1. **Sharp Negative Law (Universal Two-Point Sensitivity Product)**:
   For any affine scalar write $h(z) = h_0 + z r \in \mathbb{R}^D$ ($r \neq 0$, **orthogonal or non-orthogonal** to $h_0$), parameter-free RMSNorm $\gamma_\epsilon(z) = \sqrt{D}\frac{h(z)}{\sqrt{\|h(z)\|_2^2 + D\epsilon}}$ ($\epsilon \ge 0$), and any $L_{\mathrm{read}}$-Lipschitz frozen readout $f: \mathbb{R}^D \to \mathbb{R}$, no two distinct points $z_1 \neq z_2$ can simultaneously have arbitrarily high sensitivity:
   $$\|\gamma_\epsilon'(z_1)\|_2 \cdot \|\gamma_\epsilon'(z_2)\|_2 \le \frac{D}{(z_1 - z_2)^2}, \qquad S(z_1)\cdot S(z_2) \le \frac{D \, L_{\mathrm{read}}^2}{(z_1 - z_2)^2}.$$
   - **Draft error caught & falsified**: The draft bound $\frac{D L_{\mathrm{read}}}{\Lambda \delta^2}$ is **literally false** for every $L_{\mathrm{read}} > 1$ (dimensional scaling error: missing square on $L_{\mathrm{read}}$). The sharp bound is $\frac{D L_{\mathrm{read}}^2}{\Lambda \delta^2}$.
   - **Non-orthogonality does NOT escape the tradeoff**: Shifting $z_* = -\langle h_0, r\rangle/\|r\|_2^2$ only moves the peak; Lagrange's identity proves the universal two-point product bound holds for *every* $(h_0, r)$ and *every* pair $(z_1, z_2)$ without knowing $z_*$.
   - **Threshold nuance caught & falsified**: A prompt-dependent homogeneous linear head *can* place its zero crossing at any finite $\tau$ (when $h_\perp \neq 0$). What collapses is the **optimal crossing slope** $O(|\tau - z_*|^{-2})$ and the **outward tail margin** $O(|\tau - z_*|^{-1})$.

2. **Sharp Constructive Remedy (Constant-Norm Multi-Knot Basis & Isometric $K+1$ Compression)**:
   - **Draft errors caught & falsified**:
     1. Orthogonal write columns $R_E$ do **not** preserve pre-RMSNorm norm unless they have **equal column norms** (scaled isometry $R_E^\top R_E = \beta^2 I$ on the active feature sphere) and are orthogonal to $h_0$ (with explicit gain-perturbation bound $\Delta_\eta$ when $\langle h_0, R_E \psi(E)\rangle \neq 0$).
     2. Standard $\{0,1\}$ thermometers and ordinary linear hat bases do **not** have constant $L_2$ norm.
     3. A pure bipolar $\{-1,+1\}^K$ thermometer is **defeated by every skew-symmetric bilinear form**: its top and bottom bins are antipodal ($-\mathbf{1} = -(+\mathbf{1})$), so $(+\mathbf{1})^\top S (-\mathbf{1}) = -\mathbf{1}^\top S \mathbf{1} = 0$ for every $S^\top = -S$.
   - **Proven Constructive Remedy**:
     - The **paired quadrature multi-knot basis** $\psi(E) = \frac{c}{\sqrt{K}}\bigoplus_{k=0}^{K-1}(\sqrt{1 - u_k(E)}, \sqrt{u_k(E)}) \in \mathbb{R}^{2K}$ ($u_k(E) \in [0,1]$ nondecreasing, step or continuous ramp) has exact constant norm $\|\psi(E)\|_2 = c$, yields an exact constant-gain affine post-RMSNorm embedding under $R^\top R = \beta^2 I, R^\top h_0 = 0$, linearly separates every knot $c_k$ with uniform plateau margin $\frac{c}{\sqrt{2K}}$ (exact step sign including $E = c_k$, or exact midpoint zero-crossing for ramps), lies in the nonnegative orthant (zero antipodes), and obeys the unit-operator-norm skew-bilinear order inequality $\psi(E_1)^\top S \psi(E_2) \ge \frac{c^2}{K}\sum_k (u_k(E_1) - u_k(E_2))$ for $E_1 \ge E_2$.
     - **Isometric Compression for Hard Knots ($2K \to K+1$)**: For step knots $u_k(E) = \mathbf{1}[E \ge c_k]$, the $2K$-dim paired code compresses **isometrically** (identical Gram matrix, identical threshold margins $\pm\frac{c}{\sqrt{2K}}$, identical unit-norm skew-bilinear bin-count order $\frac{c^2}{K}(n(E_1) - n(E_2))$) to the **balanced $(K+1)$-dim augmented bipolar code** $\phi(E) = \frac{c}{\sqrt{2}}\left(1, \frac{\sigma(E)}{\sqrt{K}}\right)$.

---

## 1. Clause-by-Clause Audit Verdict Table

*Verdict key refers to mathematical truth; Lean 4.36.0 formalization coverage is detailed in Section 5.*

| # | Draft Conjecture 1 Clause | Verdict | Exact Resolution / Counterexample |
|---|---|---|---|
| 1 | Unregularized orthogonal nondegenerate ray ($h_0 \perp r, a>0, b>0, \epsilon=0$) lies on a 2D circle arc of radius $\sqrt{D}$ with exact speed $\sqrt{D}\frac{ab}{a^2 + b^2 z^2}$ | **PROVEN** | Exact image is the **open semicircle** $\{d(\cos\theta\,\hat h_0 + \sin\theta\,\hat r) : \theta \in (-\pi/2, \pi/2)\}$. Exact coordinate derivative limit proven purely algebraically without calculus imports. |
| 2 | Finite-difference / secant chord compression bounds on $[z_1, z_2]$ for $z_2 > z_1 \ge \delta > 0$ | **PROVEN & GENERALIZED** | All three bounds — global Lipschitz $\sqrt{D}\frac{b}{B}|z_2-z_1|$, same-side reciprocal $\sqrt{D}\frac{B}{b}(\frac{1}{u_1} - \frac{1}{u_2})$, and endpoint collapse $\sqrt{D}\frac{B}{b|u|}$ — follow from one lifted-circle norm identity and hold for **all $\epsilon \ge 0$** with $B = \sqrt{a_\perp^2 + D\epsilon}$. |
| 3 | Sensitivity $\ge \Lambda$ at $z=0$ forces $b/a \ge \Lambda / (\sqrt{D} L_{\mathrm{read}})$ | **PROVEN** | Holds in the orthogonal centered setting (and with $b/B$ for regularized centered rays; in fact holds for *any* secant/pointwise sensitivity $\ge \Lambda$ anywhere on $\mathbb{R}$ since $\gamma_\epsilon$ is globally $\sqrt{D}\frac{b}{B}$-Lipschitz). |
| 4 | Off-center sensitivity at $|z| \ge \delta$ bounded by $\frac{D L_{\mathrm{read}}}{\Lambda \delta^2}$ | **FALSIFIED** | **Counterexample**: $D=2$, $h(z) = e_1 + z e_2$ ($a=b=1$), $f(x) = 4 x_2$ ($L_{\mathrm{read}}=4$), $\delta=1$. Then $S(0) = 4\sqrt{2}$ (take $\Lambda = 4\sqrt{2}$), $S(1) = 2$, while draft RHS $= \frac{2\cdot 4}{4\sqrt{2}\cdot 1^2} = \sqrt{2} < 2$. Fails for **every** $L_{\mathrm{read}} > 1$. **Corrected sharp bound**: $\frac{D L_{\mathrm{read}}^2}{\Lambda \delta^2}$. |
| 5 | Non-orthogonality $\langle h_0, r\rangle \neq 0$ merely shifts the peak $z_* = -\langle h_0, r\rangle/\|r\|_2^2$ without escaping the $O(1/(z-z_*)^2)$ tradeoff | **PROVEN & SHARPENED** | Stronger universal result: via Lagrange's identity $(B^2+b^2 u_1^2)(B^2+b^2 u_2^2) - B^2 b^2 (u_1-u_2)^2 = (B^2+b^2 u_1 u_2)^2 \ge 0$, $S(z_1)S(z_2) \le \frac{D L_{\mathrm{read}}^2}{(z_1-z_2)^2}$ holds for **all** $(h_0, r)$, **all** $\epsilon \ge 0$, and **all** $z_1 \neq z_2$. Geometric equality holds iff $\epsilon=0$ and $a_\perp^2 + b^2(z_1-z_*)(z_2-z_*)=0$ (forcing $z_*$ strictly between $z_1, z_2$); readout equality further requires $f$ to attain Lipschitz constant $L_{\mathrm{read}}$ along the tangent at both points. |
| 6 | Replacing $a_\perp$ by $a_{\mathrm{eff}} = \sqrt{a_\perp^2 + D\epsilon}$ gives the **exact** speed formula for $\epsilon > 0$ | **FALSIFIED** | It yields a valid **upper envelope** $\frac{\sqrt{D} b B}{B^2 + b^2 u^2}$, NOT equality when $\epsilon > 0$. Exact speed squared is $\frac{D b^2 B^2}{\rho^4} - \frac{D b^2 (D\epsilon) t^2}{\rho^6}$. Counterexample: collinear regularized ray ($a_\perp = 0, \epsilon > 0$) has exact speed $\frac{\sqrt{D} b (D\epsilon)}{(D\epsilon + b^2 u^2)^{3/2}} = O(|z|^{-3})$, strictly faster decay than the $O(|z|^{-2})$ envelope. |
| 7 | Ray collapse makes $\gamma(z)$ a 1-bit constant-threshold classifier $\mathbf{1}[E \ge \mu]$ | **FALSIFIED (as stated) / SHARPENED** | For $a_\perp > 0$, $\gamma_\epsilon$ is **strictly injective** on $\mathbb{R}$ (second coordinate strictly increasing). Also a constant readout predicts the same class in both tails, and non-orthogonality moves the center to $E = \mu + s_E z_*$. The true phenomenon is **asymptotic / finite-resolution tail collapse** toward the two antipodal limits $\pm\sqrt{D}\hat r$ at rate $O(B/(b|z-z_*|))$. |
| 8 | A single normalized linear write cannot place a decision threshold at variable $\tau$ | **FALSIFIED (as stated) / SHARPENED** | For $h(z) = e_1 + z e_2$, the homogeneous linear head $w_\tau = (-\tau, 1)$ gives $w_\tau^\top \gamma_\epsilon(z) = \sqrt{D}(z-\tau)/\rho(z)$, realizing **every** finite threshold $\tau$. What collapses is the **optimal crossing slope** $g_\tau'(\tau) = \frac{\sqrt{D} L A b}{H \rho_\tau} = O(|\tau-z_*|^{-2})$ and **outward tail margin** $\lim_{z\to+\infty} g_\tau(z) = \frac{\sqrt{D} L A}{H} = O(|\tau-z_*|^{-1})$. |
| 9 | Two write columns ($R_E \in \mathbb{R}^{D\times 2}$) either eliminate saturation or forbid inhomogeneous thresholds | **FALSIFIED (both extremes) / SHARPENED** | Two independent columns retain a continuum of far-field **angular ratios** $d R q/\|R q\|$, and $h = e_3 + z_1 e_1 + z_2 e_2$ with $w = e_1 - \tau e_3$ tests $z_1 \ge \tau$ exactly. However, (i) radial magnitude still saturates at $O(t^{-2})$, (ii) **cross-window crowding** drives sensitivity to $z_1$ down as $O(1/|z_2|)$, and (iii) a full-domain inhomogeneous threshold $z_1 \ge \tau$ independent of $z_2$ requires $r_1 \notin \operatorname{span}\{r_2, h_0 + \tau r_1\}$ (impossible if $h_0 = 0, R = I_2, \tau \neq 0$). |
| 10 | Constant-norm $\psi$ + orthogonal columns $R_E$ perpendicular to $h_0$ imply constant pre-RMSNorm norm $\sqrt{a^2 + c^2\|R_E\|^2}$ | **FALSIFIED (unequal column norms) / SHARPENED** | **Counterexample**: $h_0 = e_3$, $R = [e_1, 2e_2]$ (orthogonal columns $\perp h_0$), unit codewords $e_1, e_2$ yield hidden norms $\sqrt{2} \neq \sqrt{5}$. **Corrected condition**: scaled isometry $R^\top R = \beta^2 I$ (equal column norms $\beta$) and $R^\top h_0 = 0$ (both necessary on the full sphere). Under baseline cross-term $|\langle h_0, R\psi(E)\rangle| \le \eta$, post-RMSNorm deviation from constant gain is bounded by $\Delta_\eta = \frac{2\sqrt{D}\eta}{\rho_0(\rho_0 + \sqrt{\rho_0^2 - 2\eta})}$. |
| 11 | Standard $\{0,1\}$ thermometer or ordinary piecewise-linear hats have constant $L_2$ norm | **FALSIFIED** | Standard $\{0,1\}$ thermometer has $\|t(E)\|_2^2 = \#\{k: E \ge c_k\} \in \{0,\dots,K\}$. Ordinary linear hat $(1-t, t)$ has norm $1$ at $t=0$ and $1/\sqrt{2}$ at $t=1/2$. Moreover, no nonconstant affine segment can lie on a Euclidean sphere. |
| 12 | Pure bipolar $\{-1,+1\}^K$ thermometer expresses pairwise order via an antisymmetric bilinear form $\sigma(E_1)^\top S \sigma(E_2)$ | **FALSIFIED** | **Counterexample**: Top bin gives $+\mathbf{1}$, bottom bin gives $-\mathbf{1}$. For **every** real skew-symmetric matrix $S^\top = -S$, $(+\mathbf{1})^\top S (-\mathbf{1}) = -\mathbf{1}^\top S \mathbf{1} = 0$. Antipodal codewords are strictly indistinguishable by any skew form. |
| 13 | Paired quadrature basis $\psi(E) = \frac{c}{\sqrt{K}}\bigoplus_k(\sqrt{1-u_k(E)}, \sqrt{u_k(E)})$ has constant norm, constant RMSNorm gain, threshold separation, and skew-bilinear order | **PROVEN (with step vs ramp margin clarification)** | Exact constant norm $\|\psi(E)\|_2 = c$; exact constant gain under $R^\top R = \beta^2 I, R^\top h_0 = 0$; zero antipodes (nonnegative orthant); exact unit-norm skew-bilinear lower bound $\psi(E_1)^\top S \psi(E_2) \ge \frac{c^2}{K}\sum_k(u_k(E_1)-u_k(E_2))$ for $E_1 \ge E_2$ (strictly positive iff some $u_k$ changes). **Clarification**: hard steps give exact uniform margin $\pm\frac{c}{\sqrt{2K}}$ everywhere (no zero); ramps have exact zero at midpoint $(a_k+b_k)/2$ with full plateau margin outside $[a_k, b_k]$ and vanishing margin near the crossing; finite knots/clipped ramps tie outside the covered region, and hard steps compress isometrically from $2K$ to $K+1$ via $\phi(E) = \frac{c}{\sqrt{2}}(1, \sigma(E)/\sqrt{K})$. |

---

## 2. Formal Single-Ray RMSNorm Saturation & Two-Point Tradeoff

### 2.1 General Non-Orthogonal Centered Decomposition
Let $D \ge 1$, $d = \sqrt{D}$, $h_0, r \in \mathbb{R}^D$ with $b = \|r\|_2 > 0$, and $\epsilon \ge 0$. Define:
$$v := \frac{r}{b}, \qquad z_* := -\frac{\langle h_0, r\rangle}{b^2}, \qquad p := h_0 + z_* r, \qquad A := \|p\|_2, \qquad C := D\epsilon, \qquad B := \sqrt{A^2 + C}.$$
Then $\langle p, v\rangle = 0$ and for every $z \in \mathbb{R}$, setting $u := z - z_*$, $t := b u$, and $\rho(z) := \sqrt{B^2 + t^2} = \sqrt{\|h(z)\|_2^2 + C}$:
$$h(z) = h_0 + z r = p + t v, \qquad \|h(z)\|_2^2 = A^2 + b^2 u^2, \qquad \gamma_\epsilon(z) = d \frac{p + t v}{\rho(z)}.$$

- **Nondegenerate geometry ($A > 0, B > 0$)**: Letting $e = p / A$ (so $\|e\| = \|v\| = 1, e \perp v$) and $\theta = \arctan(t/B) \in (-\pi/2, \pi/2)$,
  $$\gamma_\epsilon(z) = d\left(\frac{A}{B}\cos\theta \, e + \sin\theta \, v\right), \qquad \frac{\langle \gamma_\epsilon(z), e\rangle^2}{D (A/B)^2} + \frac{\langle \gamma_\epsilon(z), v\rangle^2}{D} = 1, \quad \langle \gamma_\epsilon(z), e\rangle > 0.$$
  For $\epsilon = 0$ ($A = B$), $\gamma_0(\mathbb{R})$ is **exactly the open semicircle** of radius $\sqrt{D}$ in $\operatorname{span}(e, v)$ with positive $e$-coordinate. For $\epsilon > 0$, it is an open half-ellipse of semi-axes $(\sqrt{D}\frac{A}{B}, \sqrt{D})$. Non-orthogonality ($\langle h_0, r\rangle \neq 0$) merely shifts the center from $0$ to $z_*$.
- **Degenerate collinear branches ($A = 0$)**:
  - If $A = 0, \epsilon > 0$: $\gamma_\epsilon(z) = d \frac{b u}{\sqrt{C + b^2 u^2}} v$ traces the open line segment $(-d v, +d v)$ with exact speed $\frac{d b C}{(C + b^2 u^2)^{3/2}} = O(|z|^{-3})$.
  - If $A = 0, \epsilon = 0$: $\gamma_0$ is undefined at $z = z_*$ and locally constant ($\pm d v$, speed $0$) on each open ray $z > z_*$ and $z < z_*$.

### 2.2 Exact Coordinate Derivative Limit & Regularized Speed Envelope
Whenever $B > 0$ (i.e. $A > 0$ or $\epsilon > 0$), rationalizing $\frac{1/\rho(z+h) - 1/\rho(z)}{h} = \frac{-b^2(2u + h)}{\rho(z)\rho(z+h)(\rho(z) + \rho(z+h))}$ proves by pure real algebra that as $h \to 0$:
$$\gamma_\epsilon'(z) = d b \frac{B^2 v - t p}{\rho(z)^3}, \qquad \|\gamma_\epsilon'(z)\|_2^2 = D b^2 \frac{B^4 + A^2 t^2}{\rho(z)^6} = \frac{D b^2 B^2}{\rho(z)^4} - \frac{D b^2 C t^2}{\rho(z)^6}.$$
Hence for all $z \in \mathbb{R}$ and all $\epsilon \ge 0$:
$$\|\gamma_\epsilon'(z)\|_2 \le \frac{d b B}{B^2 + b^2 (z - z_*)^2},$$
with **exact equality** everywhere if $\epsilon = 0$, and at $z = z_*$ for every $\epsilon \ge 0$. Notice that for $\epsilon > 0$ and $t \neq 0$, the speed is strictly smaller than the envelope by the $C t^2 / \rho^6$ term.

### 2.3 Universal Two-Point Product Law, Sharpness, and Missing-Square Counterexample
For any $z_1, z_2 \in \mathbb{R}$ with $u_i = z_i - z_*$ and $\rho_i^2 = B^2 + b^2 u_i^2$, Lagrange's algebraic identity reads:
$$(B^2 + b^2 u_1^2)(B^2 + b^2 u_2^2) - B^2 b^2 (u_1 - u_2)^2 = (B^2 + b^2 u_1 u_2)^2 \ge 0.$$
Multiplying the two speed envelopes gives for all $z_1 \neq z_2$ (at admissible points where $\rho_1, \rho_2 > 0$, including arbitrary non-orthogonality and $\epsilon \ge 0$):
$$\|\gamma_\epsilon'(z_1)\|_2 \cdot \|\gamma_\epsilon'(z_2)\|_2 \le \frac{D}{(z_1 - z_2)^2}.$$
Defining the pointwise upper Dini sensitivity of any $L$-Lipschitz readout $f: \mathbb{R}^D \to \mathbb{R}$ (differentiable or not) by
$$S(z) := \limsup_{h \to 0,\; h \neq 0} \frac{|f(\gamma_\epsilon(z+h)) - f(\gamma_\epsilon(z))|}{|h|} \le L \|\gamma_\epsilon'(z)\|_2,$$
we obtain the universal tradeoff law:
$$S(z_1) \cdot S(z_2) \le \frac{D \, L^2}{(z_1 - z_2)^2}.$$

- **Exact Sharpness**: In the nondegenerate unregularized case ($\epsilon = 0, A > 0$), geometric equality $\|\gamma_0'(z_1)\|\|\gamma_0'(z_2)\| = D/(z_1-z_2)^2$ holds **if and only if** $A^2 + b^2 (z_1 - z_*)(z_2 - z_*) = 0$ (which forces $z_*$ strictly between $z_1$ and $z_2$, e.g. $z_* = \frac{z_1+z_2}{2}, b/A = \frac{2}{|z_1-z_2|}$). Equality for a scalar $L$-Lipschitz readout is attained by $f(x) = L\|x - m\|_2$ where $m$ is the intersection of the circle tangents at $\gamma_0(z_1)$ and $\gamma_0(z_2)$. For $\epsilon > 0$ and $b > 0$, the product inequality is strict at distinct points.
- **Center Leverage-vs-Dynamic-Range Corollary**:
  - If $S(z_0) \ge \Lambda > 0$ at any point $z_0$, then at every $z$ with $|z - z_0| \ge \delta > 0$, $S(z) \le \frac{D L^2}{\Lambda \delta^2}$.
  - Moreover, $S(z_*) \ge \Lambda > 0$ (or even any finite-difference slope $\ge \Lambda$ anywhere on $\mathbb{R}$) forces $\frac{b}{B} \ge \frac{\Lambda}{\sqrt{D} L}$.
  - When $z_0 = z_*$ (geometric center known), letting $k_0 = \frac{\Lambda}{\sqrt{D} L}$, maximizing $\frac{\sqrt{D} L k}{1 + k^2 \delta^2}$ over $k \ge k_0$ yields the even sharper centered envelope:
    $$S(z) \le \begin{cases} \frac{\sqrt{D} L}{2\delta}, & k_0 \delta \le 1, \\[4pt] \frac{\Lambda}{1 + k_0^2 \delta^2}, & k_0 \delta \ge 1, \end{cases} \qquad (|z - z_*| \ge \delta).$$
- **Explicit Counterexample Falsifying Draft Bound $\frac{D L}{\Lambda \delta^2}$**:
  Set $D = 2$, $h_0 = e_1$ ($a=1$), $r = e_2$ ($b=1$), $\epsilon = 0$, $f(x) = 4 x_2$ ($L = 4$), $\delta = 1$. Then $f(\gamma_0(z)) = \frac{4\sqrt{2}\, z}{\sqrt{1+z^2}}$, so $S(0) = 4\sqrt{2} =: \Lambda$ and $S(1) = \frac{4\sqrt{2}}{(1+1)^{3/2}} = 2$, whereas the draft bound predicts $\frac{D L}{\Lambda \delta^2} = \frac{2 \cdot 4}{4\sqrt{2} \cdot 1} = \sqrt{2} < 2$. In fact, for **every** $L > 1$, the tangent-intersection readout breaks the draft bound as soon as $(b/a)\delta > 1/\sqrt{L - 1}$.

### 2.4 Calculus-Free Finite-Difference Chord Compression (for All $\epsilon \ge 0$)
Lift $h(z) \in \mathbb{R}^D$ to $X(z) = (h(z), \sqrt{C}) \in \mathbb{R}^{D+1}$. Then $\|X(z)\|_2 = \rho(z)$, the perpendicular norm of $X(z)$ relative to $(v, 0)$ is $B = \sqrt{A^2 + C}$, and $\gamma_\epsilon(z)$ is the orthogonal projection of $d X(z)/\|X(z)\|_2$ onto $\mathbb{R}^D$, so $\|\gamma_\epsilon(z_2) - \gamma_\epsilon(z_1)\|_2 \le d \left\|\frac{X(z_2)}{\rho(z_2)} - \frac{X(z_1)}{\rho(z_1)}\right\|_2$.
For any nonzero vectors $X, Y$, expanding norms yields the exact algebraic identity:
$$\|X - Y\|_2^2 = (\|X\|_2 - \|Y\|_2)^2 + \|X\|_2 \|Y\|_2 \left\|\frac{X}{\|X\|_2} - \frac{Y}{\|Y\|_2}\right\|_2^2 \implies \left\|\frac{X}{\|X\|_2} - \frac{Y}{\|Y\|_2}\right\|_2 \le \frac{\|X - Y\|_2}{\sqrt{\|X\|_2 \|Y\|_2}}.$$
Applying this identity to $(B, b u_i)$ (norm $\ge B$), to the positively rescaled vectors $(B/(b u_i), 1)$ on $u_i > 0$ (norm $\ge 1$), and to $(B/(bu), 1)$ vs $(0, 1)$ gives three exact calculus-free chord bounds valid for **every $\epsilon \ge 0$**:
1. **Global Lipschitz**: $\|\gamma_\epsilon(z_2) - \gamma_\epsilon(z_1)\|_2 \le d \frac{b}{B} |z_2 - z_1|$ for all $z_1, z_2 \in \mathbb{R}$.
2. **Same-side reciprocal secant compression**: For $0 < u_1 < u_2$ (and symmetrically $u_1 < u_2 < 0$),
   $$\|\gamma_\epsilon(z_2) - \gamma_\epsilon(z_1)\|_2 \le d \frac{B}{b}\left(\frac{1}{u_1} - \frac{1}{u_2}\right) = d \frac{B}{b}\frac{z_2 - z_1}{u_1 u_2} \le d \frac{B}{b} \frac{z_2 - z_1}{\delta^2} \quad (u_1 \ge \delta).$$
3. **Ray-endpoint collapse**: For every $u = z - z_* \neq 0$,
   $$\|\gamma_\epsilon(z) - \operatorname{sign}(u)\, d v\|_2 \le d \frac{B}{b |u|}.$$
Multiplying by $L_{\mathrm{read}}$ immediately transfers every bound to any $L_{\mathrm{read}}$-Lipschitz readout without requiring differentiability.

---

## 3. Threshold Placement, Margin Collapse & Two-Column ($R_E \in \mathbb{R}^{D \times 2}$) Analysis

### 3.1 Optimal Homogeneous Linear Threshold Head
Assume $A > 0$. For any target threshold $\tau \in \mathbb{R}$, set $s := \tau - z_*$, $H := \sqrt{A^2 + b^2 s^2}$, and $\rho_\tau := \sqrt{H^2 + C}$. The unique unit vector in $\operatorname{span}(e, v)$ perpendicular to $h(\tau)$ and positively aligned with $v$ is
$$w_\tau := \frac{A v - b s \, e}{H}.$$
Its score at head norm $L > 0$ is
$$g_\tau(z) := L w_\tau^\top \gamma_\epsilon(z) = \frac{d L A b (z - \tau)}{H \rho(z)}.$$
- **Exact Threshold Realizability**: Because $H\rho(z) > 0$, $g_\tau(z) \ge 0 \iff z \ge \tau$ for **every** finite $\tau \in \mathbb{R}$ (refuting the claim that a single normalized ray cannot move its threshold).
- **Optimality & Margin Collapse**: Among all homogeneous heads $w$ with $\|w\|_2 \le L$ and $w^\top \gamma_\epsilon(\tau) = 0$ (forcing $w \perp h(\tau)$), $L w_\tau$ maximizes the numerator slope $\langle w, r\rangle \le L \|\operatorname{proj}_{h(\tau)^\perp} r\|_2 = L A b / H$. Therefore, **even the optimal linear head** suffers quadratic crossing-slope decay and inverse-linear tail-margin collapse:
  $$g_\tau'(\tau) = \frac{d L A b}{H \rho_\tau} = \Theta\left(|\tau - z_*|^{-2}\right), \qquad \lim_{z \to +\infty} g_\tau(z) = \frac{d L A}{H} = \Theta\left(|\tau - z_*|^{-1}\right).$$
- **General Nonlinear Outward Margin Bound**: For *any* $L$-Lipschitz readout $g = f \circ \gamma_\epsilon$ with $g(\tau) = 0$ and $s = \tau - z_* > 0$, the same-side secant theorem forces $\sup_{z \ge \tau} |g(z)| \le \frac{d L B}{b s}$ (and symmetrically on $z \le \tau$ when $s < 0$).
- **Remark on Single-Ray Pairwise Order**: If a skew-symmetric bilinear head $J = \begin{pmatrix}0 & -1 \\ 1 & 0\end{pmatrix}$ acts directly on the $(e, v)$ plane, then $\gamma_\epsilon(z_1)^\top J \gamma_\epsilon(z_2) = \frac{D A b (z_1 - z_2)}{\rho(z_1)\rho(z_2)}$ already has the exact sign of $z_1 - z_2$ for all finite $z_1 \neq z_2$; its failure mode is again tail-margin collapse ($O(1/(|u_1 u_2|))$ when both energies are large), not algebraic impossibility.

### 3.2 Two-Column Linear Injection ($R_E \in \mathbb{R}^{D \times 2}$, as in Stage 12)
For $h(z_1, z_2) = h_0 + R z$ with $R = [r_1, r_2]$ and $\rho(z) = \sqrt{\|h(z)\|_2^2 + C} > 0$, the Jacobian is $J(z) = \frac{d}{\rho(z)}\left(I - \frac{h(z)h(z)^\top}{\rho(z)^2}\right) R$. Three distinct phenomena govern two-window linear writes:
1. **Angular-vs-Radial Dichotomy**: Along any ray $z = t q$ ($t > 0$) with $R q \neq 0$, $\lim_{t \to +\infty} \gamma_\epsilon(t q) = d \frac{R q}{\|R q\|_2}$, while radial speed decays as $O(t^{-2})$. Thus two independent columns preserve a 1D continuum of far-field **ratios** $z_1 : z_2$ (e.g., homogeneous comparison $z_1 > z_2$), while still losing radial amplitude scale.
2. **Cross-Window Norm Crowding**: Since $\left\|I - \frac{h h^\top}{\rho^2}\right\|_{\mathrm{op}} \le 1$, $\left\|\frac{\partial \gamma_\epsilon}{\partial z_1}\right\|_2 \le \frac{d \|r_1\|_2}{\rho(z_1, z_2)}$. Holding $z_1$ fixed and sending $|z_2| \to \infty$ (with $r_2 \neq 0$) compresses sensitivity to $z_1$ as $O(1/|z_2|)$ — even when $h_0, r_1, r_2$ are mutually orthogonal (e.g., $h = a e_3 + z_1 e_1 + z_2 e_2$ attains the exact upper bound at $z_1 = 0$).
3. **Inhomogeneous Threshold Realizability**: On all of $\mathbb{R}^2$ (with $\rho > 0$), a homogeneous head $w$ realizes $w^\top \gamma_\epsilon(z_1, z_2) \ge 0 \iff z_1 \ge \tau$ independently of $z_2$ **if and only if**
   $$w^\top r_2 = 0, \qquad w^\top (h_0 + \tau r_1) = 0, \qquad w^\top r_1 > 0,$$
   equivalently $r_1 \notin \operatorname{span}\{r_2, h_0 + \tau r_1\}$. This fails whenever $h_0 \in \operatorname{span}(r_1, r_2)$ and $\tau \neq 0$ (e.g., $h_0 = 0, R = I_2$), and even when realizable via an independent baseline $h_0$, large nuisance $|z_2|$ still shrinks the score margin to $0$ as $O(1/|z_2|)$.

---

## 4. Constructive Remedy Theorem: Constant-Norm Multi-Knot Basis

### 4.1 Obstructions in Naive Remedies
1. **Unequal column norms**: If $h_0 = e_3$ and $R = [e_1, 2 e_2]$, columns are orthogonal and perpendicular to $h_0$, yet unit codewords $e_1, e_2$ produce hidden norms $\sqrt{2} \neq \sqrt{5}$. On the full feature sphere, constant pre-RMSNorm norm forces **both** $R^\top h_0 = 0$ and $R^\top R = \beta^2 I$ (scaled isometry).
2. **Non-constant-norm bases**: Standard $\{0,1\}$ thermometers have $\|t(E)\|_2^2 = \#\{k: E \ge c_k\} \in \{0,\dots,K\}$; ordinary linear hats $(1-t, t)$ have norm $1$ at $t=0$ and $1/\sqrt{2}$ at $t=1/2$. No nonconstant affine segment can lie on a sphere.
3. **Pure Bipolar Thermometer Skew-Antipodal Impossibility**: For $\sigma(E) \in \{-1, +1\}^K$ with $\sigma_k(E) = 1$ if $E \ge c_k$ else $-1$, the top bin ($E_1 \ge \max_k c_k$) yields $+\mathbf{1}$ and the bottom bin ($E_2 < \min_k c_k$) yields $-\mathbf{1}$. For **every** real skew-symmetric matrix $S^\top = -S$,
   $$\sigma(E_1)^\top S \sigma(E_2) = (+\mathbf{1})^\top S (-\mathbf{1}) = -\mathbf{1}^\top S \mathbf{1} = 0.$$
   (A two-window *linear* contrast $\sum_k \sigma_k(E_1) - \sum_k \sigma_k(E_2)$ still compares bin counts, but **no** pure skew bilinear form on $\sigma$ can distinguish the two extreme bins.)

### 4.2 Paired Quadrature Constant-Norm Multi-Knot Theorem
Let $K \ge 1$, $c > 0$, and let $u_k: \mathbb{R} \to [0, 1]$ ($k \in \mathrm{Fin}\,K$) be nondecreasing knot activations (either step knots $u_k(E) = \mathbf{1}[E \ge c_k]$ or clipped continuous ramps $u_k(E) = \operatorname{clip}\left(\frac{E - a_k}{b_k - a_k}, 0, 1\right)$ with midpoint $c_k = \frac{a_k + b_k}{2}$). Define the paired embedding $\psi: \mathbb{R} \to \mathbb{R}^{2K}$ by
$$\psi_k(E) := \frac{c}{\sqrt{K}}\left(\sqrt{1 - u_k(E)},\; \sqrt{u_k(E)}\right) \in \mathbb{R}^2, \qquad k = 0, \dots, K - 1.$$

1. **Exact Constant Norm**: For every $E \in \mathbb{R}$, $\|\psi(E)\|_2^2 = \frac{c^2}{K}\sum_{k=0}^{K-1}((1 - u_k(E)) + u_k(E)) = c^2$.
2. **Exact Constant-Gain RMSNorm Linearization**: If $R \in \mathbb{R}^{D \times 2K}$ satisfies $R^\top R = \beta^2 I_{2K}$ ($\beta > 0$) and $R^\top h_0 = 0$ with $\|h_0\|_2 = a$, then for every $E \in \mathbb{R}$ and $\epsilon \ge 0$, letting $\rho_0 := \sqrt{a^2 + \beta^2 c^2 + D\epsilon}$:
   $$\|h_0 + R\psi(E)\|_2^2 = a^2 + \beta^2 c^2, \qquad \gamma_\epsilon(E) = \frac{\sqrt{D}}{\rho_0}\bigl(h_0 + R\psi(E)\bigr).$$
   Every feature chord scales isotropically by exact factor $\frac{\sqrt{D}\beta}{\rho_0}$, and every unit feature head $w$ lifts to the unit ambient head $w' = R w / \beta$ with exact gain $\frac{\sqrt{D}\beta}{\rho_0}$ (**zero RMSNorm saturation**).
3. **Uniform Linear Threshold Separation**: Take the unit block-contrast vector $w_k = \frac{1}{\sqrt{2}}(-e_{2k} + e_{2k+1})$. Then
   $$w_k^\top \psi(E) = \frac{c}{\sqrt{2K}}\left(\sqrt{u_k(E)} - \sqrt{1 - u_k(E)}\right).$$
   - *Step knots ($u_k = \mathbf{1}[E \ge c_k]$)*: equals $+\frac{c}{\sqrt{2K}}$ for all $E \ge c_k$ and $-\frac{c}{\sqrt{2K}}$ for all $E < c_k$ (exact uniform signed margin across every knot, independent of knot position $c_k$).
   - *Continuous ramps ($a_k < b_k$)*: strictly positive iff $E > c_k = \frac{a_k + b_k}{2}$, zero iff $E = c_k$, strictly negative iff $E < c_k$, attaining the same uniform full plateau margin $\pm\frac{c}{\sqrt{2K}}$ on $(-\infty, a_k]$ and $[b_k, +\infty)$.
4. **Non-Antipodal Unit-Norm Skew-Bilinear Order**: Let $S = \bigoplus_{k=0}^{K-1}\begin{pmatrix}0 & -1 \\ 1 & 0\end{pmatrix} \in \mathbb{R}^{2K \times 2K}$. Then $S^\top = -S$, $S^\top S = I_{2K}$ ($\|S\|_{\mathrm{op}} = 1$), and for every block with $0 \le q \le p \le 1$, setting $X = \sqrt{p(1-q)}, Y = \sqrt{q(1-p)}$ gives $X \ge Y \ge 0$, $X + Y \le 1$ (Cauchy–Schwarz / $(X+Y)^2 + (\sqrt{pq} - \sqrt{(1-p)(1-q)})^2 = 1$), and $p - q = (X - Y)(X + Y) \le X - Y$. Summing over $k$:
   $$\forall E_1 \ge E_2, \qquad \psi(E_1)^\top S \psi(E_2) \ge \frac{c^2}{K}\sum_{k=0}^{K-1}\bigl(u_k(E_1) - u_k(E_2)\bigr) \ge 0,$$
   with strict positivity **if and only if** at least one knot activation strictly increases ($u_k(E_1) > u_k(E_2)$). Because $\psi(E)$ lies in the nonnegative orthant, antipodal cancellation is impossible. For step knots, $\psi(E_1)^\top S \psi(E_2) = \frac{c^2}{K}(n(E_1) - n(E_2))$ **exactly** (where $n(E) = \#\{k : E \ge c_k\}$).

### 4.3 Isometric Compression of Hard Knots ($2K \to K+1$)
For hard step knots $u_k(E) = \mathbf{1}[E \ge c_k]$ with bipolar signs $\sigma_k(E) = 2 u_k(E) - 1 \in \{-1, +1\}$, rotating each 2D pair into sum/difference coordinates reveals that all $K$ sum coordinates equal $\frac{c}{\sqrt{2K}}$ (constant). Compressing those $K$ identical sum coordinates into a single anchor yields the **balanced $(K+1)$-dimensional code**:
$$\phi(E) := \frac{c}{\sqrt{2}}\left(1,\; \frac{\sigma(E)}{\sqrt{K}}\right) \in \mathbb{R}^{K+1}, \qquad T := \begin{pmatrix} 0 & -v_K^\top \\ v_K & 0 \end{pmatrix}, \quad v_K = \frac{\mathbf{1}}{\sqrt{K}}.$$
Then:
- $\|\phi(E)\|_2^2 = c^2$ (constant norm);
- **Exact Gram Isometry**: $\langle \phi(E_1), \phi(E_2)\rangle = \langle \psi_{\mathrm{step}}(E_1), \psi_{\mathrm{step}}(E_2)\rangle = c^2\left(1 - \frac{|n(E_1) - n(E_2)|}{K}\right)$ for all $E_1, E_2 \in \mathbb{R}$;
- **Identical Uniform Threshold Margins**: coordinate $k+1$ gives $e_{k+1}^\top \phi(E) = \pm \frac{c}{\sqrt{2K}}$ for $E \ge c_k$ vs $E < c_k$;
- **Identical Unit-Norm Skew-Bilinear Order**: $T^\top = -T$, $\|T\|_{\mathrm{op}} = 1$, and $\phi(E_1)^\top T \phi(E_2) = \frac{c^2}{K}(n(E_1) - n(E_2))$ **exactly**.

### 4.4 Non-Orthogonal Baseline Perturbation Stability Bound
In a real frozen LLM, $h_0$ depends on prompt and token position, so exact $R^\top h_0 = 0$ cannot hold deterministically for every prompt. Keep $R^\top R = \beta^2 I$ and let $q_E := \langle h_0, R\psi(E)\rangle$, $|q_E| \le \eta$ with $2\eta < \rho_0^2 = a^2 + \beta^2 c^2 + D\epsilon$, $\rho_E := \sqrt{\rho_0^2 + 2 q_E}$, and nominal constant-gain target $\bar\gamma_E := \frac{\sqrt{D}}{\rho_0}(h_0 + R\psi(E))$. Rationalizing $|\rho_E - \rho_0|$ gives:
$$\|\gamma_\epsilon(E) - \bar\gamma_E\|_2 = \sqrt{D}\frac{\|h_E\|_2}{\rho_E}\frac{|\rho_E - \rho_0|}{\rho_0} \le \frac{2\sqrt{D}\,\eta}{\rho_0\left(\rho_0 + \sqrt{\rho_0^2 - 2\eta}\right)} =: \Delta_\eta.$$
Consequently, for any lifted unit threshold probe $w' = R w_k / \beta$, after subtracting its prompt-dependent nominal baseline offset $\frac{\sqrt{D}}{\rho_0}\langle w', h_0\rangle$, the centered hard-step threshold margin remains at least
$$\frac{\sqrt{D}\,\beta c}{\rho_0 \sqrt{2K}} - \Delta_\eta.$$
If the write Gram matrix also drifts by $\|R^\top R - \beta^2 I\|_{\mathrm{op}} \le \kappa$ (or a second simultaneous window adds cross-term $2|\langle R_1\psi_1, R_2\psi_2\rangle| \le 2\eta_{\mathrm{cross}}$), replacing $2\eta$ by $2\eta + \kappa c^2 + 2\eta_{\mathrm{cross}}$ yields the exact generalized denominator-perturbation bound.

---

## 5. Lean 4.36.0 (`mathlib4 @ fc4f59e5`) Formalization Map

All results above are formalized in [C1_RMSNormSaturation.lean](../formal/C1_RMSNormSaturation.lean) (`namespace Stage12Math.C1`) using strictly elementary verified imports from `Stage10TheoremSuite.lean` (`Mathlib.Basic.Real.Basic`, `Mathlib.Analysis.Real.Sqrt`, `Mathlib.Algebra.BigOperators.Fin`, `Mathlib.Algebra.Order.BigOperators.Group.Finset`, and standard arithmetic tactics), with zero `sorry`/banned tokens and 1:1 `#print axioms` coverage for every public theorem.

- **Section 1 (Centered Ray Geometry & Coordinate Derivative Limit)**:
  `centered_ray_decomposition`, `ray_circle_or_ellipse`, `ray_difference_quotient_tendsto`, `ray_speed_sq`, `ray_speed_le_envelope`, `collinear_ray_cases`
- **Section 2 (Two-Point Product Law, Tradeoff & Missing-Square Counterexample)**:
  `lagrange_two_point`, `ray_speed_product`, `ray_speed_product_eq_iff`, `readout_sensitivity_product`, `center_leverage_tradeoff`, `one_power_lipschitz_counterexample`
- **Section 3 (Calculus-Free Lifted-Circle Chord Compression)**:
  `normalized_chord_identity`, `ray_chord_global`, `ray_chord_same_side`, `ray_chord_to_endpoint`
- **Section 4 (Threshold Heads & Two-Column Linear Writes)**:
  `threshold_head_optimal`, `threshold_slope_and_tail`, `two_write_radial_limit`, `two_write_crowding`, `two_write_threshold_iff`
- **Section 5 (Naive Obstructions, Paired Quadrature Basis, Isometric $K+1$ Compression & Perturbation Stability)**:
  `thermometer_sqnorm`, `skew_antipodal_zero`, `bipolar_extremes_indistinguishable`, `paired_sqnorm`, `paired_step_margin`, `paired_ramp_sign`, `quadrature_order`, `paired_skew_isometry`, `paired_order_bound`, `paired_order_pos_iff`, `paired_step_order_exact`, `augmented_step_gram`, `augmented_step_order`, `scaled_write_norm`, `scaled_write_chord`, `write_gain_perturbation`, `perturbed_step_margin`

*Verification boundary*: Local Lean compilation is intentionally skipped per repository policy; full `-DwarningAsError=true` kernel compilation and strict `{propext, Classical.choice, Quot.sound}` axiom audit run exclusively on GitHub Actions cloud via `scripts/ci/stage12_math_lean_audit.py` (we run `--static-only` locally to verify zero BOM, zero banned tokens, and 1:1 `#print axioms` parity).

---

## 6. Stage 13 Architectural Prescription

### Critical Implementation Scope Note on Stage 12
In [bridge_v12.py](../../stage12_pilot/bridge_v12.py), the explicit `rms_norm_zero` call sits on the B0/B+ **query path** (`h_in`), whereas the energy hook adds `delta_E = F.linear(z_tok, self.R_E[key])` to the layer output (`h_new = h_nat + delta_total`), which then passes through the frozen Qwen3.5-4B backbone's own `RMSNorm` layers and residual pathways across layers. Thus, while the Stage 12 2×2 replacement matrix decisively isolates the **readout representation** as Primary Bottleneck #1 (`Arm O` challenge exact `28.0%`, `thresh_flip_both = 1.6%`, `dir_flip_both = 0.0%`), the saved seed-1 run did not directly instrument layer-wise norm compression or $L_{\mathrm{read}}$. Stage 13 must both replace the representation AND directly log the geometric observables from Sections 2–4.

### Actionable Stage 13 Protocol (Fix Readout on Oracle `Arm O` First)
1. **Primary Diagnostic Basis — Balanced $(K+1)$ Hard-Step Code**:
   - Replace the 2-scalar linear injection `[z_old, z_safe]` on `Arm O` with the **isometrically compressed balanced $(K+1)$ hard-step code** $\phi(E) = \frac{c}{\sqrt{2}}(1, \sigma(E)/\sqrt{K})$ per window ($K+1$ columns per window vs $2K$ for full paired features, with identical Gram matrix, identical $\pm\frac{c}{\sqrt{2K}}$ threshold margins, and exact unit-norm skew-bilinear bin-count order).
   - Calibrate fixed knots $c_0 < \dots < c_{K-1}$ strictly on training-only statistics or prespecified task grids (aligned with $\tau^2$ thresholds in **shared physical energy coordinates** across both windows, so identical bin counts correspond to identical physical energies rather than mismatched per-window $z$-scores).
   - Pure function of `E_{b,k}` only (zero parser, exact `G0` pure-text preservation).
2. **Smooth Follow-Up Arm (if within-bin resolution becomes the bottleneck)**:
   - Use **smooth angular pairs** $\frac{c}{\sqrt{K}}(\cos(\frac{\pi}{2} s_k(E)), \sin(\frac{\pi}{2} s_k(E)))$ with smoothstep $s_k = 3 t_k^2 - 2 t_k^3$ ($t_k = \operatorname{clip}((E - a_k)/(b_k - a_k), 0, 1)$), avoiding the raw square-root ramp's unbounded endpoint derivatives while preserving exact constant norm $c$ and the skew-bilinear lower bound $\sin(\frac{\pi}{2}(s_1 - s_2)) \ge s_1 - s_2$.
3. **Control Joint Write Geometry, Parameter Count & Residual Balance**:
   - Use a joint scaled-orthogonal write frame with **disjoint subspaces** for old and safe windows ($R_{\mathrm{old}}^\top R_{\mathrm{safe}} = 0$) to eliminate cross-window norm crowding and cross-window norm variance $2\langle R_1 \psi_1, R_2 \psi_2\rangle$.
   - Compare against a parameter-matched control (per active layer: $2D$ for original, $2D(K+1)$ for compressed hard knots, $4DK$ for full paired features) or freeze orthogonal frame columns with a budgeted low-rank alignment. Match residual write RMS so excessive write norm does not attenuate prompt tokens (keep `full_ce` weight sufficient for `legal_rate >= 99%`).
4. **Instrument Geometric & Readout Diagnostics**:
   - Log per layer: write Gram drift $\|R^\top R - \beta^2 I\|_{\mathrm{op}}$, baseline cross term $q_E = \langle h_0, R\psi(E)\rangle$, cross-window term $\langle R_1\psi_1, R_2\psi_2\rangle$, actual RMSNorm gain ratio $\rho_0/\rho_E$, bin occupancy, and clipped-tail rate.
   - Sweep energy across each threshold at fixed prompt (and sweep nuisance window at fixed offset) while measuring both **analytic linear probe margin** (after subtracting baseline offset) and **native legal-candidate log-odds / free generation** to separate representation loss from downstream frozen-LM alignment.
5. **Strict Promotion Gate Before Reopening Learned Queries (`Step B`)**:
   - Promote from `Arm O` to learned query grounding (`B0/B+`) only after `Arm O` achieves **`>= 85%` both-correct on BOTH `thresh_flip` and `dir_flip`** and **`>= 99%` legal generation rate** (reporting exact denominators and Wilson/Clopper-Pearson uncertainty bounds).
