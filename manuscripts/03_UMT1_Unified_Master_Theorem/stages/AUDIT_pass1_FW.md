# UMT-1 / Pass 1 — independent adversarial audit of FW1–FW10

**Snapshot.** Reviewed `stages/M2c_cushion.md` (382 lines, SHA-256
`bb8a07151e669e1095bb3fe93175fed1c8e84ed96ca1bf3ad9db536b77b3dfc3`) and
`repro/check_cushion.py` (252 lines,
`e33ca395ab3e834ccc2efe3d35b8e6feee85b40d7bd948ff69a1fce9c8fe02be`).
I checked the M1–M2, M4, ED1, ED3a, EQ1 and AR1/AR1K interfaces.
AR1K is a premise here; I did not independently re-prove the archive engine.
The author chapter and verifier were not modified.

**Verdict.** The finite sign experiment with genuinely fresh panels, fixed
deterministic caps, the same accessible transcript, and the specified
mean-loss constraints survives. Its joint converse and separate code match
at the intercept and in order above it. I found no error in the tangent
formula, duality, threshold example, balancing lemma, moving-reference use
of AR1K, or tail KL bound. Three scope points need explicit conventions
before promoting this to a statement about arbitrary lifted implementations
or budgets. These are not counterexamples to the intended finite theorem.

## 1. Findings with countermodels and repairs

### FW-A1 — High if read literally on atomless spaces (FW1 lines 20, 27; FW2; FW4)

“On every reached positive-probability history” cannot mean testing only
individual atoms when the history contains continuous marks or tapes.
For example take $\ell=d=2$, $H=0$, $D=1/2$, $T=1$, any $0<t<\beta<1$,
and the FW5 bank code at $(a,b)$ with large $k=n$. Encode no $Z$.
The bank reader can inspect the entire survivor and retain the relative
phase of two independent Haar marks. This is invariant and atomless.
The literal truncated rule stops, predicts an arbitrary sign, and uses
$v=0$. Both tolerances hold. Every individual pre-panel history has
probability zero, yet $m=0<t$ and the stop is **strictly** wrong almost
surely. An atoms-only requirement would vacuously admit this code at
$r=\ln 2+o(1)$ although the short sound menu charges $\Phi(t)>0$.

**Repair.** At every depth require conditional soundness **almost surely for
the law of reached records at that depth**, with specified regular conditional
kernels; for finite records this is exactly every positive-mass history.
All actually available context at stopping and editing is included, and
there is no extra source observation after the panel. Canonical invariant
implementations can ignore the marks and satisfy the stronger pointwise
condition on their supported sign histories. If ED3a is also used for
measurable tables, its extension follows directly: for posterior mean $m_Z$,
$E[m_Zu_Z]$ lies in the protected kernel with norm at most $\rho E|m_Z|$;
$u_Z=\operatorname{sign}(m_Z)v$ attains the scaled ball image.

### FW-A2 — Medium/high: use one converse background consistently (FW1 lines 7–33; FW4 lines 107–141)

The chapter already suggests revealing presentation randomness. This is
**necessary**, not an interchangeable choice of independent reader noise
when the encoder used the very same marks. It matters in the displayed
four-KL formula as well as in the data-processing step.

* Take $n=2$ and $A$ the invariant relative bit of the two independent
  $C_2$ presentation marks on $Y$. Store $S$ and $Z_1\oplus A$ (bit notation).
  Probe both survivor cells. With $R$ empty, $I(Z^2;M\mid S)=0$ but
  $I(Z_1;V_1)=(\ln 2)/2$: the key is available on one erased side.
  Thus FW4b fails on the unaugmented conditioning variables. The label
  still pays the entropy of the key-masked symbol.
* A mixed-background FW4 can itself be false. Take $n=3$, the same relative
  bit $A$ from the first two $Y$ marks, and store
  $(X_1\oplus A,X_2\oplus A,X_3,Y^3,Z^3)$. The true endpoint errors are
  $D_0=1/6$, $D_n=0$; two bank probes suffice. The edit and calibration can
  be exact with $\lambda=1$, $D=T=0$. Thus $r=3\ln 2$ and
  $\mathsf R=\ln 2$. But with unaugmented $W=M$ the signs-only KL has
  $H(S\mid W)=\ln 2$ and a full signs-only error $1/6$. Pairing this KL
  with the **physical** $D_n=0$ in FW4 makes its first right side exceed
  $s$ by $[h'(q)-2\ln 2]/6>0$ at $q=b$ (also $q=1/16$).
  All encodings and reads above respect simultaneous phase rotations.

**Repair.** Let $U$ be the entire independent bank/archive presentation
tape available to the simulator, jointly with $R$ independent of $(S,Z^n)$.
Use $R^+=(R,U)$, $W^+=(M,R^+)$ throughout FW4b and the bank identities,
with Bayes errors $D_0^+,D_n^+$ and $\mathscr L^+$ on that background.
The simulated decoder need not use the extra knowledge; its actual error
and depth are unchanged. Since $D_j^+\le D_j$, using the actual errors in
the final lower bound with $\mathscr L^+$ only weakens it. The actual
pre-panel $V_i$ need **not** include $U$; keep its true posterior, modes
and losses. Conditional on $(S,M,R^+)$ this record uses only the independent
question and legal reader randomness. In the finite sign model or with
fresh independent presentation noise one can take $U$ empty.

Also specify that conditional on the entire pre-panel experiment and
initial tapes, the new signs and their presentation marks have law
$P_\beta(y'\mid Z_i)P_{U'}(du')$, with the latter fresh. Marginal
independence of marks from source and panel is insufficient: for $d=3$
let the encoder know the first two future marks for a fixed position $i$
and store $Z_i$ times their relative $C_2$ sign. Two marked probes at
that position now reveal $Z_i$ even
though the unmarked pair is blind and the marks are marginally independent
of $(Z_i,Y')$. This is excluded by genuinely fresh marks. Require $M\ge2$
for the two-element representation of $C_M$.

### FW-A3 — Medium: a fixed split is not a public lottery (FW1 line 19; FW7 lines 223–225)

“Two fixed caps” is correct if one pair is chosen **independently of the
tape and held constant for all runs**. Merely saying “before the source
arrives” is weaker. There is a strict separation even without borrowing
unused reads, if constraints are averaged over a public cap lottery.

Take $\xi=\tau=0$, $K=H=d$, $\beta=9/10$, $t=4/5$,
$x=1-2D=1/5$, $\lambda=T=1$, with $d$ large but fixed. Any fixed split
with $\ell<d$ costs at least $\ln 2+\Phi(x)$ by FW4 and Jensen on stop
biases. If $\ell=d$, $k=0$ forces $D_0\le b$, so the rate is at least
$2\ln 2-2h(b)=\ln 2+h(a)-h(b)>\ln 2+\Phi(x)$ by marginal entropy.

Let $d_A=a-b$, so $h(d_A)=\ln 2/2$. With small public probability
$\pi>0$ use $(k,\ell)=(0,d)$, encode each bank separately to zero-read
error at most $d_A$ and leave $Z$ unencoded. Uniform translates of the
shell of radius $\lfloor nd_A\rfloor$ cover a bank at log count
$n(\ln 2-h(d_A))+O(\ln n)$ by the same uncovered-count argument as FW5.
This branch costs $\ln 2+o(1)$, reads the full panel, and has paid
reliability $t$. Otherwise use $(d,0)$, FW5 and FW6 with
$$
 p_1=\frac{a-\pi d_A}{1-\pi},\qquad
 q_1=\frac{b-\pi d_A}{1-\pi},\qquad
 m_1=\frac{x-\pi t}{1-\pi}.
$$
The mean endpoints, deployed error and calibration target follow by
averaging; the edit $v=0$ suffices. The second branch's rate before the
vanishing overheads is $f(\pi)=r_{\rm pair}(p_1,q_1)+\Phi(m_1)$, with
$$
 f(0)=\ln 2+\Phi(x),\qquad
 f'(0)=-h'(a)b+h'(b)(d_A-b)-(t-x)\operatorname{atanh}x<0.
$$
Indeed $.109<d_A<.111$, $.060<b<.065$, $h'(a)>1.5$, $h'(b)<3$
give $f'(0)<-.057$ and $h(a)-h(b)>1.5\cdot .109>\Phi(x)$.
Choose $\pi$ first so both points stay in the FW5 neighborhood and
$f(\pi)<f(0)$; then choose $d$ so the $O(\ln(ed)/d)$ overhead fits,
and finally $n$ large. Even the **maximum** branch rate beats every
fixed split. There is no violation of FW7 with deterministic fixed caps.

### FW-A4 — Lower severity: rate, effectivity and small caps (FW3, FW5–FW7, FW9)

* Inverting a rate uses $|\mathcal M|\le\lfloor e^{nr}\rfloor$, not
  equality for arbitrary real $r$. Fix tolerances and the calibration law
  before the length limit. The inverse applies for all sufficiently large
  available $n$ relative to the required cap; no uniformity as a strict
  tolerance approaches an endpoint follows from FW6.
* The two-sided FW3 grid gives a value algorithm on the stated strict
  regimes; treat endpoint cases as supplied promises, not a uniform
  equality test for computable reals. For example
  $T=(1-\lambda)^2$, $D=1/2$ in the full menu gives $\ln 2$ for every
  $\lambda>0$ but $0$ at $\lambda=0$. The construction is existential
  given the optimizing atoms. For effective finite choices with strict
  headroom one can use rational inner approximations to $p,q$, round
  away from $t$, and search for strict feasible integer partitions with
  a positive exact-record reserve. This needs no exact equality oracle
  for a real-valued optimizer.
* FW7a can cover small $k_0$ as well by increasing its non-sharp upper
  constant: exact storage of all three words costs $3\ln 2$ and is
  admissible for every cap, and $\ln(e k_0)/k_0$ is bounded below on
  any bounded set of $k_0$. All incomplete-panel splits have the same
  menu, so for deterministic total-budget optimization only $\ell=0$
  and, if affordable, $\ell=d$ need consideration. At $H<d$ the latter
  is dominated by $\ell=0$ if one is free to choose the cap.

## 2. Further proof checks

| Label | Attack and resolution |
|---|---|
| FW1–FW2 | Each strict adaptive prefix is a cylinder after fixing the reader coins. Its likelihood is target-independent. At a root tie a paid first read leaves strict completion profit; at $H<d$ a truncated positive-price test cannot start. With $r'$ signs left, a full completion earns $J(m)$ nats and costs $J(t_{r'})$; telescoping the positive charges is consistent even at the last read. The sign of $B_i$ cancels in the squared loss. One fixed request lower-bounds the worse mean, and the clipped rule works for both. |
| FW3 | The mode-tagged intervals are compact, including both copies of a tie when legal. The integral lies in their compact convex hull by finite approximation. A four-atom optimizer has a dependence preserving mass and both attained losses. Opposite small feasible perturbations force zero rate change. The upward hull is closed (compact plus closed orthant); the separating normal has strictly positive rate coefficient by comparison with the feasible optimum. Attainment is asserted only in a compact-multiplier regime. The $2$-Lipschitz edit bound follows by comparing the same action table under priors at TV distance $\lvert m-m'\rvert/2$. |
| FW4 | The exact remainder after subtracting $r_{\rm pair}$, the four-KL term and both slope penalties from $r$ is $[\ln\lvert\mathcal M\rvert-H(M\mid R)+H(M\mid S,R)]/n$. Thus no conditional information is charged twice. Conditional subadditivity has the stated direction. Uniform side is included in each $V_i$. AR1K concerns arbitrary joint laws at moving references; residual XOR, independent reader tapes, simulation at $k=0$ by depth one, and capping at $n$ preserve the application. |
| FW5 | The two floor changes in satellite weight have opposite signs. The expected **good pairs** count uses two union bounds, not a false independence of satellite collisions. A unique-index pair is not double counted. Translating a subset and assigning the first covering index preserves the pointwise distance guarantee. Blockwise averaging only needs uniform positions, not a guarantee on every requested index separately. |
| FW6 | Use center indices, allowing duplicate centers. The first concentration step bounds every input multiplicity. In the second step each count is a sum of independent per-word indicators, despite dependency between different counts. Its least relevant mean is exponential for a fixed interior shell fraction. The ratio bound is $O(l^{-2})$; an inward grid shift of order $1/l$ dominates it even at ties. Absolute value handles a sign reversal near zero. Positive mixture weights give diverging lengths. The logarithmic reserve absorbs bounded aggregate drift; vacuous $\lambda=0$ and exact-record endpoints need separate treatment as in FW3. Independence of the chosen bank and calibration codes is used only for this direction. |
| FW7–FW8 | Full-menu paid reliability is $t$ on reads and $m$ on stops. Strict convexity gives exactly the tangent contact and the uniqueness cases, including the pure contact when $z=x_t$. An unavailable panel must recompute the cost of stopping at zero. In the example $5/19>1/4$ clips both posterior branches. Both derivative signs, the positive dual prices, the special no-read Jensen argument and the reported outward intervals check out. The early-event rate line is attained asymptotically by zero-bias and just-above-$t$ blocks, not by assuming a lower bound on gain per early stop. |
| FW9 | ED3a concerns a mean signed ball, not a realized truth or a pathwise score. $D_n\le\min(b+\xi,d_*)$ is enough for the moving-reference entropy bound. At the first feasible endpoint with $d_*<b$ the $q$ term is constant. Inverting near it uses the positive finite $p$ slope. Shrinking to the $\gamma/2$ neighborhood before truncation is necessary and present. A gain over the truncation of at least $\gamma/2$ forces continuation probability at least $\gamma$ because the maximum conditional bit gain is $1/2$. The $q-\kappa s$ construction leaves the claimed price margin, including zero initial headroom. |
| FW10 | Condition on all initial reader coins. The tail-start event is prefix measurable. The upper cut uses original supported rows in the normalized envelopes, not history-remultiplied rows. With no repeated ports the adaptive product transcript KL is bounded by full conditional total correlation; nonnegative prefix costs may be discarded. In the bank application conditioning on the target changes total correlation by $I(V;T\mid W_0)-\sum_i I(V_i;T\mid W_0)$, at most $\ln 2$. The factor $1/2$ on the marginal costs is the uniform side average. |

## 3. Two useful strengthenings

**FW4a/FW7 without finite dual attainment.** Let $e_*^{\rm edit}=(1-\lambda)^2$.
Every bad path still has edit loss at least this floor. For dual lower value
$v$ the bad-mass coefficient in FW4a can be reduced to
$v+\alpha D+\chi(T-e_*^{\rm edit})\in[0,\ln 2]$, by subtracting the
floor and testing the exact-record atom. More directly, replace every bad
record in the posterior **relaxation** by $(1,0)$. Both loss coordinates
are no larger than their actual values and the rate increases by at most
$(\ln 2)P_{\rm bad}$. Thus under the FW4 bank hypotheses, for actual
losses $\bar D,\bar T$ within the response model,
$$
 r-r_{\rm pair}-\mathsf R_{\ell H}(\bar D,\bar T;\lambda)
       +(\ln 2)P_{\rm bad}
 \ \ge\ \mathscr L/(2n)+h'(p)(p-D_0)+h'(q)(q-D_n).
$$
In particular if both targets hold,
$(\ln 2)P_{\rm bad}\ge -s+c_\gamma\ln(e k_0)/k_0$
even at a nonattained dual endpoint. This
is a robust bound, not the sharp coefficient of the FW8 example.

**FW10 equality at nontrivial continuation mass.** Take a fair target and
an independent fair gate. Given gate $+$ use the FW1 correlated pair;
given gate $-$ use independent uniforms. Read the gate and only complete
the pair on $+$. At $l=1$, $p_l=1/2$, $\Delta=\beta/4$, all $b_i=0$,
and $I_{\rm tail}=\delta_0=\Phi(\beta)/2$. Both FW10 inequalities are
equalities. A proposed extra factor of $p_l$ on $\delta_0$ would be false.

## 4. Independent finite replay

Run from the workspace root with assertions enabled:

    python -B -X utf8 repro/check_cushion.py
    python -B -X utf8 repro/check_audit_fw.py

Both passed on Python 3.12.7. The additional verifier uses only the Python
standard library. It compares entropies by exact products after exponentiating
with a common row count. It checks 1,024 equiprobable rows of a randomized
two-position joint encoder with strict inequalities in FW4b, 4,004 paid
history/horizon cases by backward induction over all unused ports, three
mark countermodels, balanced and unbalanced fixed-distance partitions,
the strict cap-lottery derivative signs, a gated equality and an adaptive
variable-length FW10 example with nonzero exposures. It does not prove
uniform asymptotics or compute the AR1K neighborhood or constant.
