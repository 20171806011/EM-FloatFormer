# Referee 7: mixed leading price with a locked update

**Verdict: accept UM3, UM3a–c within the fixed-allocation scope.** I tested the
case of simultaneous binding constraints, not just the separate one-cap limits.
The result concerns one selected site, two signs, risk and leakage averaged
over the indicated site record distributions, and a **single vector** chosen
from site and polarity alone. It does not fix the leading constant for a
scheduler that can reallocate unused probes. I found no mathematical failure
in the stated limit. The notation requests concerning Euler's number versus
the radius deficit, squared expectations and the known-frame example have
been reflected in the chapter.

Reviewed [UM3](M3j_master_law.md) against [QC1–3](M3e_tangent.md),
[SC1–2](M3c_shared.md), [FW1–6](M2c_cushion.md),
[GX1, GX3](M3b_physical_joint.md), [SL1–3](M3h_linear.md) and the
statement of [AR1K](M2b_archive.md). This pass rechecks the use of the bank
obstruction, not the separate proof of AR1K. It uses no conjectural bank
constant or unfinished acquisition result.

## Attacks on the converse

1. **Data-dependent acquisition or loss of context.** The paid rule sees the
   actual pre-panel history (M1/FW1), not an artificially disclosed whole
   bank. A completed panel begins at bias magnitude at most $t$. The sign
   posterior magnitude $R$ then differs from $\beta$ by at most
   $m(1-\beta^2)/(1-\beta m)\le m$; on stopping it equals $m$.
   Thus the sign-power control used in UM3b follows even with the stronger
   factor 1 in place of 2. Independent **potential** pilots are available
   only after both votes, so giving all $P$ cannot select a favorable frame
   law by mode. An observation of hidden sign-related information between
   these decisions would invalidate this argument, but is not a port here.

2. **Joint label, rare costly sites, shrinking $\beta$.** SC2b charges
   $J=E\Phi(m)$ in addition to the bank intercept for this same label.
   In the ordered sound menu the tangent residual is at least
   $(m-z)^2/2$ on stopping and $m^2/2$ on reading, since the paid read
   reliability is $t$ and $\Phi(z)=(z-t)\Phi'(z)$. For excess
   $O(\alpha^2/\beta^2)$ this yields $E[(m-zI)^2]=O(\alpha^2/\beta^2)$.
   The reliability margin is $O(\alpha^2/\beta^3)$ since
   $\Phi'(z)\ge\beta$. Dividing the resulting mixture discrepancy by
   $z-t\asymp\beta$ gives $|\Pr(I=1)-w|=O(\alpha/\beta^2)$.
   No bound requires $m$ to be uniformly close at every site.
   Independence of the potential pilots gives, for $r=RV_P$,
   $E|r-R|\le O(\beta)\Delta$ and
   $E[(r-R)^2]\le O(\beta^2)\Delta$. The stronger **first** moment
   estimate matters for the stop inequality. A generic square-root
   estimate there could change the leading coefficient.

3. **Rank heterogeneity.** Replacing SL3 by the stronger claim
   $\bar t\le B$ would be false. A stress test of the SL3 model takes
   $n=2,D=1$, $a=3/5$, $U=a^2$, $c>1$ near 1 and
   $\mathcal L=B=U/c^2$. Take constant posterior magnitudes
   $a(c^2+c^{-2})/2,a$ (binary symmetric observations suffice).
   Multiply their observed directions by the feature scales $1/c,1$;
   choose positive-polarity updates $a/c,a$, with $\rho=\sigma=1$.
   Both off-site energies equal $B$; diagonal amplitudes $a/c^2,a$
   give gain $U$ and are the lower roots, hence are minimum-energy.
   The trace bound is tight but
   $$
       \bar t-B>0,\qquad
       \frac{\bar t-B}{\bar v-U}=\frac{4}{(1+c^2)^2}\longrightarrow 1.
   $$
   This is a trace test, not a counterexample from the entire UM3 source.
   UM3c correctly keeps an $O(\alpha)$ remainder. In fact for
   $B<u$ the identity
   $$
     \frac{(B+\mathcal L)^2}{\mathcal L}
     \left(\frac{t}{t+\mathcal L}-\frac{B}{B+\mathcal L}\right)
       =t-B-\frac{(t-B)^2}{t+\mathcal L}
   $$
   yields $\bar t-B\le4(\bar v-U)+(U-B)^2/B$. The right side is
   $O(\alpha)$ uniformly, including $D/n$ near 0 or 1, since
   $B\sim u$, $l=O(\beta\sqrt\alpha)$, $\eta\le\alpha$.
   With $B\ge u$ the proof uses only $t_a\le U$ and does not divide
   by zero leakage. For $D<n$, $B=0$ cannot persist along a positive
   small-deficit sequence because $\mathcal D\ge u/4$ there.

4. **Projection versus addition of prices.** An independent scalar dual
   for UM3 is
   $$
     \sup_{s\ge0}\{s l-u s^2+w(e-zs)_+^2\}.
   $$
   Complete squares after subtracting $2s\sum\pi_i r_i h_i$ and
   adding $sl$. Equality holds at $h_0=s\beta$, $h_1=\max(e,sz)$,
   choosing $s=0$ when feasible or increasing $s$ until the linear
   constraint is tight. This proves the three-piece formula at both
   joins. With $\epsilon=\alpha/\beta^2$, the actual conditional
   means in UM3 have squared objective $O(\alpha)$ and can be made
   feasible by adding $O(\beta\epsilon)$ to both. This changes cost by
   $O(\alpha\sqrt\epsilon)$; replacing the weights in the objective
   costs $O(\alpha\epsilon)$. Thus the trace remainder cannot affect
   the leading projection. The demand in the ideal sign menu is
   at least $u+\eta+\mathcal D+u\Delta-o(\alpha)$, so the known-frame,
   unit-cap QC2 supporting cut applies without claiming implementability
   of that disclosure.

## Attempts to break the construction

* **Scale of the common downward shift.** A concrete asymptotic choice
  is $C_0=1024$. By QC2 and QC4a,
  $(\tilde m-z)\beta/\alpha=(1+o(1))\beta/(wD_*)\le
  (1+o(1))\,1024\cdot5/7$. The shift therefore protects the cap
  and more than covers the $a+\mathcal D$ energy overshoot. The gain
  error is $O_{C_0}(\alpha\sqrt\epsilon)$, smaller than the reserved
  $\alpha\epsilon^{1/4}$. A larger fixed $C_0$ does not license the
  same finite neighborhood: the verifier deliberately reproduces
  **failure** of gain at $C_0=2048$ for $e/\beta=10^{-7}$,
  $\beta=3/5$, $l=ze$, $\eta=\Delta=0$, while $1024$ succeeds there.
  This negative control rules out reading an asymptotic design as an
  unconstrained finite recipe.
* **Rounding at a binding energy.** Rounding up the stop count alone
  is unsafe at $\alpha=0$, $B=u$, since the two energies differ.
  The stated public lottery has exact mean count $n\tilde\pi_1$ and
  the permutation makes the same weights hold separately at each
  site. The label cap is the larger width, not a mean width. FW6's
  one-sided shells only improve reliability and gain because the
  prescribed amplitudes do **not** grow with that rounding. The
  covariance direction uses the actual posterior, not hidden signs.
  The rank frame and all update vectors remain fixed independently
  of both public coins. This works because SL3 measures leakage
  including the tape, not for every single tape value.
* **Endpoint $\alpha=0$ and bank floors.** In that case
  $\eta=\Delta=e=l=0$, so the fixed known-frame construction has
  gain at least $u$ at energy $u$. For $j=0$ the deployed reader
  is also a depth-one reader ignoring its available probe; for
  $j>n$ eliminate repeats. AR1K therefore sees
  $\min(n,\max(1,j))$, and GX3 applies to the sign menu with
  intercept $R_0$. The exact-storage fallback covers bounded effective
  depth or sensor error bounded away from zero. For positive $\alpha$
  the assumptions force the sensor and bank overhead, as well as
  $(1+\ln n)/n$, to vanish relative to $\alpha^2/\beta^2$.

## Independent arithmetic

[check_referee_mixed.py](../repro/check_referee_mixed.py) uses its own
integer-endpoint intervals with denominator $10^{84}$, outward division,
integer square roots and exact rational arithmetic. For $t=p/q$ the
positive tangent is isolated without a logarithm library:
$(1+z)^{q+p}(1-z)^{q-p}=1$ on $z>t$. This follows by writing
$\Phi(z)=z\operatorname{atanh}z+\ln(1-z^2)/2$. At $\beta=3/5,t=2/5$,
the mixed bracket at $l=ze$ lies strictly between
$0.35649920026136677395$ and $0.35649920026136677396$; the leakage-only
bracket lies in $(0.35641855818023658965,0.35641855818023658966)$.
The resulting mixed coefficient of $e^4$ lies in
$(148.70487321165907617528,148.70487321165907617529)$.

Additional tests use $\beta=1/10,1/20$. They independently optimize the
known-frame amplitude pair on a **specified two-mode menu**: clip first,
otherwise scale proportionally to meet the energy, or saturate the stop
and spend the remaining energy on the read. At each tested displacement,
the two endpoints around the predicted leading shift give opposite signs
of the optimized gain minus the target. The convex Taylor bounds control
the rate ratio without subtracting close entropies. These are brackets
for a menu transition, **not** global finite optimality claims. For the
upper design the tests include nonzero frame variance in the second-moment
algebra only; they do not model finite Gaussian samples.

Replay with active assertions:

    python -B -s -S -X utf8 repro/check_referee_mixed.py

Result: PASS — 252 projection duals, 5 rank-one stress cases, 72 menu
brackets, 144 achieved-gain checks. The proof, not these finite samples,
establishes uniform asymptotics.
