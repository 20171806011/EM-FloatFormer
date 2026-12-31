# Pass 6 · One locked vector per request (SL1–SL4b)

**Disposition: accept in scope.** The rank and leakage conditions account for a single real update vector, not an independent vector chosen after seeing a record. I found no blocking problem in the stated model. Two exact small examples below reject stronger claims: one cannot transfer arbitrary simultaneous edits through a public shuffle at no cost, and the heterogeneous trace condition does not by itself characterize feasibility.

**Review boundary.** I reviewed the text through SL4b and its use of the definitions and transfer statements of FW1, GX1, SC1, FI1, QC1–QC3. This is not an independent proof of the long two-bank theorem or an audit of SL5 onward. The following identifiers are SHA-256 values at inspection.

| Input | Digest |
|---|---|
| `stages/M3h_linear.md` through SL4b, including the blank line before SL5 | `5644D96F1AD698F2EEAEFAD99D27CE0B34C156BD8F1CCF4469418543CF8899EF` |
| `stages/M2c_cushion.md` | `B9D404988E503248C24D711F4FD0D318A265A54B00B147B621CD359620C2EBDE` |
| `stages/M3b_physical_joint.md` | `F4D720D44887BFF85BE4DB8C97A0B64FD627997FD6EF0BD34FB7B801B44E7F0F` |
| `stages/M3c_shared.md` | `1CA7C2EEFBF31723BCAB95E1B760EFA16EDA3699FB60466E15D20BD8696964F9` |
| `stages/M3d_interleaved.md` | `1AEA22927831E15FAC084E7E14089C62C70062C0A3371E89BAAB88DD8BFB331C` |
| `stages/M3e_tangent.md` | `F63FB7C462960157616FB55DFED4E77ABA031EC7E6DCC80A3D5351AD3640AD76` |
| [Independent checker](../repro/check_referee_locked.py) | `9F7C5BE9275BBCBB9513BCE97BD3CE557890C340D6828BB6DCAEDF3A335E46E5` |

## 1. Interpretation that makes the rank tests meaningful

The rows $F_i(z)$ are **real-linear in the update**. Their measurable dependence on the record can be nonlinear. The family of updates is indexed only by the requested subset and polarities. In particular these do not get a second route into the output. The lower rank bounds would fail for some more permissive models: for example, given perfectly observable site signs and a request-dependent mask directly at the output, one scalar could turn on any desired subset. The projector argument would also be inapplicable to arbitrary nonlinear maps of the update vector.

All $n$ sites have strictly positive gains, singleton requests are included, and old answers are frozen separately from protecting untouched new scores. If old answers alone were protected, a nonzero new score on a different site would not automatically be a violation. An update chosen after seeing a public permutation, a requirement conditional on **every** tape rather than averaged over them, and a shifted distribution of observations triggered by an edit are distinct experiments. The rank and dimension comparisons do not certify computational efficiency or storage for the fixed decision logic.

Minor precision edits I recommend:

* Call $F_i(z)$ explicitly a real-linear map from $\mathbb R^D$ to $\mathbb R$ or $\mathbb C$; state $\mathcal L\ge0$. The displayed products and operator norms already indicate this.
* Make the local notation explicit: $Z_i$ now denotes the frozen record, not FW1's hidden calibration sign; $D$ counts parameters, not the paid-loss target; $b$ now denotes $\rho\sigma$, not AR1's endpoint.
* For $D\ge 2n$, say **every site is complex and must support every unit polarity**. If only $m$ sites require the full complex circle, the same proof counts $n+m$ directions, not $2n$.
* State permutation invariance explicitly before the first use of the shuffle, not only later in SL2. The intended fair-bank, iid-cell and iid-calibration protocols allow it. Auxiliary marks should also admit permutation or an equivalent simulation preserving their access restrictions. Mere source-independence of an arbitrary nonexchangeable side tape is not an assertion that permuting its coordinates preserves its law.

## 2. SL1 · direction count and joint effort

For each singleton select an allowed update giving positive gain. Applying $F_i$ to any linear dependence kills all terms but the $i$th almost surely, while that site's response cannot be zero almost surely. This works across different probability spaces; no undefined joint event over all sites is needed. For complex requests restrict to the subspace annihilating off-site responses and use $h\mapsto E[\overline{T_i}F_i h]$. Missing any real direction of that plane gives a unit $y$ with zero cross term and thus no improvement. Two basis directions per site can be selected in the respective null subspaces. The sufficiency argument needs output rotations commuting with multiplication by the requested polarity, not arbitrary reflections.

For each fixed support $S$, introduce independent uniform test signs $y_i$ only to average the finitely many separate requirements. Their distribution does not change any record law. The first-order vectors $q_i=2^{-|S|}\sum_y y_i h_y$ satisfy
$$
 \sum_{i\in S}\|q_i\|^2+\mathbb E_y\|h_y-\textstyle\sum_i y_i q_i\|^2
      =\mathbb E_y\|h_y\|^2 .
$$
Linearity and Jensen give loss at $q_i$ at most the average signed loss at $h_y$. The scalar ball optimum therefore requires $\sigma\|q_i\|\ge a_i$, including the case $\sigma\|q_i\|>1$ since $a_i\le1$ whenever feasible. Conversely using the clipped conditional mean as a fixed feature does not reveal a truth to $h_y$. At all sites $a_i>0$ because $u_i>0$; no $0/0$ occurs. One coordinate per binary polarity site attains all demands with exactly the sum of required squared efforts, even when the record is continuous.

## 3. SL2 · the public tape and a failed extrapolation

Fix a permutation $\pi$ from physical sites to logical sites. At physical query $i$ the transformed rule runs the original rule at $\pi i$, translating the addresses of bank probes back along $\pi^{-1}$. With exchangeability, at this fixed tape component the conditional record and target law is precisely the logical law. Pointwise caps, path budgets, the price of each sign and the stopping inequalities on reached histories are unchanged. A finite mixture of those almost-sure statements is legitimate. Averaging next over $\pi$ makes every physical site's posterior-magnitude distribution the **same mixture** of logical laws. This requires conditioning the reader on $\pi$ but must not give $h_y$ access to the realized permutation. In the frame model the posteriors can be reconstructed from the actual record; the all-raw background of FI2 is a bound, not an available input.

For $s=1$ this symmetrization of a *pointwise* solution followed by fresh feature design works exactly. For general $s$, if the top $s$ required squared caps add to at most $b^2$, fewer than $s$ can exceed $b^2/s$. This gives SL2a; at $\lambda=1$ none exceeds one. The squeeze argument at a left-continuity point is valid by monotonicity of the rate in the gain, keeping a fixed comparison value below $u$ while taking the block limit.

**A strict scope witness.** Use $n=s=4$, $u=1/4$, $D=4$, $b=19/16$. At one site let $X=1$ with probability $64/247$ and zero otherwise. At the other three let $X=1/2$ constantly. These laws are realized by fair binary signs: reveal or erase for the first, and use a symmetric crossover $1/4$ for the others. The least caps are $13/16,1/2,1/2,1/2$, since $(64/247)h_{13/16}(1)=1/4$ and $h_{1/2}(1/2)=1/4$. Their squared sum is exactly $(19/16)^2$. The locked requests are feasible. But at the uniform cap $b/\sqrt s=19/32$ the mean gain is strictly below $u$:
$$
 \frac{(64/247)h_{19/32}(1)+3/4}{4}<\frac14 .
$$
Randomly shuffling this particular acquisition experiment *before* attempting to fit equal-effort features therefore loses feasibility. This is a fixed-record-law counterexample, not a separation of the optima over all possible redesigns of an archive.

## 4. SL3 · real projection and the actual worst singleton

For record expectation $m$ and norm cap $b$, minimizing squared error is orthogonal projection of $m$ onto the closed pointwise disk. To minimize energy for gain $u$ instead, project $c m$ onto it, $0<c\le1$. Along this curve magnitude ranges nondecreasingly from zero up to $\min(b,|m|)$ and the conditional gain $2|m||f|-|f|^2$ is nondecreasing there. Continuity follows by bounded convergence. At the selected gain, maximizing the gain less $(1/c-1)$ times energy proves energy minimality for $c<1$. When $c=1$, strict convexity of loss over the convex set forces every feasible gain maximizer to agree almost surely. This handles flat segments in the clipping path.

The real part in the compressed response matrix matters. The $j$th row is the real functional $h\mapsto E\,\operatorname{Re}(\overline{g_j}F_j h)/\gamma_j$, hence the matrix factors through a **common** $D$-space even when the $n$ expectations use different laws. For its $i$th column $C_i$,
$$
 \gamma_i^2=|\langle\Pi e_i,C_i\rangle|^2
     \le\Pi_{ii}\|C_i\|^2
     \le\Pi_{ii}(\gamma_i^2+\mathcal L).
$$
The last inequality uses the sum of squared perturbations, not the squared sum or squared mean of perturbations. Sum the diagonal of the single projection $\Pi$ and use monotonicity in $\gamma_i^2\ge d_i^2$. This proves the heterogeneous necessary condition even for exact zero leakage. The real Fourier construction gives a tight frame of unit vectors in all dimensions $1\le D\le n$, including $n=1$, $D=1$, and the even full-rank case where the alternating row is necessary. With equal minimal energies the leakage calculation equals the bound **in every column**, not just on average.

**Heterogeneous equality can fail.** Take $n=2$, $D=1$, $\rho=1$, $\sigma=b=1/2$, $u=1/3$. At site one take $X=1$ with probability $4/9$ and zero otherwise; at site two take $X=7/12$ constantly. Use a fair binary reveal/erase channel and a symmetric channel of crossover $5/24$. Then
$$
 \tfrac49 h_b(1)=h_b(7/12)=u,\qquad d_1^2=\tfrac19,\quad d_2^2=\tfrac14 .
$$
At $\mathcal L=1/6$ the left side of SL3 equals $2/5+3/5=1$. But each singleton must achieve the pointwise gain optimum, requiring magnitude $b$ on a positive-measure set. The scalar update must therefore have absolute value one for **both** requests, so the worst off-site energy is $1/4$, not $1/6$. It is attained by the two fixed clipped features. This refutes heterogeneous sufficiency without additional hypotheses, a claim the chapter does not make.

The same example tests the radius restriction in SL4. Here $B_D=1/6$ and $a^2=3/8<\bar V=113/288$. Even public shuffling of these observations gives two equal minimal energies $13/72>1/6$, since the demand still saturates the pointwise gain and the two energies are averaged. Mean posterior power is not generally a sufficient statistic once a small pointwise cap binds.

## 5. SL4–SL4b · posterior power, leakage and the contact coefficient

At each site the gain bound $u\le 2\sqrt{V_i}\,d_i-d_i^2$ requires $V_i\ge u$ and $d_i^2\ge t(V_i)$. The use of Jensen here is not in $d_i^2$ (the trace summand is concave in energy). For $q=\sqrt{v(v-u)}$, differentiating $t=2v-u-2q$ gives $t'=-t/q$ and $t''=u^2/(2q^3)$. Since $u^2=t(2v-u+2q)\ge4tq$, one has $(t+\mathcal L)t''-2(t')^2\ge0$. Multiplying by $\mathcal L/(t+\mathcal L)^3$ proves the claimed convexity on the interior. The endpoint $v=u$ follows by continuity, the case $u=1$ has no interior, and at $\mathcal L=0$ the trace test itself requires $D=n$. Inversion of $t(v)\le c^2$ on $u\le v\le1$ gives the stated inequality, including $c=0$ (infeasibility). If $b\ge1$, equalize the posterior powers first, then the multiplier $\sqrt{t(\bar V)/\bar V}$ is at most one. It is fixed before the record, and gives exactly the required gain and energy on every site. The projection bound and frame construction agree. This checks both directions without a common latent coupling of the site experiments.

In the symmetric bank experiments the polarity-free target is the calibration sign times the frozen vote and, where applicable, the frame. Its unit-disk best mean gain is precisely $\bar V$. Acquisition, including choice of a stopping law, is fixed independently of the revision request. Pilot statistics are available to $F_i$ only when actually purchased. Symmetrizing does not change the stop decisions conditional on the permutation, so the transfer optimizes over the **same** acquisitions, not over a product of unrelated optimal services. The rate substitution works within the given acquisition class; it is not exact for a preassigned feature map.

For $0<B_D<u$ the excess requirement is $(u-B_D)^2/(4B_D)$. In QC2a at fixed $\beta$, known frame and $\lambda=1$, this gives
$$
 \frac{\Phi''(z)}{2wD_*^2}\left(\frac{(u-B_D)^2}{4B_D}\right)^2
 \sim \frac{\Phi''(z)}{32wD_*^2u^2}(u-B_D)^4.
$$
The ordering of limits and the $\eta$ restriction for applying QC3 are essential. In particular this is not a leading constant for finite primary blocklength. The substitution in the feasibility test of QC3 must also change its target to $a^2$.

For $\beta=3/5$, $t=2/5$, $w=1/1024$ my independent enclosure of the last coefficient is
$$
 [563.7954913,\ 563.7954915].
$$
Here is the arithmetic behind the check. Twice the tangent residual is $(1-t)\ln(1/(1-z))-(1+t)\ln(1+z)$. The derivative is $2(z-t)/(1-z^2)>0$ on the indicated bracket $[.716558703073,.716558703074]$. With $v=(y-1)/(y+1)$ for $y\ge1$, expand $\ln y$ as $2\sum_{j=0}^{47} v^{2j+1}/(2j+1)$ and add the interval $[0,2v^{97}/(97(1-v^2))]$ by integrating the geometric series. The two endpoint residuals have opposite signs. Enclose $D_*=2z-(z^2-\beta^2)/(z-t)$ by interval substitution, $u=\beta^2+w(z^2-\beta^2)$ by monotonicity, and $\Phi''(z)=1/(1-z^2)$ likewise. Reciprocals have strictly positive denominators. The resulting lower and upper fractions round outward to the displayed interval.

## 6. Independent replay

The [checker](../repro/check_referee_locked.py) reads no other code or input. It evaluates actual conditional losses of two-point targets at rational plane orientations, a Walsh residual with nonzero higher-order contributions, both scope witnesses, and clipped-response alternatives. It checks the scaled real Fourier projection identities for **all** $1\le D\le n\le17$: the Gram entries before scaling are sums of powers of an $n$th root over frequencies closed under negation. Coefficient arithmetic modulo the monic polynomial for primitive $n$th roots makes these tests exact. Non-tight rational feature matrices are tested separately by orthogonalizing columns with rational arithmetic. The checker also parametrizes $v=(u+c^2)^2/(4c^2)$ for $0<c\le\sqrt u$ to test the decreasing convex trace curve and its inversion without a numerical square root. These finite cases do not prove the general rank or convergence results.

Both commands passed with active assertions and no third-party packages:

```powershell
python -B -s -S -X utf8 repro/check_referee_locked.py
python -B -X utf8 repro/check_referee_locked.py
```

Observed counts: 1,525 joint updates, 5,832 energy tests, 1,785 Fourier equalities, 440 column projection checks, 3,064 rank/power checks. AST inspection found 50 assert statements and no floating-point or complex literals.

