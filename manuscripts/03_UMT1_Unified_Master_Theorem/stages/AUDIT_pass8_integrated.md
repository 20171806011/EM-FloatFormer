# Pass 8 — stress test of the integrated law

**Disposition: PASS under the specified model.** I examined the staged proofs, not the scores of earlier reviews. My scope is the deductions M1/GE1, AR1K, EQ3–4, FW1–6, GX1–3, SC, FI, QC, ZR and SL1–4 into UM1–3. I checked the adaptive lower-bound interfaces and the use of the uniform bank and shell constructions; I did not independently rederive every case of the long AR proof. This review does not extend the conclusions to a non-symmetric raw MAP front end for achievability or to fixed, externally specified weights. The version of [the combined chapter](M3j_master_law.md) I reviewed initially had SHA-256 prefix `D6531EC8894CABFE`. The Gaussian strict-separation calculation at the end is an independent additional stress test.

## 1. Which information is present?

The primary reference is the AR1 constant $b$ (called $b_{\rm bank}$ in UM2). The label sees the raw pair and the calibration word; the rule is not also given an independent channel to latent bank truth. In particular the calibration signs are **not** hidden at encoding. In M1 one can put the latent factor $Z_i^{\rm cal}g$ in the target and the pair $(B_i,v)$ in the action, evaluating $|v-yB_iZ_i^{\rm cal}g|^2$. This avoids pretending that the earlier vote is exogenous truth. It is the same frozen vote under both requests. I recommended spelling out this convention, the subscript on $b$ and the absence of a free truth port.

UM1's impossibility test is at the full experiment, not at the policy-selected pilot count. After revealing all nonpilot primitives and potential pilot **observations** the individual target has posterior magnitude $V_K$ even if the frozen vote depends on the observations. Revealing pilot noises or the frame in this comparison would be invalid. Extra disclosure can only relax the feasible feature class. At a given amplitude, align with the conditional mean; conditional averaging of aligned amplitudes at fixed $V_K$ cannot increase energy or reduce gain. The optimal amplitude under energy price $q\ge0$ is $\min(\lambda,V_K/(1+q))$. The level $B=0$ is treated separately. Identical minimum energies force their common value to be at most $\mathcal L D/(n-D)$ if $D<n$ by SL3; no division by $\mathcal L$ at zero is needed. At $D=n$ the off-site constraint is met by disjoint directions. Full storage and this priced rule implement the threshold at equality, including an arbitrary $H$: the protected calibration truth is stored, and no additional panel is necessary. The primary error floor uses the iid observation pairs, not just a single-cell MAP claim on channels with shared latent noise.

## 2. Charging the adaptive policy correctly

* GE1 requires a Markov cut. In the ordered case the actual pre-panel record is generated from the label, raw data and independent reader inputs. In interleaving one must instead price the posterior given **both** raw banks and the label, not an eventual record containing an informative panel. Conditioning on the independent two-possibility simulation table in the clean bank comparator preserves the conditional charge because the encoder's only dependence on latent signs is through raw data. The actual paid certificate is not retested on that enlarged background.
* The sensor cut and depth cut are separate lower bounds on a common excess, not two full copies of one label charge. At the two endpoints the latent comparator has no worse errors than the raw experiment. Its reference centers and the four KL costs must be evaluated on this one enlarged background. The sensors need not be hard sufficient statistics for this converse. The *construction* uses the invariant symmetric statistic so that its transformed endpoints are attained by FW5. In the small coding neighborhood its rate shift is uniformly $O(\vartheta)$.
* For ordered reads the truncation quantile is defined using joint mass of completion and a depth event; it is not a depth quantile after conditioning on a particular realization of the pilots. On truncation one pays at most half the mass of the upper tail of bank depth, including paths that do not complete. The complementary depth event retains a fixed mass, and its frame precision is bounded before observing any pilot. For interleaving this argument would fail. In ZR3 fixing the **entire potential observation path** leaves the distribution of the remaining primitives unchanged. The full-survivor oracle error $e$ obeys $E d(e\Vert q)\le s$ from the conditional portion of the four KLs. The full panel likelihood ratio cannot exceed four even conditionally on that oracle, hence cannot improve its Bayes action for $e\le1/5$. The possible improvement costs at most $s/[4(1/5-.068)^2]<15s$ for $s>0$. This and the other endpoint slack give the stated uniform conditional floor. Conditioning on a selected count instead would not give such a floor.
* In ZR4, after truncation the replacement of the fresh panel by fair noise has law cost $\beta E m/2$ for the enlarged **original** experiment, also at a fixed potential pilot path. The event used to compare posterior variances is measurable at the realized pilot prefix after fixing independent nonpilot data. The restriction to good full pilot paths is made **after** this Jensen step. Variance lies in $[0,1]$, so admitting the extra exceptional mass $640s$ costs at most that much in partial expectation. The rescaling of $h$ uses ZR2a together with a reduced bank depth; it is not a comparison at fixed depth. At $h=0$ the new partial expectation is the full variance. A bounded positive $h$ allows a different order. Thus the ZR1 penalties apply to UM2 without any claim that a prefix event is independent of its pilot values.

## 3. Two restrictions on one update

The direction of the SL3 projection bound is crucial. It limits a sum of fractions of energies, **not** their arithmetic mean. SL4 instead uses convexity in posterior powers. Writing $c^2=\min(\lambda^2,B,U)$ gives the minimum posterior-power lower bound $U+(U-c^2)^2/(4c^2)\ge U+\zeta$. After giving all potential pilots and the full panel, the posterior power is at most $A_K(\beta^2+2J_*)$, by independence at this particular disclosure. The selected actual pilot power and panel information need not factor. Dropping frame contraction in the selected experiment then gives $g_+\ge\eta+\zeta$, so either the linear contact price or the quadratic one below scale $\beta^2$ applies. The doubling bound on $\mathcal P_k$ suffices when combining the radius and energy contributions. The scalar $a_{\rm eff}\le1$ is a consequence, not a sufficient feasibility test.

For large relative excess the cheap no-panel construction is legitimate even when $\beta\to0$. Indeed $a_{\rm eff}\ge\sqrt U$, and a bias $6a_{\rm eff}\le.9$ is feasible by the one-sided shell lemma, with rate $O(a_{\rm eff}^2+\ln(en)/n)$. The term $E V_{\lceil K/2\rceil}\ge\sqrt{A_K}/6$ is sufficient even with a **constant** response magnitude $c$; zero reporting at zero frame posterior can only reduce cost. The inequalities do not require that constant response to have energy no greater than gain.

Near contact use the clipped posterior with increased demand $U+\zeta$ first. Gain $G$ and energy $W$ satisfy $G\ge W$. The acquisition, not a pre-existing alignment of parameter directions, is permuted before fixing the features. Under the authorized tape averaging this equalizes the diagonal gains and energies. If $W>B$, scaling by $\sqrt{B/W}$ gives $\sqrt B(G/\sqrt W+\sqrt W)-B\ge 2\sqrt{BG}-B$, which is at least $U$ in both $B<U$ and $B\ge U$ cases. The off-site sum is then exactly $(n/D-1)$ times diagonal energy for the tight frame. The request vector can be a fixed signed multiple of the site direction, independent of the tape. The immutable primary/calibration branches remain untouched. Conditional-on-each-tape leakage or a requirement that a single edit implement several arbitrary sites simultaneously would require another analysis.

## 4. Mixed tangent coefficient

For ordered fixed allocation, $\alpha/\beta^2\to0$ implies $e=o(\beta)$, $l=o(\beta^2)$, $\Delta=o(1)$, where $e,l$ are the UM3 deficits. In near-optimal schemes both modes have mass bounded below independently of the varying parameters. The conditional $L^1$ approximation of $r$ to the nominal magnitude is essential: the displacement due to the pilots has first moment bounded by $E R\cdot\Delta=O(\alpha/\beta)$, not merely $O(\sqrt\alpha)$. Its second moment is bounded by $E R^2\cdot\Delta=O(\alpha)$. These estimates use fixed full disclosure after both votes. The $L^1$ bound prevents artificial loss of the radius term on stopped records.

I independently checked the sign in the heterogeneous trace expansion. For $B<u$ and eventually $\mathcal L>0$ it is
$$
 \frac{(B+\mathcal L)^2}{\mathcal L}
 \left(\frac{t_a}{t_a+\mathcal L}-\frac{B}{B+\mathcal L}\right)
 =t_a-B-\frac{(t_a-B)^2}{t_a+\mathcal L}.
$$
The final term, after averaging, is $O(\alpha)$ using $t_a\le U$, the conditional Cauchy–Schwarz bound and $B\sim u$. Thus there is enough information for the first-order energy half-space, but no justification for imposing a per-site energy cap on a converse. Replacing empirical mode weights by $(1-w,w)$ costs $O(\alpha\sqrt{\alpha/\beta^2})$ in the linear constraint and $O(\alpha^2/\beta^2)$ in the quadratic one. The compensating translation $O(\alpha/\beta)$ in both coordinates has squared-cost increment $o(\alpha)$. This argument includes the limits $e=0$, $l=0$ and approaching either transition ray. The QC2 cut with known frame and unit radius is applied to a sign power, not to the restricted update itself.

For the matching scheme, $D_*=(z-t)+(\beta^2-t^2)/(z-t)>7\beta/5$ implies the stop root shift is eventually less than $1024\alpha/\beta$ in the stipulated limit. The simultaneous downward shift in amplitudes has energy effect linear in $\alpha$, but gain cost beyond the projection only $O(\alpha\sqrt{\alpha/\beta^2})$. The reserve $\alpha(\alpha/\beta^2)^{1/4}$ dominates that cost. The count lottery is legitimate because it varies neither hard capacity nor the choice of the update. It exactly preserves the required weights under the independent public site permutation. At $\alpha=0$ it avoids the possible energy overshoot at $B=u$ that a deterministic upward rounding would cause. Perfect frame information then uses the known-frame option, not a claim of noise-free estimation at fixed positive Gaussian noise. With bounded length or depth, exact storage costs a constant absorbed in $\vartheta+f_n(j)$; its constant oriented amplitude $\sqrt u$ respects $\lambda\ge z$ and $B\ge u$. For growing lengths both integer widths have rounding cost $O((1+\ln n)/n)$, below the stated scale by hypothesis.

**Independent arithmetic.** At $\beta=3/5,t=2/5$ I bisected $(1+z)^7(1-z)^3-1$ for 75 exact rational steps starting at $[7/10,3/4]$. On this interval $D_*$ decreases since $(z-t)^2<\beta^2-t^2$. Both squared-distance expressions in the example increase (for the addition rule use that $z^2/u$ increases). Thus the full coefficients increase and can be tested at the two endpoints without independent-operation interval inflation. Both endpoints give the following floors after multiplication by $10^{16}$:
$$
 1487048732116590761\qquad\text{and}\qquad1494532347223204003
$$
respectively. This confirms the two printed intervals and a strictly non-additive coefficient. The [combined check](../repro/check_master_law.py) and [mixed check](../repro/check_referee_mixed.py) use their own arithmetic.

## 5. Additional negative control: separate tests really fail on the declared Gaussian channel

This example is not needed in proving UM1–3. It checks that replacing the joint test by the conjunction of the two relaxed tests fails on the model itself. Take even $n$, clean banks, $D=n/2$, $C_2$, any $K\ge d$, $H\ge d$, $\Gamma=1/K$, and the order-one contact $\beta=3/5$. Then $U=9223/25600$. With $X$ the absolute real part of the normalized sum of all $K$ pilots, the density on $x\ge0$ is
$$
 p(x)=\frac{\exp[-(x-1)^2]+\exp[-(x+1)^2]}{\sqrt\pi},
 \qquad V=\tanh(2X),\quad A=E V^2 .
$$
By SC7b, $1/2\le A\le1$. Set
$$
 c=1-\sqrt{1-U/A},\quad d'=10^{-4},\quad \epsilon=10^{-15},
 \qquad \lambda=c-d',\quad \mathcal L=B=Ac^2+\epsilon.
$$
Here $c$ is a local scale, not the minimum in UM2. Put $a_0=1/5$, $b_0=12/25$. Since $2a_0-a_0^2<U<(2b_0-b_0^2)/2$, we have $a_0<c<b_0$. On $X\in[1/3,1/2]$ of probability greater than $1/36$, $1/2<V<4/5$. These crude bounds follow from $5/2<\exp(1)<3$, $(5/2)^4>3^3$ and $\sqrt\pi<2$. Thus $A<.99$, so $B<\lambda^2$, and $B/A<b_0^2+2\epsilon<1/4$. Also $B<U$ since $U-Ac^2=2Ac(1-c)>a_0(1-b_0)$.

* With only the energy restriction the optimum is $2\sqrt{AB}-B$, by Cauchy–Schwarz and a scaled posterior, above $U+\epsilon$: it equals $U$ at $Ac^2$ and its derivative on $[Ac^2,B]$ exceeds one. Hence even $a_{\rm eff}<1$.
* With only the amplitude restriction, first impose cap $c$. The clipped optimum at least matches $cV$, which has gain $U$, and on $[1/3,1/2]$ improves the gain pointwise by
$$
 c(1-V)[2V-c(1+V)]>(1-3b_0/2)a_0/5.
$$
Decreasing the cap to $\lambda$ costs at most $2d'$ in gain. The resulting margin over $U$ exceeds $(1-3b_0/2)a_0/(5\cdot36)-2d'=1/9000$.
* With both constraints take shadow price $c^{-1}-1$. Completing the square around the unrestricted priced optimum $cV$ gives for all admissible $f$
$$
 E(2Vf-f^2)\le U+(c^{-1}-1)\epsilon
                       -E[(cV-\lambda)_+^2]/c .
$$
On $X\in[3,4]$ of probability greater than $1/(2\cdot3^9)$, $V>1-d'$ since $(5/2)^{12}>2/d'$. There $cV-\lambda>d'/2$. Thus the joint optimum is below $U-10^{-13}$ by $2(d'/2)^2/(2\cdot3^9)-4\epsilon>10^{-13}$. I tested the rational comparisons in this paragraph and the two preceding ones with exact fractions.

Each individual test therefore passes **strictly** and the true joint test fails strictly, despite allowing all the requisite panel lookahead. This is a check against an overly optimistic shortcut, not a counterexample to the stated result.

**Scope of the verdict.** All arguments concern precisely the authorized histories, the specified fresh observations, a unit target with the frozen earlier vote, site-wise expected risk and the stated leakage sum. They provide no empirical guarantee concerning a separately trained model and no certification of the unclaimed sharp constants or unfinished external tails.
