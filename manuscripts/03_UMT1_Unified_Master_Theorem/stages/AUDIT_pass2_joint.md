# Independent pass 2: GE1–GE4, FW1–FW10, GX1–GX4b, SC1–SC4

**Disposition: accept the mathematical estimates with their stated scope.** I found no failing inequality, missing entropy charge, or counterexample to the new adaptive quantile or exact private coding arguments. One sentence about knowing the panel length is false under a literal reading; it is not a premise of the theorems. There are also a few easy ways to overstate the radius conclusion. Precise edits and countertests are below. The sharp *ideal-frame* calculation at the end is an independent check on SC4, not an assumed ingredient of the paper.

I first reconstructed the cuts and tried to break them, then compared with the pass-1 FW and joint reports. I checked the use of AR1K, EQ3, ED3a and M1–M4, **not** the entire archive-rigidity engine or every phase theorem. No external data, code or unfinished result was used. The author files were read only. This is a snapshot audit; post-snapshot changes require a diff or recheck.

## Snapshot and actionable findings

SHA-256, raw file bytes. Main chapters and certificates:

    stages/M2_general.md          9abe0d7b02efd697872bbee6377e35640bd0392f809089511e552032aa5a18af
    stages/M2c_cushion.md         b9d404988e503248c24d711f4fd0d318a265a54b00b147b621cd359620c2ebde
    stages/M3b_physical_joint.md   90b976662cd1d14c2295c807b57dae6c0938a3649217aaefb505d8b2a70d0aa3
    stages/M3c_shared.md           9ed3dd09d3ce8f5a1cf0a85707b368803d085380b6ded7382517a245f53ebc73
    repro/check_general.py        bf125cce9240f600eabe2f90f39291b1b6699d25c7dfc65886b05404f79db1b3
    repro/check_exact_split.py    341a15be35a443874b1b06edad49e636fd530b7cd9a9b1282013ee35b128e0ff
    repro/check_cushion.py        e33ca395ab3e834ccc2efe3d35b8e6feee85b40d7bd948ff69a1fce9c8fe02be
    repro/check_physical.py       1cb4327ac900d0dc7fb823fecda7b2005e8da3500b58ac6848db2f2e2bdda740
    repro/check_shared.py         4677d4c69d07b6c117c6e493a98c09a7e0c1b894b62077c1a5bdd0df6ee8d586
    repro/umt_exact.py            d0716c3bee0aac686b9e7794f1012da38a7948840d67351df68a3ea3d854c901
    repro/check_review_joint.py   edcf22ef6d8c7332dc872c89c9cd399c164a6fda954735ab3aa586be8b69cc87

Interfaces consulted (only the specified arguments are covered):

    stages/M1_master.md           b006145cf207a76bf22bf6b30850b57f36b59d1b00d0d190d882188f64cc2932
    stages/M2a_edits.md           09a0d046bc22f30bab9d8918b4e024ec39914805a8751e1a59b6a9734e6c1790
    stages/M2b_archive.md         d5b2b82b8399defc43c73465eabd9ef41a299e9f19f5c49e88bcb98582d32058
    stages/M3_quotient.md         6c95fb066f25b77002aba7521088c1336d8eab7df88a0e54ddd16ae998583a10
    stages/M5_opening.md          90192d67c9787fa35cede02baf488ec8285b17cdc6a53146fa98fa54e9916529

* **SC3, line 115, minor literal overclaim.** A list of *all* strict subpanels with their arities identifies $d$ as one plus the largest arity; the declared port set may already give $d$. Replace “The prior, all strict subpanels ... do not tell the reader how large that length is” by “For every fixed $h$, all panels with $d>h$ have the same uniform conditional laws on any selected $\le h$ signs and the same $\delta$; neither that bounded-order information nor $\delta$ provides a uniform sufficient lookahead. The port count $d$ may itself be known.” The test's forced stopping, not the solver's ignorance of $d$, creates the obstruction.
* **SC3a, line 128, avoid double charging.** Say “the **sum of the two terms inside the expectation**, multiplied by $\chi$, dominates $\chi E(b_f-\lambda)_+^2$.” The clipping term alone does not. At zero pilots, $V=0$, that term vanishes even when $b_f>\lambda$. The displayed inequality and the later half-sum proof are correct.
* **SC3a–SC4, lines 128 and 142.** Prefer “a strictly positive lower separation, possibly infeasibility” over “a strictly positive further intercept” for every fixed $\lambda<z$. Already with a perfect frame, $\lambda<1-\sqrt{1-u}$ is impossible because the squared loss is at least $(1-\lambda)^2$. At equality a finite set of positive-noise Gaussian pilots still gives $V<1$ almost surely. There is no upper estimate for this regime in SC4. Its actual small-right-side statement is correct.
* **SC1, lines 7–19.** Say explicitly “$K,H$ are nonnegative integers; $w$ below is a mixture weight, not FW1's total price $(\beta-t)/2=1/10$.” In SC4's last paragraph the vote using the same calibration posterior means the **paid calibration** vote, not the pre-panel bank vote $B_i$. The notation works with that reading.
* **GX1/GX3.** EQ4 already restricts access to raw cells. To preclude an accidental extension of FW1's presentation convention, one could add “Given the raw banks, no side tape reveals their latent signs or sensor noises; any such side measurement must be part of the declared raw experiment.” A hidden corruption bit revealed separately can completely defeat the stated sensor coefficient. Conversely, the converse simulation table is *not* disclosed to the calibration policy. The current GX3 correctly distinguishes these two roles.
* **GE4, line 138.** “When a finite full-support optimizing mixture exists” is the most direct version. For an arbitrary optimal measure carried by full-support points, the same conclusion follows: its moment vector is in the closed convex hull of the realized points; a boundary support plane with zero mean gap restricts the law to a smaller affine dimension. Iterating leaves a relative-interior point, surrounded by a small simplex in that affine hull whose vertices can be approximated by actual finite convex combinations without losing containment. This gives a finite representation without introducing a zero face. Mere compactness of the *closed* menu does not by itself keep every selected atom off the faces.

During review GE1's common comparison crossover, GX3's notation and SC1's common reference neighborhood became explicit. The previously duplicated FW4c tag is now FW4r for the failed-mode inequality and FW4c for the fixed-rate specialization. I checked these changes. The pass-1 concerns about atomless histories, simulated marks, index independence and public cap lotteries are addressed by FW1, FW4, GE2 and the distinct SC protocol. The front-page formula uses the correct pre-edit baseline and the small-right-side qualification.

## 1. Entropy conservation and the posterior code

For GE1 subtract $\mathcal K$ from $\mathcal A$ to get $H(S|W)$, and move the cost of the label to the right. What remains besides the cap gap is
$$
 H(M|S,R)+\sum_i H(Z_i)-H(Z^n|S)
 =H(M|S,Z^n,R)+\sum_i H(Z_i)-H(Z^n|S,W).
$$
This equals the private-label term, the conditional total correlation, and $\sum_i I(Z_i;S,W)$. Splitting the last sum at $V_i$ is exact by the Markov hypothesis. Dropping the hypothesis would make the displayed GE1 right side too large by $\sum_i I(Z_i;V_i|S,W)$. GE1a's $u$ term has zero mean by the tower law. An unconditional dependence budget cannot be imposed separately at every reached context without further evidence.

The GE2 rank bound preserves $1+(m-1)+j$ moments. A two-sided perturbation preserving these cannot improve an optimum, so its objective slope vanishes. Feasibility forces a positive rate coefficient in the separating functional; the empty case uses projection instead. Uniform **independent** sampling of the delayed site is essential. In the deterministic construction the rounding respects the support; for a fixed approximant every positive limiting count fraction has a positive lower bound. At positive conditional entropy the least positive expected assigned count is $\Omega(V/n^8)$ with $V$ exponential. Relative error $n^{-2}$ leaves an exponent of order $V/n^{12}$ against only exponentially many tests. Each test sums independent assignments across words, not across cells. The type tag makes the uniform-count posteriors true. Exact transmission of typical words handles zero conditional entropy, and the atypical label still needs a legal fallback. None of this is a deterministic zero-slack result. In GE2a, posterior irrationality is a genuine obstruction conditionally on almost every public tape.

For GE3 the centered basis omitting one supported letter per site gives positive definite blocks even with holes; a singleton adds no block. With $\Pr(B^c)\le n^{-10}$ and $\|F\|=O(\sqrt n)$ the lost matrix is $O(n^{-9})$ in operator norm and the lost vector is $O(n^{-19/2})$. Inversion is stable by the fixed finite mixture. The multiplicative change is $1+O(n^{-9})$ uniformly, not merely in expectation. Thus positivity and the **upper** expectation estimate on every word hold. The exponential chord argument for a threshold $1+\epsilon$ gives the scaled exponent
$$
 -s(1+\epsilon)+(s+s^2)(1+O(n^{-r})).
$$
The leading negative terms for GE3 and GE4 are $-3/(4n^2)$ and $-3/(16n^4)$, respectively, stronger than the stated $-1/(3n^2)$ and $-1/(10n^4)$. The fallback mass is at most $3/(n+2)$. The cost rate of GE3 alone is a limiting region with vanishing relaxation unless suitable slack is available.

In GE4 the expansion $y=(x-\pi/n)/(1-1/n)$ stays uniformly interior for the **fixed** finite mixture, and changes the information by $O(1/n)$. None of the $y$ need be admissible posteriors. The second Gram correction concerns the candidate indices, not the source letters. Its sample size gives exponent $\Omega(Ln^{-16})$ at the requested entry accuracy; zeroing bad entries in both moments and dividing by $L$ is crucial. The matrix error is $O(n^{-7})$ and the Euclidean mean error $O(n^{-15/2})$, hence all weight factors are $1+O(n^{-7})$. The weighted candidate indices have exact one-site law $w$, so $Q$ has one-site law $\pi$. The one-sided bound $Q\le\Pi/(1-1/n)$ suffices to share a **single unflagged residual** with every label, exactly restoring every marginal. There is no claim that a private seed can be exposed, that all rows can be sampled with bounded fair-bit cost, or that point-mass target posteriors always achieve their information rate.

**Independent nonbinary stress.** The new verifier uses $n=4$, $\pi=(1/2,1/3,1/6)$, index weights $(1/3,2/3)$ and expanded rows
$(29/50,3/10,3/25)$ and $(23/50,7/20,19/100)$. Delete the all-zero index and, in each remaining product law, every word of density ratio above $31/20$. There are **47** such deletions across the 15 rows, not a one-word symmetric repair. An uncentered basis with exact $LDL^\top$ solves verifies both repairs, positivity of every pivot and the actual input-to-label kernel on all 81 words. The repaired mixture strictly overshoots the source somewhere but by less than $4/3$. Both an optimal scalar fallback for those proportions and the shared residual of mass $1/4$ work. Revealing the residual flag would give the wrong posterior.

## 2. FW and GX: both cuts must pay for one archive

* A fixed adaptive prefix of distinct panel probes is a cylinder after fixing coins. Every strict cylinder is blind, and a root tie becomes strict completion after one purchase. Thus partial purchase is not a sound mode. The nats prices telescope to $\Phi(\beta)-\Phi(\beta t_{r'})$, are positive, and implement the same threshold. FW3 uses compact mode-tagged intervals, not a convexified local action at an unobservable posterior. The Lipschitz bound follows from losses in $[0,4]$ and prior TV $|m-m'|/2$.
* With $\widehat R$ denoting the *same* chosen background throughout the bank identity, the exact remainder after subtracting $r_{\rm pair}$, both slope penalties and $\mathscr L/(2n)$ from the rate is
$$
 [\ln|\mathcal M|-H(M|\widehat R)+H(M|S,\widehat R)]/n.
$$
  The last entropy pays for the actual calibration record. On a bad mode the idealized substitution of the exact record cannot worsen either cost and costs at most $\ln2$ extra information; FW4r does not require dual attainment. A fixed polarity suffices for lower-bounding worst-request mean loss. The four costs in AR1K do not require a product survivor, disjoint trees or a deterministic encoder.
* At the GX raw cut, triangular order compares $I(S_1;M|R)+I(S_2;M|O_1,R)$ to $c_s I(O;M|R)$, and likewise in reverse. Replacing $O_1$ by $S_1$ in the conditioned term would be unjustified. At the simulated cut $\widehat R=(R,T')$ and the primary comparator can improve both endpoints; the calibration policy sees the old record. The verifier's asymmetric raw channel forces zero, copies or flips with probabilities $1/8,6/8,1/8$, respectively. The stored bit is selected from the two raw bits by the calibration sign. The survivor is read iff the label is one. In a particular positive-mass context the actual bias is $9/23<2/5$ but exposing the table makes it **one**. Thus the preferred mode would reverse. The exact exponentiated entropies give both triangular inequalities, $H(M|S,T')=H(M|O)=63(\ln2)/128$, strict $H(M|T')<H(M)$, a strict endpoint improvement and the four-KL identity. This is an accounting test at auxiliary references, not a numerical approximation to the AR1K neighborhood.
* FW5 uses union bounds on both satellites, not independence. Uniqueness is by center index, even with duplicate centers. The floor perturbations in weight have opposite signs. The translation cover preserves the per-word fractions and each survivor alone recovers the center. FW6's concentration applies twice, first to degrees and then to assignments. A shift of order $1/l$ dominates all $O(l^{-2})$ posterior errors; the exact reserve covers bounded total drift. In GX4b the nonzero mismatch expectations are uniformly $\Omega(l^{11})$ down to shell radius 20; the relative-accuracy exponent is $\Omega(l^7)$. For $j<20$, exact transmission costs extra at most $h(21/l)$ for large $l$. Rounding the stop weight up helps only because the employed stop dominates the zero-bias read on both requirements.
* FW7b's envelope is the tangent from $(t,0)$ followed by the strictly convex stop curve. At a short menu, evaluate the **actual** admissible action even if the baseline bias is zero. FW8 uses the exact lower terminal bias $5/19>1/4$ and the reliability and distortion constraints intersect at $m=4/5$. FW9 uses a *mean signed response ball* at fixed cardinality, not GX's pointwise squared criterion. $D_n\le q$ and the entropy identity imply $D_\pi\ge q-s/h'(q)$; losing at most $1/2$ on the truncated tail gives continuation probability at least $\gamma$ and the expected-price bound. The overhead for $q'=q-\kappa s$ fits by shrinking the neighborhood at both gaps. In FW10, conditional product transcript KL accounts for the $\delta_0$ term **without** multiplying by $p_l$; allowing repeated ports as new independent reference samples would break this comparison. Conditioning the bank on its target adds at most $\ln2$ in total correlation.
* GX1's hypothetical full pilot record simulates any early stop, and radial clipping yields exactly the stated loss. At $\lambda<1$ replacing $V$ by $\sqrt{E V^2}$ is generally wrong. For instance $V=4/5$ surely versus $V=1$ with probability $16/25$ and zero otherwise have equal second moments but different losses at $b=4/5,\lambda=1/2$. The new script also directly enumerates an equivariant **non-Gaussian test channel** on $C_4$ with erasures and antipodal mistakes, adaptive early stopping, and clipped outputs. It checks each true-frame loss, posterior loss, rotation covariance and the strict information order. This surrogate does not certify the Gaussian constants.
* For Gaussian pilots a chord $2v$ has equal-prior error $\mathsf Q(\sqrt{2s_g}v)$ by the projected variance $1/2$. In the dense case the first chord reaching $1/(2\sqrt{1+s_g})$ has $s_g v^2\le1$ under the stated selection. In the sparse case the comparison-series exponent $4j^2/\pi^2-1$ is positive for $j\ge2$. On the circle the nearest-point estimator's scaled error is dominated by $2|W|$, and its excess over posterior mean is $O(s_g^{-2})$ by the fourth moment. Thus the limit $1/2$ and the finite-$M$ log-log inversion have the stated signs and factors.
* For GX4b use strict convexity of the **stop derivative** once $\chi$ can exceed $1/2$. The new log brackets confirm $\Phi'(.97)/(2\cdot .97)<1.1$, $\chi\kappa<1/2$ with $\kappa=(1-\beta^2)^2/(1-\beta^2t^2)$, and both reported transition intervals. For $U_*>m_c^2$ the new tangent is below the old one at every read moment. At exact equality $U_*=1$ the finite shell exception applies. The fixed-menu endpoint and the moving-menu uniform results must not be interchanged without this argument.

## 3. SC: attempts to break the common quantile

The following checks use the actual chosen cap, not its ex ante maximum. Withheld capacity permits cheap stops at $m<t$; the stop support in SC1 must therefore hold all the way to zero. Indeed with
$$
 D_z=(z-t)^2+\beta^2-t^2=9/25,\qquad
 \chi=\frac{(z-t)\Phi'(z)-\Phi(z)}{D_z},
 \quad \alpha=\Phi'(z)-2z\chi,
$$
we have $.198<\chi<.199$, $.78<\alpha<.79$. The stop slack is at least $(1-2\chi)(m-z)^2/2$ and the read slack at least $(1/2-\chi\kappa)m^2$. Equality is attained at the two prescribed atoms. The calibration intercept is in $[.00035943770231,.00035943770232]$; its positive increment over the protected-only optimum is in $[.00000766587118,.00000766587119]$. These are not the FW8 tolerances or numbers.

**A second check on the mass bound.** Write $v=\Pr(A^c)$ and $s=r-r_{\rm pair}-R_c$. Put $a=E a_f-x$, $g=E b_f^2-u$, and
$$
 E_0=E[1_{A^c}(m-z)^2+1_A(g_1(m)-\beta^2)].
$$
Then a cancellation gives the exact identity
$$
 D_z(v-w)=2za+E_0-g .
$$
Indeed substitute $E a_f=t+v(z-t)+E[1_{A^c}(m-z)]$ and expand the stop squares. Both $a,g$ are nonnegative under the targets. By the two slack estimates and SC2b, $\alpha a+\chi g$ and $E_0$ are $O(s)$, so **$v=w+O(s)$**, stronger than needed. This independently excludes the attack of moving most completions onto a tiny subset of cheap paths. The paper's shorter Jensen proof gives $v<\gamma$ as soon as $s<\gamma\Phi(t)-R_c$, with this threshold in $[.00046339108273,.00046339108274]$. For larger $s$ the bounded right side suffices.

**Quantile stress.** The correct event is $A\cap\{N\ge j\}$, with $\ge$ at the chosen depth but $>$ in the truncation event. Using the unconditional upper quantile fails: take mass $.00999$ at depth $K$ with no completion and mass $.00499$ at depth $K-d$ with completion, the rest completing at zero ($K>d$). The unconditional $\gamma/2$ quantile is $K$ and gives a negative pilot allowance. The joint quantile is zero and the worst truncation loss is $.00749$, nearly the proof's $.0075$ bound. This is an extremal **tail-count test**, not a claim of feasibility at the entropy contact.

The script tests 46,510 capped histograms with $K-d=4$ and mass denominator 1000. Counts at or above 5 are equivalent for quantile membership. All non-completions are placed at $K$, the worst case for the strict upper tail. Unit down-set pilot schedules exhaust the generators of the cone of nonnegative nonincreasing schedules. For the chosen $j$, $\Pr(N>j)<3\gamma/2$ and $\Pr(A,N\ge j)\ge\gamma/2$ simultaneously. For the proof at arbitrary lengths, maximality gives the strict tail bound; if $j=K-d$, the event $A,N>j$ is empty. Truncating with an independent fair guess sacrifices at most half this tail mass. AR1K then uses gap $\gamma/4$ and cap $\min(n,\max(1,j))$ **without changing the simulation table, centers or four costs**. At zero one dummy cap suffices; above $n$ the entire survivor suffices. No reader with access to the future panel is needed.

On the completed intersection the terminal bias floor is $5/19$. Conditional on the old record, all remaining pilots are an independent experiment of size $K-N-d1_A$. The same $j$ therefore produces the lower frame charge $\chi(5/19)^2(\gamma/2)\Delta(K-d-j)$. Combining the two different sensor/depth cuts via a maximum retains this common charge. Minimizing is now legal; replacing the actual policy by a deterministic split **before** deriving the cut would not be. If $H<d$ or $K<d$ there is no completion. The literal short-test bound counts only $\ell=d,m<t$; withholding capacity avoids that particular event but not the rate gap.

For SC3 invert each nonnegative term of the minimizing split in the necessary direction. Sufficiency chooses a larger constant for the bank cap and smaller constants for the allowed frame error and sensor error, leaving a strict label budget. The asymptotics for $P_g$ at fixed SNR or group are not uniform asymptotics for an optimizing total budget with moving parameters. For SC4 the clipped-frame deficit at fixed $b,V$ dominates $(b-\lambda)_+^2$ **as a sum**. The stop mass lower bound is $2w/3$. The two-square inequality gives the factor $(w/3)\min((1-2\chi)/2,\chi)>0.000064$. Taking half the sum with SC2 is valid. The constructive weight $w''$ compensates the worst averaged deficit $\Delta+(z-\lambda)_+^2$; the clipped loss is nonincreasing in $b$, so both upward roundings are safe. This check covers $\lambda=z$ where a two-sided approximation of the stop bias would be needlessly delicate.

## 4. Additional falsification test: solve the disk-only intercept independently

This is an **auxiliary check on the exponent**, not a replacement for the ordered noisy-pilot theorem. In the ideal known-frame, clean-bank, unrestricted-depth limit with a usable panel, let $R(\lambda)$ denote just the calibration charge. Write $C=x-t$, $A_z=(z^2-\beta^2)/(z-t)=7/10$ and
$$
 h_\lambda(b)=b^2-(b-\lambda)_+^2 .
$$
The edit requirement is $E h_\lambda(b_f)\ge u$. The menu may include withheld stops on the entire interval. For $\lambda\ge z$, $R(\lambda)=R_c$ by the SC1 support and the same feasible atoms. For $\beta\le\lambda\le z$, I obtain
$$
 m=z+\frac{(z-\lambda)^2}{2\lambda-A_z},\qquad
 v=\frac{C}{m-t},\qquad
 R(\lambda)=v\Phi(m).
$$
Indeed $z\le m\le22/25$, $5w/6\le v\le w$, and $h_\lambda(m)-\beta^2=A_z(m-t)$. Thus stop at $m$ with mass $v$, and read at zero otherwise: both constraints bind. The supporting prices are
$$
 \chi_\lambda=\frac{(m-t)\Phi'(m)-\Phi(m)}{\lambda^2-2\lambda t+\beta^2},
 \qquad \alpha_\lambda=\Phi'(m)-2\lambda\chi_\lambda .
$$
The numerator is positive increasing and at $22/25$ less than $2\beta(\beta-t)$, so $0<\chi_\lambda<1$. Positivity of $\alpha_\lambda$ follows from $2\lambda\Phi(m)/(m-t)>A_z\Phi'(m)$: the left side exceeds $2\beta\cdot .9$ by the increasing ratio on $[z,22/25]$, and the right side is below $.7\cdot1.4$. The stop derivative is strictly convex on $[0,\lambda]$, negative at zero and nonpositive at $\lambda$, and is $\Phi'(b)-\Phi'(m)$ above $\lambda$. Thus the stop minimum is at $m$ including over withheld stops. The read benefit is at most $g_1(b)$ with equality at zero; $\chi_\lambda\kappa<1/2$. The two minima coincide by the price formula. This proves the claim, and expanding the displayed ratio gives
$$
 R(\lambda)=R_c+w\chi(z-\lambda)^2+O((z-\lambda)^3)
 \quad(\lambda\uparrow z),\qquad
 .00019363256374<w\chi<.00019363256375 .
$$
Thus a proposed linear penalty at the radius transition would be wrong even in the ideal experiment. This is **not** a leading finite-depth coefficient.

**A useful stress beyond the small regime.** For $0<\lambda\le\beta$, a tempting but false shortcut is that read at zero always gives the largest read benefit. In fact at read prior $b\in[0,t]$ the bonus over read at zero is
$$
 B_\lambda(b)=\frac{[(1-\beta\lambda)b-(\beta-\lambda)]_+^2}{2(1-\beta b)}
 \ \le\ k_\lambda b^2,\qquad
 k_\lambda=\frac{[1-\beta\lambda-(\beta-\lambda)/t]_+^2}{2(1-\beta t)}.
$$
This follows from $h_\lambda(q)=2\lambda q-\lambda^2+(\lambda-q)_+^2$ and $E b_f=\beta$ on reads. At $\lambda=\beta,b=t$ the bonus is strictly positive. One must control it with a price.

For completeness put $D_\lambda=(u+\lambda^2)/(2\lambda)-\beta$, let $m_\beta$ solve $(m_\beta-\beta)\Phi'(m_\beta)=\Phi(m_\beta)$, and set $D_c=C(m_\beta-\beta)/(m_\beta-t)$. The increasing tangent expression brackets $m_\beta$ in $(.927561975482,.927561975483)$. The following ideal-frame witness gives the minimum $v\Phi(m)$:

| Range | Stop bias $m$ | Stop mass $v$ |
|---|---|---|
| $D_\lambda\le D_c$ | $(C\beta-D_\lambda t)/(C-D_\lambda)$ | $C/(m-t)$ |
| $D_c\le D_\lambda\le m_\beta-\beta$ | $m_\beta$ | $D_\lambda/(m_\beta-\beta)$ |
| $m_\beta-\beta\le D_\lambda\le1-\beta$ | $\beta+D_\lambda$ | $1$ |
| $D_\lambda>1-\beta$ | infeasible | — |

To check it, $D_\lambda$ increases as $\lambda$ decreases, beginning at $C A_z/(2\beta)$ at $\beta$, giving $m=22/25$ there. In the first range $(m-\beta)/(m-t)=D_\lambda/C$ increases to the tangent ratio. Both constraints bind. In the second range the reliability is no smaller than required, and in the third the stop exceeds $x$. In all feasible cases $m>\beta$, so the stop benefit is linear and $v(m-\beta)=D_\lambda$ gives exact edit equality.

For the first range the prices are
$$
 \chi'=\frac{(m-t)\Phi'(m)-\Phi(m)}{2\lambda(\beta-t)},\qquad
 \alpha'=\Phi'(m)-2\lambda\chi'=
 \frac{\Phi(m)-(m-\beta)\Phi'(m)}{\beta-t}\ge0 .
$$
The same derivative argument as above supports the stop at $m$, and these prices make the read-zero and stop minima agree. Indeed $\chi'\le\Phi'(m_\beta)/(2\lambda)$ and $k_\lambda/\lambda\le k_\beta/\beta$: on its positive branch the numerator in $k_\lambda$ is the square of a positive affine function with negative intercept. Hence $\chi'k_\lambda\le \Phi'(m_\beta)k_\beta/(2\beta)<1/2$, controlling the read bonus. At $m_\beta$, $\alpha'=0$ and the same support proves the second range. In the third use $\alpha'=0$, $\chi'=\Phi'(m)/(2\lambda)$. At fixed $\lambda$ every read benefit is below $h_\lambda(m_\beta)$ since $k_\lambda t^2<2\lambda(m_\beta-\beta)$. Increasing the contact from $m_\beta$ to $m$ lowers its tangent at every such smaller benefit (the derivative of the priced tangent there has sign of the benefit difference). Thus no read is below the new support. At $m=1$ exact stops are forced. For $\lambda=0$ the positive required benefit is impossible. The full-menu witnesses use only read at zero and stops strictly above $t$, compatible with FW6 or its one-sided variant. The proof concerns ideal known frame only, not attainment of endpoint equality at any finite positive-noise pilot count.

## 5. Certificates, limits and replay

I inspected the author scripts and ran the five below with assertions active on Python 3.12.7. The entropy checks in check_general and check_cushion use exact multiplicative products; the rational repairs in check_exact_split test both sparse and full support. The circular example uses outward alternating exponential brackets, nonnegative Poisson recurrences, a tail at most the omitted mass, and positive-series ratio brackets: at $sx\le4096$ the first omitted Bessel term ratio is less than $1/2$ and then decreases. The left/right interval mass differences in check_physical have the correct ordering. The transition bisections and monotonic substitutions are valid.

**Minor certificate issue, resolved independently.** In check_shared's illustrative convolution, selecting a minimum by upper endpoint and comparing only with the two extreme allocations does not certify all the claimed *interior* indices. At $n=4,K-d=100$ the paper helper's intervals at indices 5 through 11 overlap that at 4; the gap at 5 is exactly $2^{-96}$. A robust edit is to compare every $i\ne j$: if $j_n=i_n$ cancel the identical primary term and compare pilot fractions; otherwise demand the selected upper endpoint be below the competitor's lower endpoint. The independent replay certifies **all** 15 claimed unique indices at higher precision and separately compares tied primary terms symbolically. This is not a flaw in the analytic minimization or the resulting theorem.

The independent replay uses only standard-library integers and rational arithmetic, including a scaled outward Mercator series (not the author's log helper), and tests the two price calculations plus the clipping counterexample. Run at the workspace root:

    python -B -X utf8 repro/check_general.py
    python -B -X utf8 repro/check_exact_split.py
    python -B -X utf8 repro/check_cushion.py
    python -B -X utf8 repro/check_physical.py
    python -B -X utf8 repro/check_shared.py
    python -B -X utf8 repro/check_review_joint.py

All six passed. Finite examples test constants, implementations and candidate counterexamples; they do not establish the asymptotic uniform quantifiers, tell us the AR1K neighborhood size, or imply an architecture-independent positive cushion.
