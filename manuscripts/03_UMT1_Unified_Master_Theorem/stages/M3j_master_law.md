## The four-way master law with one locked Euclidean update

The following is the combined quantitative result. It is for a specified experiment, not a universal lower bound on architecture names. Both **pointwise range** and a **global rank and regression budget** may bind. We optimize one joint label, a single acquisition procedure and fixed equivariant features. There is a sharp feasibility test even outside the small-excess regime. In the small regime there is an additional interaction: two edit restrictions can have a joint leading coefficient different from the sum of their separate prices.

### UM1. Model and finite feasibility

Use ZR1's primary endpoints, deployment cap and small neighborhood, cell model, delayed uniform independent question and erased side. Both orders are allowed as separate problems: the ordered protocol SC1 or the fully interleaved one of ZR1. Use their specified lookahead and hard path cap, the single fresh panel and the independent fresh frame on $C_M$ or $U(1)$ with pilot SNR $\Gamma>0$. There is no extra port for latent bank truth, frame or hidden pilot noise. The encoder still sees the calibration word as in GX1. Use permutation-invariant site laws and access with the public permutation of SL2 allowed. The construction needs the symmetric invariant MAP realization of GX1, fixed features implementing the specified observations, measurable equivariant posterior reports and the authorized public randomness. The converse needs no assumption that a particular architecture can implement these features. All comparisons are uniform over the two ZR1 contact families and their stated parameter ranges.

Here $k=1,2$ denotes **contact order**, not a read count. Use $z=4\beta/3$ for $k=1$ and $z=x_t$ for $k=2$, where $(x_t-t)\Phi'(x_t)=\Phi(x_t)$ on the positive tangent branch of FW7b. With $w=1/1024$ set
$$
 x=t+w(z-t),\quad u=\beta^2+w(z^2-\beta^2),\quad
 U=u+\eta,\quad R_{\rm ref}=w\Phi(z).
$$
Use $\eta=0$ at order one and $0\le\eta\le\beta^2/10$ at order two. The same archive must provide both primary endpoints, the deployed vote $B_i$, and mean paid reliability at least $x$ for the calibration vote. The reader may use the matched information certificates of FW2. Maintain both delivered services unchanged by an edit. For the new output take the SL3 architecture on the actual frozen records, with $1\le D\le n$ real parameters, response bound $b_e=\rho_{\rm edit}\sigma>0$, leakage allowance $\mathcal L\ge0$ and zero initial revised scores. At each requested site $i$ and each polarity $y=\pm1$ one fixed update, knowing only $i,y$, must predict $y B_i Z_i^{\rm cal}g$ at squared risk at most $1-U$. Here $Z_i^{\rm cal}$ denotes the true calibration sign, not the observed record. In M1 this is a joint loss $|v-yB_i Z_i^{\rm cal}g|^2$ of the revised output $v$ and the already frozen action $B_i$, with latent input $Z_i^{\rm cal}g$, not a new observation. Every such update must respect the same off-site budget $\mathcal L$ as in SL3. No change at all is allowed on either old branch, even when $\mathcal L>0$.

Set $\lambda=\min(1,b_e)$, $B=+\infty$ if $D=n$ and otherwise $B=\mathcal L D/(n-D)$. This $B$ is an output **energy**, not a likelihood bound. Put $V_P=|E(g\mid\text{first }P\text{ pilots})|$, $A_P=E V_P^2$, $\Delta(P)=1-A_P$ and define
$$
 \mathcal H_K(\lambda,B)=
 \max_{0\le f(V_K)\le\lambda,\ E f^2\le B}
                  E[2V_K f-f^2].
$$
For $B=0$ take $f=0$. Otherwise use $f=\min(\lambda,\alpha V_K)$, $\alpha=1$ if allowed and otherwise the unique $0<\alpha<1$ with $E f^2=B$. This follows by the energy pricing argument of SL3, or by maximizing the gain minus $(1/\alpha-1)E f^2$ pointwise. The second moment is continuous and strictly increasing up to a possible final plateau: if two values coincide the smaller multiplier already clips every nonzero input almost surely.

There is a finite-rate solution **if and only if**
$$
                      \vartheta\le q,\qquad
                 U\le \mathcal H_K(\lambda,B). \tag{UM1}
$$
In particular a nonzero rank and a large archive need not suffice. For necessity, even both full raw banks cannot beat the MAP error. For each new task give the estimator the true calibration sign, every nonpilot primitive and the full potential pilot observations, not the latent frame. The vote is simulable and known. All sites then have the **same** posterior-magnitude law $V_K$ even for pilot-dependent votes. A feasible design still meets its constraints with this disclosure by ignoring the extra data. The SL3 minimum energies at this enlarged experiment are identical. The trace bound requires that common energy to be at most $B$, equivalent to the second test (clipping to one never increases energy or error). Conversely store both MAP words and the calibration word, spend no bank or panel probes, assign zero panel capacity and use all $K$ pilots. The rule of gain $\mathcal H_K$ has energy at most $B$ and norm at most $\lambda$. Attach the SL3 real frame to its oriented prediction, with the actual frozen vote and known calibration sign. This costs at most $3\ln2$ per site, has sound stopping at any lookahead, and obeys exact old-output preservation. This proves UM1. $\square$

### UM1a. Two relaxed tests can both pass strictly on the Gaussian model

Even supplying all pilots, optimizing radius alone and energy alone does not decide joint feasibility. Take even $n$, clean banks, $D=n/2$, $C_2$, any $K\ge d$, $H\ge d$, $\Gamma=1/K$, and the order-one contact $\beta=3/5$. Then $U=9223/25600$. With $X$ the absolute real part of the normalized sum of all $K$ pilots, the density on $x\ge0$ is
$$
 p(x)=\frac{\exp[-(x-1)^2]+\exp[-(x+1)^2]}{\sqrt\pi},
 \qquad V=\tanh(2X),\quad A=E V^2 .
$$
By Cauchy–Schwarz on the normalized pilot sum (second moment two, inner product with the frame one), $1/2\le A\le1$. Set
$$
 c=1-\sqrt{1-U/A},\quad d'=10^{-4},\quad \epsilon=10^{-15},
 \qquad \lambda=c-d',\quad \mathcal L=B=Ac^2+\epsilon.
$$
Here $c$ is a local scale, not the minimum in UM2. Put $a_0=1/5$, $b_0=12/25$. Since $2a_0-a_0^2<U<(2b_0-b_0^2)/2$, we have $a_0<c<b_0$. On $X\in[1/3,1/2]$ of probability greater than $1/36$, $1/2<V<4/5$. Use just the first summand of the density: the probability exceeds $(1/6)(1/3)/2$. The bounds on $V$ follow from $5/2<\exp(1)<3$, $(5/2)^4>3^3$ and $\sqrt\pi<2$. Thus $1-A>(1-(4/5)^2)/36=.01$, so $Ac^2+\epsilon<c^2-2d'<\lambda^2$, and $B/A<b_0^2+2\epsilon<1/4$. Also $B<U$ since $U-Ac^2=2Ac(1-c)>a_0(1-b_0)$.

* With only the energy restriction the optimum is $2\sqrt{AB}-B$, by Cauchy–Schwarz and a scaled posterior, above $U+\epsilon$: it equals $U$ at $Ac^2$ and its derivative on $[Ac^2,B]$ exceeds one. Since $B<\min\{\lambda^2,U\}$, the UM2 minimum equals $\sqrt B$ (not the local $c$ here); hence even $a_{\rm eff}<1$.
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
On $X\in[3,4]$ of probability greater than $1/(2\cdot3^9)$, $V>1-d'$ since $(5/2)^{12}>2/d'$. There $cV-\lambda>d'/2$. Thus the joint optimum is below $U-10^{-13}$ by $2(d'/2)^2/(2\cdot3^9)-4\epsilon>10^{-13}$.

Thus even with sufficient lookahead and with a strictly passing scalar power test in UM2, there need not be any finite-rate system. This example uses the actual noisy frame law, not an abstract posterior distribution. $\square$

### UM2. Uniform finite-resource price and the rate cushion

Work on UM1, so $A_K>0$ and $B>0$. Write
$$
 \begin{aligned}
 c&=\min(\lambda,\sqrt B,\sqrt U),&
 a_{\rm eff}&=\frac{U+c^2}{2c\sqrt{A_K}},\\
 \zeta&=\frac{(U-B)_+^2}{4B},&
 X&=\eta+\zeta+(z-\lambda)_+^2 .
 \end{aligned}
$$
Use $\zeta=0$ when $B=+\infty$. Put $\mathcal P_1(X)=X$ and $\mathcal P_2(X)=\min(X,X^2/\beta^2)$. The linear branch for large $X$ matters when the desired energy is very small relative to the gain. Write $b_{\rm bank}=b$ for AR1's full-read endpoint. Let $h=b_{\rm bank}+\tau-q$, $L=K-d$, $\delta=\Phi(\beta)$ and $f_n(j)$ as in ZR1. With $K,H\ge d$ put
$$
 \begin{aligned}
 \mathcal B_{\rm ord}&=\min_{0\le j\le L}
                  \{ f_n(j)+\delta\,\Delta(L-j)^k\},\\
 \mathcal B_{\rm int}&=\min_{0\le j\le L}
  \{ f_n(j)+\delta\,[\Delta(L)+\mathcal T_h(L-j)]^k\}.
 \end{aligned}
$$
Use integer counts, the lower partial expectation of ZR1 and $+\infty$ for both expressions if $K<d$ or $H<d$. For either schedule $i\in\{\mathrm{ord},\mathrm{int}\}$, the infimum label rate of UM1 satisfies
$$
 \boxed{\begin{aligned}
 S_i&:= r^*_{i,\mathrm{lock}}-r_{\rm pair}(p,q)-R_{\rm ref}\\
 &\asymp
  \underbrace{\vartheta+f_n(K)}_{\text{bank}}
  +\underbrace{(a_{\rm eff}^2-z^2)_+}_{\text{weak frame or small response}}
  +\underbrace{\mathcal P_k(X)}_{\text{revision}}
  +\underbrace{\min\{\delta,\mathcal B_i\}}_{\text{stopping and shared reads}} .
 \end{aligned}}\tag{UM2}
$$
Uniformity includes arbitrary $n,D,\mathcal L,\rho_{\rm edit},\sigma$ in the stated domain and $0\le h\le\delta_*-.01$ with the ZR1 restrictions. The clean, asymptotic old-service reference with unbounded bank reads, full panel capacity and full stopping lookahead is
$$
 r_{\rm old}=r_{\rm pair}(p,q)+(x-t)\Phi'(x_t),\qquad
 r^*_{i,\mathrm{lock}}-r_{\rm old}
 =w[\Phi(z)-(z-t)\Phi'(x_t)]+S_i . \tag{UM2a}
$$
Indeed $x<x_t$ and the old service has the FW7b tangent price by SC6 and QC1, including the interleaved converse with both raw banks disclosed but no unpaid panel answer. The bracket is strictly positive for $k=1$ and zero for $k=2$. This baseline deliberately does not count a requirement that has not yet been made. At a given rate slack above $r_{\rm old}$, subtract the bracket times $w$: the remainder must dominate the right side of UM2 up to a lower constant, and an upper constant multiple suffices. This is a two-sided theorem about slack and resources, not equality of the comparison constants.


**Converse.** Let $s$ be the excess rate of a feasible architecture over $r_{\rm pair}+R_{\rm ref}$. Relaxing to the pointwise response class gives the lower bounds of SC7, QC3 and ZR1, initially without $\zeta$ and with $\min(\lambda,\sqrt U)$ in place of $c$. Indeed allowing response amplitude above one cannot improve the squared prediction criterion beyond radius one. The paid service, its stopping information and the full primary tree are unchanged.

Let $V_{\rm act}$ denote the mean over sites of the posterior powers of the **unit** targets on their actual records. SL4 gives
$$
 V_{\rm act}\ge (U+c^2)^2/(4c^2)\ge U+\zeta . \tag{UM2b}
$$
For a first upper bound enlarge the background as in FI2: give both whole raw banks, all panel signs and **all potential** pilots. This works for either order. The terminal vote is known and has modulus one. The posterior factors between the frame and the calibration sign on this background. With $J_*$ from FI2 we have
$$
 V_{\rm act}\le A_K(\beta^2+2J_*),\qquad
 s\ge J_*-R_{\rm ref},\qquad 2R_{\rm ref}\le z^2-\beta^2 .
$$
Here the first bound uses $E g_1(m)\le\beta^2+2J_*$; giving even unbought panel signs is a relaxation, not the basis of the stopping calculation. We obtain $s\ge(a_{\rm eff}^2-z^2)/2$. In particular $a_{\rm eff}\le1$ by also bounding the full sign power by one. That scalar inequality is not the feasibility test.

For the contact bound give the auxiliary bank information but keep only the actual selected observations. Let $g_+$ be the mean enlarged squared sign bias minus $u$, as in ZR3 or QC3. In the ordered case one may use the pre-panel context instead, with sign power averaged over the actual sound choices. Dropping the frame contraction only increases the power. Thus $g_+\ge\eta+\zeta$. At order one $g_+\lesssim s$ by the positive contact multiplier. At order two $g_+\lesssim \beta\sqrt s+s$ by QC3b. These imply $s\gtrsim\mathcal P_k(\eta+\zeta)$ by considering $s\le\beta^2$ and $s>\beta^2$ separately. Together with the radius term of the earlier pointwise lower bound this implies $s\gtrsim\mathcal P_k(X)$, since $\mathcal P_k$ is increasing and $\mathcal P_k(2v)\le4\mathcal P_k(v)$. Summing the finitely many lower bounds loses only an absolute factor. There is no assumed independence of a selected pilot set and its outcomes.

**Construction away from the contact.** Write $S$ for the right hand side of UM2. Suppose first $S\ge c_0\beta^2$ for a sufficiently small fixed constant $c_0>0$ to be chosen. Then $a_{\rm eff}^2\le z^2+(a_{\rm eff}^2-z^2)_+\lesssim S$. If $a_{\rm eff}>3/20$ or $\vartheta+f_n(K)$ exceeds a fixed small constant, the exact UM1 construction costs $O(S)$ above the reference. Otherwise use the SC7 no-panel code with $P=\lceil K/2\rceil$ pilots and $\lfloor K/2\rfloor$ for the bank. Stop biases are at least $m=6a_{\rm eff}\le9/10$; in particular $m\ge\sqrt U\ge\beta>x$. The cost above the primary intercept is $O(\vartheta+f_n(K)+a_{\rm eff}^2)$. Use prediction of constant magnitude $c$ oriented along the frozen vote times the posterior sign and posterior frame direction; at a vanishing frame posterior use zero. The resulting gain is at least
$$
        2cm E V_P-c^2\ \ge\ 2c a_{\rm eff}\sqrt{A_K}-c^2=U
$$
by SC7b, and energy is at most $c^2\le B$. This uses the actual available sign bias, not full sign disclosure. The rank implementation is given below.

**Construction near the contact.** Now $S<c_0\beta^2$. For small enough $c_0$, $\lambda\ge\beta$, $K,H\ge d$, the untruncated scheduling minimum is used and $X/\beta^2$ is uniformly small. The bound $\lambda\ge\beta$ uses $z\ge 11\beta/10$. First design a pointwise-cap estimator to meet the stronger demand
$$
                              U'=U+\zeta . \tag{UM2c}
$$
Choose a minimizing split in $\mathcal B_i$. In the ordered case use the SC6 schedule with that split; for interleaving use the ZR4 observable early release rule at that split. The resulting frame policy is independent of the calibration sign service, and its mean posterior variance $\bar\Delta$ is at most $\Delta(L-j)$ or $\Delta(L)+\mathcal T_h(L-j)$ respectively. This is uniformly small because $\delta\ge\beta^2/2$. The primary code costs $r_{\rm pair}+O(\vartheta+f_n(j))$. It meets both endpoint caps and the required deployment error even when $h=0$.

At order one, use stop bias $z$ and weight rounded up from
$$
           w+\frac{\zeta+z^2\bar\Delta+(z-\lambda)_+^2}{z^2-\beta^2}.
$$
This is less than one for small $c_0$. Zero prior bias on the remaining positions makes buying the full panel strictly optimal. GX1 bounds the total loss from frame and clipping by $z^2\bar\Delta+(z-\lambda)_+^2$ at the two design magnitudes. The display pays for this and the increased demand without decreasing the old reliability. At order two use QC3's active construction with $\eta+\zeta$ instead of $\eta$; this is permitted by taking $c_0$ small. In each case the calibrated vote and the matched certificates see the true records and have room for the entire panel. Rounding toward higher stop bias by the balanced shell argument preserves the bounds. The secondary cost over $R_{\rm ref}$ is
$$
         O(\mathcal P_k(X)+\delta\bar\Delta^k+\ln(e n)/n).
$$
This is $O(S)$, with the last term absorbed by $f_n(j)$.

**From a pointwise estimator to one rank-constrained change.** Symmetrize the constructed experiment as in SL2, so the gain $G$ and energy $W$ of the positive-polarity prediction are identical at every site. Use fixed features multiplying the real frame directions of SL3. It suffices to give the desired diagonal predictions of norm at most $\lambda$, energy at most $B$ and gain at least $U$. The remote-regime construction already does so. In the near regime use the clipped posterior, so $G\ge U'$ and $W\le G$ since the clipped magnitude is at most the posterior magnitude. If $W\le B$ nothing changes. Otherwise multiply the prediction by $\sqrt{B/W}$ before building the feature row. Its gain becomes
$$
          \sqrt B\,\big(G/\sqrt W+\sqrt W\big)-B
          \ \ge\ 2\sqrt{BG}-B\ \ge U .
$$
For the last step use $G\ge U+\zeta=(U+B)^2/(4B)$ if $B<U$, and $G\ge W>B$ otherwise. Every site costs energy at most $B$, so the exact frame construction has leakage at most $\mathcal L$ and operator norm at most $\sigma$. A single vector $y\rho_{\rm edit}v_i$ realizes the requested change independently of the random tape and observed data. The other output branches remain frozen. This proves UM2 in both orders. $\square$


### UM3. Joint leading price when two edit constraints bind

The order theorem hides how two limitations of a *single* edit interact. Here is a sharp local law for a **fixed allocation**, including the full archive optimization over heterogeneous acquisitions and joint labels. Retain the UM1 tangent experiment ($k=2$); use the ordered protocol with hard bank cap $j$, full panel capacity, $H\ge d$, and separate cap $P$ for pilots only after both votes. There is no transfer of unused capacity. The entire history is retained at the pre-panel and post-panel stages; the pilot stage reveals no additional sign data. One may alternatively supply the true fresh frame then, with $V_P=1$. Write $\Delta=1-E V_P^2$, $D_*=2z-(z^2-\beta^2)/(z-t)$, and
$$
 e=(z-\lambda)_+,\qquad l=(u-B)_+,\qquad
 (\pi_0,\pi_1)=(1-w,w),\qquad (r_0,r_1)=(\beta,z).
$$
Here index 0 means **read**, 1 means **stop**, not the action numbers of FW2. Thus $\sum_i\pi_i r_i^2=u$. Let
$$
 \mathcal D(e,l)=
 \min_{h_0\ge0,\ h_1\ge e,\ 2\sum_i\pi_i r_i h_i\ge l}
        \sum_i\pi_i h_i^2
 =
 \begin{cases}
 we^2,&l\le 2wze,\\[2pt]
 we^2+\dfrac{(l/2-wze)^2}{(1-w)\beta^2},&2wze<l<2ue/z,\\[4pt]
 l^2/(4u),&l\ge 2ue/z .
 \end{cases} \tag{UM3}
$$
If $l=e=0$ the two end formulas agree. Indeed the first feasible minimum is $(0,e)$. In the last case Cauchy–Schwarz is sharp at $h_i=l r_i/(2u)$. In between the linear constraint is tight (otherwise a positive free coordinate could decrease); after elimination the unconstrained quadratic minimum would have $h_1<e$, so $h_1=e$. This proves the formula, including uniqueness. In particular $e^2+l^2/\beta^2\asymp\mathcal D$ when the sum is nonzero: take the two individual lower bounds and the feasible choice $(l/[2(1-w)\beta],e)$.

Put $\alpha=\eta+u\Delta+\mathcal D(e,l)$. Along **every** sequence in this model with
$$
 \alpha>0,\qquad \alpha/\beta^2\longrightarrow0,\qquad
              \vartheta+f_n(j)=o(\alpha^2/\beta^2),
$$
the infimum excess $S_{\rm fix}=r^*_{\rm fix,lock}-r_{\rm pair}(p,q)-R_0$ satisfies
$$
 \boxed{\qquad S_{\rm fix}\sim
      \frac{\Phi''(z)}{2w D_*^2}\,\alpha^2 . \qquad} \tag{UM3a}
$$
The group and its resolution, the primary parameters in the stated neighborhoods, rank, response, leakage, $\beta$ in the two regimes, and all permitted integer counts can vary. At $\alpha=0$ the ideal calibration price over $R_0$ is zero, and for $\vartheta\le q$ the operational excess is $\asymp\vartheta+f_n(j)$. In particular this is not a leading constant for the separate finite-length correction or optimal variable scheduling.

**Proof, converse.** It suffices to consider feasible designs of excess $s=O(\alpha^2/\beta^2)$, since the displayed coefficient is comparable to $1/\beta^2$ and an upper construction of that order is given below. Average over a uniform site, with all usual randomness. Write $m$ for the pre-panel bias magnitude, $I$ for the stop indicator, $R$ for the terminal sign posterior magnitude just before pilots. Use the actual contexts, including the tape, as in FW2. In particular the terminal record for revision may retain the entire transcript. Giving it to a policy that discarded some of that record only relaxes the revision constraint. By QC3a,b and their weight estimate, writing $J=E\Phi(m)$,
$$
 \begin{aligned}
 s&\ge J-R_0\ge0,\qquad E[(m-z I)^2]=O(\alpha^2/\beta^2),\\
 \Pr(I=1)&=w+O(\alpha/\beta^2),\qquad
 u\le E R^2\le u+O(\alpha).
 \end{aligned} \tag{UM3b}
$$
Here the lower power bound follows from the required gain even ignoring the frame. On reads $|R-\beta|\le 2m$ by FW2, using $m\le t<\beta\le3/5$; on stops $R=m$. Give all potential $P$ pilots, independently of the earlier votes, so the posterior magnitude for revision is $r=RV_P$. Thus
$$
 E[(R-r_I)^2]=O(\alpha^2/\beta^2),\quad
 E|r-r_I|=O(\alpha/\beta),\quad E[(r-r_I)^2]=O(\alpha).
$$
Indeed $E[(1-V_P)^2]\le E(1-V_P)\le\Delta\le\alpha/u$ and $E R=O(\beta)$. In particular $\bar v=E r^2=(1-\Delta)E R^2=u+O(\alpha)$.

Use a site subscript $a$ now. Apply SL3 to these enlarged experiments, on which every original prediction is still implementable. Let $t_a$ denote the least energy at that site for gain $U$, using the optimal aligned, possibly clipped response of magnitude $f\le\min(r,\lambda)$, and write $v_a=E_a r^2$. The gain is exactly $U$. Hence $0<t_a\le U$, and
$$
 (U-t_a)^2\le4t_a(v_a-U)
$$
by Cauchy–Schwarz on $U+t_a=2E_a(r f)$. The trace bound implies the following stronger local consequence, using bars for arithmetic site means:
$$
                        \bar t\le u-l+O(\alpha). \tag{UM3c}
$$
For $B\ge u$ this holds since $\eta\le\alpha$. Otherwise $l=O(\beta\sqrt\alpha)$, so $B\sim u$, $D<n$ and $\mathcal L>0$ eventually. Subtract $B/(B+\mathcal L)=D/n$ from the mean in SL3 and multiply by $(B+\mathcal L)^2/\mathcal L$ to get
$$
 \bar t-B\le\frac1n\sum_a\frac{(t_a-B)^2}{t_a+\mathcal L}.
$$
Where $t_a\le B$ the summand is at most $4(v_a-U)$; otherwise it is at most $(U-B)^2/B=O(\alpha)$. Since $\bar v-U=O(\alpha)$ this proves UM3c without symmetrizing a given update design.

Set $d'=r-f\ge0$. We have $E[(d')^2]=\bar v-U=O(\alpha)$ and $2E[r d']=\bar v-\bar t+E[(d')^2]\ge l-O(\alpha)$. Put $h_i=E(d'\mid I=i)$ for $i=0,1$; the probabilities are bounded below, so $h_i=O(\sqrt\alpha)$. By the first-moment estimate for $r-r_I$, $h_1\ge e-O(\alpha/\beta)$. Replacing $r$ by $r_I$ in the linear constraint costs $O(\alpha)$ by Cauchy–Schwarz. Replacing the actual weights by $\pi_i$ costs $O(\beta\sqrt\alpha\,\alpha/\beta^2)=o(\alpha)$ there and $O(\alpha^2/\beta^2)=o(\alpha)$ in the squared objective. Thus increasing both $h_i$ by a sufficiently large constant times $\alpha/\beta$ makes them feasible in UM3, increasing the objective by $o(\alpha)$. Jensen gives
$$
 \bar v-U=E[(d')^2]\ge\mathcal D(e,l)-o(\alpha),\qquad
 E R^2\ge\frac{U+\mathcal D(e,l)-o(\alpha)}{1-\Delta}
               \ge u+\alpha-o(\alpha).
$$
Apply QC2's supporting cut to this same sign menu with **known frame and unit cap**, paying for the last squared-power demand in addition to the old reliability $x$. With $\eta$ there replaced by $\alpha-o(\alpha)>0$, QC2a gives the desired lower bound on $J-R_0$. This argument explains why the energy deficit in UM3 is relative to $u$, not $U$: the difference $\eta=O(\alpha)$ in its linear constraint costs only $o(\alpha)$ in squared distance.


**Proof, construction.** Put $\epsilon=\alpha/\beta^2$ and $a=\alpha(1+\epsilon^{1/4})$. Use the QC2 known-frame, unit-cap design for ideal extra demand $a$. Its read and stop design magnitudes and weights are
$$
  s_0=\beta,\quad s_1=\tilde m=z+O(\alpha/\beta),\qquad
  \tilde\pi_1=\frac{w(z-t)}{\tilde m-t}=w+O(\epsilon),\quad
  \tilde\pi_0=1-\tilde\pi_1,\qquad
  \sum_i\tilde\pi_i s_i^2=u+a.
$$
Take the minimizer $(h_0,h_1)$ of UM3, so $h_i=O(\sqrt\alpha)$. Fix $C_0=1024$ and prescribe oriented prediction of magnitude
$$
                V_P\,b_i,\qquad b_i=s_i-h_i-C_0\alpha/\beta
$$
in mode $i$. The orientation uses the actual vote, sign posterior direction and frame posterior direction, with zero output at vanishing frame posterior. Both $b_i$ are positive for all sufficiently small $\epsilon$. The first is below $\beta<\lambda$, the second is at most $\lambda$ by $h_1\ge e$ and the displacement estimate: from QC2 and QC4a, $(\tilde m-z)\beta/\alpha=(1+o(1))\beta/(wD_*)\le(1+o(1))5/(7w)$. The constant $C_0$ is for sufficiently small $\epsilon$, not a global finite-parameter prescription. These are design amplitudes, not an instruction to observe any latent variable.

Here are the two constraints separately. We have $2\sum_i\tilde\pi_i s_i h_i\ge l-O(\alpha\sqrt\epsilon)$ from UM3 by the displacement and weight estimates. Also $\sum_i\tilde\pi_i(s_i-h_i)\ge\beta(1-O(\sqrt\epsilon))$. Consequently the energy is at most
$$
 (1-\Delta)\sum_i\tilde\pi_i b_i^2
 \ \le\ u+a-l+\mathcal D+O(\alpha\sqrt\epsilon)
       -2 C_0\alpha(1-O(\sqrt\epsilon))+C_0^2\alpha\epsilon
 \ \le\ u-l\le B .
$$
The constants in the first two error terms do not depend on $C_0$; for the last inequality $a/\alpha\to1$ and $\mathcal D\le\alpha$. If the actual terminal sign magnitudes are at least $s_i$ in the respective modes, the achieved gain is at least
$$
 \begin{aligned}
 (1-\Delta)\sum_i\tilde\pi_i(2s_i b_i-b_i^2)
 &=(1-\Delta)\big[u+a-\mathcal D+O_{C_0}(\alpha\sqrt\epsilon)\big]\\
 &\ge U .
 \end{aligned}
$$
Indeed the squared shift of the two magnitudes is $\mathcal D+O_{C_0}(\alpha\sqrt\epsilon)$ after the change of weights and common downward adjustment. The reserve $a-\alpha=\alpha\epsilon^{1/4}$ dominates this error and $O(\Delta\alpha)$, since $\Delta\le\epsilon$.

To implement the mixture without an energy overshoot from rounding, use a public coin between $\lfloor n\tilde\pi_1\rfloor$ and $\lceil n\tilde\pi_1\rceil$ stops, with mean exactly $n\tilde\pi_1$. Use the SL2 public permutation consistently on the banks and signs. The stops have a balanced shell with actual magnitudes at least $\tilde m$ (round the design upwards as after GX4b); the remaining signs are not encoded and the full panel is bought at prior zero. Old reliability is at least $x$ and FW2 is sound in both modes. Each site sees the specified weights, including the tape in both risk and leakage averages. The design energy and gain estimates therefore apply site by site. Now use the SL3 feature frame with these very predictions. The updates depend only on the requested site and polarity. No public randomization of the caps is involved.

Each possible stop count is of order $n$ for large $n$ and the shell error fractions lie in a common compact subinterval of $(0,1)$. Even the **larger** of the two label widths costs at most $\tilde\pi_1\Phi(\tilde m)+O((1+\ln n)/n)$ per position. Use the bank construction in GX3a (the transformed endpoints and FW5 alone), costing at most $r_{\rm pair}+O(\vartheta+f_n(j))$. The two label indices specify one joint label. Both error terms are negligible since $(1+\ln n)/n\le f_n(j)$ and the assumptions force $n,j\to\infty$. QC2a at extra demand $a\sim\alpha$ proves the matching upper bound.

For $\alpha=0$, use the same rounding with $\tilde m=z$, $\tilde\pi_1=w$ and $b_i=r_i$; $V_P=1$ almost surely, $\lambda\ge z$, $B\ge u$. This gives exact design energy $u$ and gain at least $u$. For bounded length, bounded bank cap or sensor error outside the small coding neighborhood use full MAP storage and exact calibration storage with constant oriented magnitude $\sqrt u$; the rate cost is then covered by a constant times $\vartheta+f_n(j)$. The matching lower order follows from GX3, with the known-frame menu cost $R_0$ by QC1 and the bank cap $j$ (use the bounded-cap endpoint of AR1K as in SC7). This completes UM3a. $\square$

**A non-additive example.** Fix $\beta=3/5$, $t=2/5$, $\eta=0$, using the known-frame option ($\Delta=0$). For $l=ze$ with $e\downarrow0$ we have $2wz<z<2u/z$. One realization uses even $n$, $D=n/2$, $\mathcal L=u-ze$, $\lambda=z-e$. The coefficient of $e^4$ under UM3a's bank condition is
$$
 \frac{\Phi''(z)}{2wD_*^2}
 \left[w+\frac{(1/2-w)^2 z^2}{(1-w)\beta^2}\right]^2 .
$$
The bracket is strictly larger than either individual squared-distance coefficient and strictly smaller than their sum $w+z^2/(4u)$. Indeed both constraints bind with positive multipliers; for the strict upper comparison use $(1-2w)^2u<(1-w)\beta^2$, which follows from $z\le4\beta/3$ and $0<w<1/2$. In the two outer regions one contact alone absorbs the other. Adding two independent penalties before taking a square would in general give the wrong leading constant. The correct coefficient lies in $(148.70487321165,148.70487321167)$, versus $(149.45323472231,149.45323472233)$ for that addition rule. To check the numbers without fitting a curve, write the tangent function as $-t\operatorname{atanh}z-\ln(1-z^2)/2$. For $t=2/5$ its positive root solves $(1+z)^7(1-z)^3=1$ on $[.66,.8]$, where the product is strictly decreasing. Bisect 195 times using exact integer signs; substitute intervals for $z$ in the displayed expressions, with $\Phi''(z)=1/(1-z^2)$.

