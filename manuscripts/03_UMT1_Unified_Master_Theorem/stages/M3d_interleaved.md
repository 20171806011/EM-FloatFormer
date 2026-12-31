## Theorem III-D. Free interleaving: an order separation at fixed path budget

Scheduling can change the small rate penalty by an **unbounded factor**. Here all three kinds of probes may arrive in any order, including calibration signals before the bank vote. A reader can devote disproportionately many pilots to a rare ambiguous case, but it cannot concentrate the need for a calibration panel on a vanishing set. We prove both assertions against one joint label. The key is to price the calibration posterior with **all raw bank information** and then remove its effect on the deployed bit reader by a total-variation argument. The posterior used for this proof need not be computable at a stopping node.

### FI1. Experiment and two relaxations

Use the fixed or moving contacts of SC7, the independent cell model of GX1, and the same full-transcript protection and equivariant edit specifications. Keep $\gamma=1/100$, and now explicitly take
$$
 \tau=\delta_*-\gamma,\qquad
 (p,q)=(a+\xi,b+\xi),\qquad
 D_{\rm dec}\le e_*-\gamma,\qquad 0\le\xi<.005
$$
in the common small neighborhood of SC2. Thus there is a **fixed reserve** $e_*-\gamma-q>.025$ for the deployed reader, by AR1. The two endpoint errors $D_0\le p,D_n\le q$ are still tested on the same label with no panels or pilots, with zero or all raw survivor data respectively. The new model does not use the auxiliary signals to relax either endpoint requirement. FI1 alone does not cover zero deployment reserve. [ZR1–ZR5](#zr1) give the different formula through zero reserve; the simplified FI1 price would in general be false there.

* A single adaptive policy may consume at most $K$ probes along every path. One probe reads one raw survivor cell, one previously unread fresh sign of FW1, or one independent new pilot of GX1. A fresh frame is uniform, independent of all priors, marks and archive variables, common to these pilots and to the edited target. Neither frame nor calibration panel is available at encoding. The policy delivers the bank vote $B_i$ and calibration vote and then freezes them. It can commit to either vote earlier. All observations, in any order, are counted. The cost for the calibration vote is its error plus $(\beta-t)/(2d)$ times the number of panel signs bought. Require this mean at most $(1-x)/2$, and the terminal edit loss at most $1-u$ for each polarity. The edit may use the whole actual transcript. No external stopping signal carries information.
* At a local paid panel decision the policy may assign, reduce or withhold capacity. A literal $H$ test uses the truncated remaining panel problem with forced answer at its horizon as in FW1. It must be sound for the true remaining paid problem of the declared service, at reached histories almost surely. In particular a **first** sign is not bought at $H<d$. Even if the local test allows other fresh probes interspersed with at most $H$ signs from scratch, a strict subpanel is independent of everything else. Replacing its outputs by independent uniforms leaves the other probes and votes simulable without buying a sign and strictly saves the first price. This argument requires the test to permit dropping the signs, without a constraint forcing purchases. It applies also to positive information prices. No claim is made against nonliteral tests supplied with full continuation witnesses.
* To avoid dependence on a particular definition of multichannel lookahead, the theorem **sandwiches** two classes. For the lower bound waive all stopping and equivariance constraints except no panel completion at $H<d$, and require only the pointwise disk upper bound, the stated observations, targets and budgets. For the upper bound the bank and pilot part finishes first and a sound FW2 test with the matched nats prices runs on the actual assigned panel capacity; this is enough even with exact Bayes and certificate requirements on the calibration vote. Thus any intermediate class allowing these constructions has the same order. Protection here freezes realized responses on the previous service, not its acquisition order relative to an external clock.

Write $r^*_{\rm free}$ for the infimum rate. On SC7 put $L=K-d$ and define
$$
 \mathcal F_n^\delta(K,H)=
 \begin{cases}
 f_n(L)+\delta\,\Delta(L),&K,H\ge d,\\
 +\infty,&\text{otherwise}.
 \end{cases}
$$
The feasibility criterion is still SC7. With the same uniformity and realization qualifications as SC7a we have
$$
 \boxed{\begin{aligned}
  r^*_{\rm free}(\lambda)-r_{\rm pair}-R_c
  \ \asymp\ &
  \vartheta+f_n(K)+(z-\lambda)_+^2+(a_K^2-z^2)_+\\
  &+\min\{\delta,\mathcal F_n^\delta(K,H)\}.
 \end{aligned}}\tag{FI1}
$$
The same $L$ appears **twice**, not split between bank and pilots. In particular it is not legitimate in this model to optimize two independent hard subcaps and assume their sum is necessary.

### FI2. Charging a hidden panel even when it can be used against the primary bound

Use $O$ for both whole raw banks and $M$ for the label. The encoder has just $(O,Z^n,R)$ and private independent coins. Latent truths are not additionally supplied through the tapes. The auxiliary posterior and cost are
$$
 m=\big|E(Z_i\mid O,M,R,i)\big|,\qquad
 J_*=\frac1n\sum_i I(Z_i;O,M,R)=E\Phi(m).
$$
The independently chosen side, fresh frame observations, independent coins and strict subpanels give no additional information at this auxiliary posterior. As in GX3,
$$
 r\ge J_*+r_{\rm pair}/c_s,\qquad
 r\ge J_*+r_{\rm pair}+\mathscr L^+/(2n).
 \tag{FI2}
$$
Indeed the first inequality uses $H(M|O,R)\ge nJ_*$. For the second pre-sample the independent cell simulation table before the primary entropy calculation. The raw inputs are determined by the latent banks and that table. Given $(O,R)$ the extra simulation data and latent truths have no further dependence on $(Z^n,M)$, by the encoding restriction. The same auxiliary posteriors and charge therefore apply. Only the endpoints and not the interleaved decoder have yet been used.

Let $A$ denote panel completion, $v=\Pr(A^c)$ and $P$ the number of pilots actually consumed. Given the raw banks, label, question and public and reader coins, the first $d-1$ distinct panel replies in their queried order can be generated by fresh fair coins, independent even of the whole pilot stream. The last reply, if bought, supplies a noisy product of correlation $\beta$ with $Z_i$. This representation follows successively from FW1, including when the queried order depends on earlier outcomes. Thus the event $A$ does not use the informative product itself. At a terminal history give the two whole raw banks to the predictor as well. Its sign bias magnitude $b'$ is $m$ on $A^c$ and on $A$ has FW2's two posterior values in absolute value. Conditional on this enlarged history, the frame posterior uses just the consumed pilots and the sign posterior just the observed panel with the auxiliary prior. In fact the likelihood of a fixed realized path factors into the observed pilot likelihood and the observed panel likelihood times a data-determined path indicator; no unobserved reply is conditioned on. This applies to adaptive $P$ and also when votes have been committed earlier.


For the two events define *upper* reliability and squared sign gain by
$$
 (a',g')=
 \begin{cases}
 (m,m^2),&A^c,\\
 (t+(m-\beta)_+,g_1(m)),&A .
 \end{cases}
$$
Their expectations bound from above the actual paid reliability and $E(b')^2$ respectively, with equality for the latter. Indeed the informative product yields mean absolute bias $\max(m,\beta)$ and the full price deducts $\beta-t$; we discard any partial price on $A^c$. This calculation averages over the product after the decision to complete, **not** after conditioning on the final pilot count. Denote the nonnegative target excesses by $a_+=E a'-x$, $g_+=E g'-u$ in this proof. The radial projection argument of GX1, applied now to the larger background and the actual path, gives
$$
 g_+\ \ge\ E[(b')^2(1-V_P^2)+(b'V_P-\lambda)_+^2].
$$
The signed vote $B_i$ is known on this path, not an extra unit of sign information at this background.

**The support does not need a sound reader.** In both regimes $1/20<\chi<1/5$ and $\alpha\ge\beta$ at the contacts of SC1 and SC6, by GX4's formula (at the fixed contact use $\Phi'(4/5)=\ln3$ and the enclosure in SC5). For every $m\in[0,1]$,
$$
 \Phi(m)-R_c-\alpha(a'-x)-\chi(g'-u)
 \ \ge\ \tfrac1{32}(m-z1_{A^c})^2 .
 \tag{FI2a}
$$
For a stop the stronger coefficient $3/10$ follows from curvature. For a read at $m\le\beta$ use $g_1(m)-\beta^2\le m^2$, the contact at zero and $\Phi(m)\ge m^2/2$. For $m\ge\beta$ the read reliability is $m-(\beta-t)$ and $g_1(m)-m^2\le\beta^2$. Relative to the stop slack one therefore gains at least $\alpha(\beta-t)-\chi\beta^2\ge2\beta^2/15$. Apply $m^2\le2(m-z)^2+2z^2$. This proves FI2a outside the nominal sound menu as well.

Putting $s=r-r_{\rm pair}-R_c$, $E_2=E(m-z1_{A^c})^2$, we have
$$
 s\ge J_*-R_c+\mathscr L^+/(2n)\ge
 E_2/32+\alpha a_++\chi g_++\mathscr L^+/(2n).
 \tag{FI2b}
$$
The first part of FI2 yields $s\gtrsim\vartheta$ as in SC2. Revealing **all** panel replies as well as all $K$ pilots yields a sign bias independent of the pilots with second moment $E g_1(m)\le\beta^2+2J_*$. Using this bias in SC7's Jensen argument gives $s\ge(a_K^2-z^2)/2$ even here. Using the actual selected sign bias as though independent of the pilots would not justify this step.

An additional consequence is near-uniqueness of the amount of panel service. Let $D_z=(z-t)^2+\beta^2-t^2\ge\beta^2$. Expanding the two excesses gives the identity
$$
 D_z(v-w)=2z a_+-g_++E[1_{A^c}(m-z)^2+1_A(g_1(m)-\beta^2)]
                     -2z E[1_A(m-\beta)_+].
$$
The square-bracket expectation lies between zero and $E_2$. Use $(m-\beta)_+\le m^2/(4\beta)$, $\alpha\ge\beta$, $\chi>1/20$ and FI2b to obtain
$$
 |v-w|\le42s/\beta^2,\qquad E m\le zv+\sqrt{32s}.
 \tag{FI2c}
$$
The bound is independent of the amount of information in the pilot record or of how it is used to decide whether to read.

**A simulator for the bank and a cost for the frame.** In the original trajectory replace the panel by an independent uniform word. Conditional on $(O,M,R,i)$ and even on the latent primary truths and simulation table, this changes the entire panel law in total variation by $\beta m/2$ by FW1. Thus for bank error the replacement costs at most $\beta E m/2$, despite arbitrary reuse of information on the path. Simulate the fake panel, pilots and all fresh marks by independent coins. Each raw survivor probe now costs just one opposite-word probe using the simulation table. The untruncated reader costs at most $K$ bank probes. If $\beta\le.01$ the replacement costs at most $.005$, so AR1K at gap $\gamma/4$ gives $s\gtrsim f_n(K)$ (use a dummy read at zero and the whole survivor above $n$). For $\beta>.01$ and $s\ge10^{-5}\beta^2$ this order is automatic since $f_n(K)\le1$. In this large-$s$ regime for **either** range of $\beta$, the radius term and the minimum in FI1 are $O(\beta^2)$, which finishes the lower bound there.

Suppose then $s<10^{-5}\beta^2$. FI2c gives $.00055<v<.0014$ and $\beta E m/2<.0036$. In particular $K,H\ge d$. Truncate the actual tree when it would exceed $L=K-d$ bank probes and use a fair guess. This costs at most $v/2$, because such paths cannot complete. Now replace its panel by the independent word. The sum of the two costs is below $3\gamma/4$. This proves by AR1K at the **same background** that
$$
 s\gtrsim f_n(L).
$$
Also $s\gtrsim(z-\lambda)_+^2$ by restricting FI2b to noncompletion, where $b'=m$, using SC3a's monotonicity inequality and $v>.00055$ as in SC4.

Generate the pilot stream in advance. On $A$ at most $L$ pilots were taken, and $A$ is determined by the first $L$ potential pilots and the nonpilot data: requesting pilot $L+1$ would already preclude completion. Providing all $L$ on $A$ can only lower the weighted frame variance. Precisely, condition on the nonpilot primitives independent of the entire frame experiment, including the full panel word and the reader coins, but not the latent frame or a target containing it. On $\{A,P=p_0\}$ for $p_0\le L$ the event is determined by these variables and the first $p_0$ pilot observations. Conditional expectation of $1-V_L^2$ given this prefix is at most $1-V_{p_0}^2$, by Jensen for the posterior mean; $b'$ on $A$ depends only on the nonpilot data. Summing and then averaging over the informative product, which $A$ does not use, gives
$$
 g_+\ge E[1_A (b')^2(1-V_L^2)]
      =E[1_A g_1(m)(1-V_L^2)]\ge\beta^2 E[1_A(1-V_L^2)].
$$
One must still not treat $A$ as independent of $V_L$. Instead $m$ **is** independent of it and
$$
 \Pr(m>t)\le v+32s/t^2<.01,\qquad
 \Pr(A^c,m\le t)\le32s/(z-t)^2\le72s/\beta^2 .
$$
Consequently $s\ge\chi\beta^2[.99\Delta(L)-72s/\beta^2]$, giving $s\gtrsim\delta\Delta(L)$ since $\Phi(\beta)\asymp\beta^2$ uniformly here. Together these inequalities prove the lower bound in FI1. They show why selecting only easy frames for a short pilot count cannot erase the charge at the **entire** remaining budget. $\square$


### FI3. An early release rule with the risk of the full pilot order

For every $L\ge8$ integer there is an equivariant pilot rule with either $P_0=\lceil3L/4\rceil$ or $L$ pilots, depending only on the first $P_0$ replies, satisfying
$$
 \Pr(P=L)<.003,\qquad E(1-V_P^2)\le C_0\Delta(L)
 \tag{FI3}
$$
for an absolute $C_0\ge1$ uniform over $\Gamma$ and the groups in GX1. On $U(1)$ always use $P_0$ by GX2. On $C_M$ set $u_M=\sin(\pi/M)$, $x_L=L\Gamma u_M^2$. For $x_L\le128$ use $P_0$ as well: GX2a gives a bounded ratio when both energies lie below one, and on $1\le x_L\le128$ both bounds are comparable to $u_M^2$ up to absolute constants.

For $x_L>128$, put $s_0=P_0\Gamma$. Normalize the first sum as in GX1 and release at $P_0$ if it is within $u_M\sqrt{s_0}/4$ of some $\sqrt{s_0}\,g_0$, $g_0\in C_M$. Otherwise spend all $L$ pilots. A failure to release requires complex noise of magnitude greater than this threshold, of probability at most $e^{-3x_L/64}<.003$. On release the posterior likelihood of another root at distance $2v_j=2\sin(j\pi/M)$ from $g_0$, relative to $g_0$, is at most
$$
 \exp\{-4s_0v_j^2+s_0u_M v_j\}\le e^{-3s_0v_j^2}.
$$
Bounding posterior variance by the squared-error risk of $g_0$ gives
$$
 1-V_{P_0}^2\le 8\sum_{j=1}^{\lfloor M/2\rfloor}v_j^2e^{-3s_0v_j^2}
 \lesssim u_M^2 e^{-2x_L}\lesssim\Delta(L).
$$
Indeed the first term has exponent at most $-9x_L/4$, and for $j\ge2$ use $2j u_M/\pi\le v_j\le j u_M$ and $9j^2/\pi^2>2$ with a summable Gaussian tail. The nonrelease contribution is bounded by $E(1-V_L^2)=\Delta(L)$ since the hypothetical complete record always exists. This proves FI3. The rule tests only the observed sum, never the unknown true noise. Its output is the posterior, not a hard nearest-root declaration.

### FI4. Matching construction for free interleaving

Use SC7's exact scheme when the required additional rate is bounded below by a large enough fixed positive constant; in particular when $\vartheta+f_n(K)$ is not small. Fix a sufficiently small absolute $c_0>0$ with $C_0 c_0\le1/64$. If $\lambda<\beta$ or $\mathcal F_n^\delta>c_0\delta$, the radius or the minimum term in FI1 is at least a fixed multiple of $\beta^2$. Then $a_K^2\le z^2+(a_K^2-z^2)_+$ is absorbed and the no-panel construction of SC7 proves the upper bound. This includes $H<d$ and $K<d$.

Otherwise $K,H\ge d$, $\lambda\ge\beta$ and $f_n(L)\le c_0\delta$, so $n,L$ are large by reducing $c_0$. Start with FI3 using the $L$ slots. If released, the reader has $\lfloor L/4\rfloor$ probes for an ordinary bank construction at $(p,q)$ as in GX3a. If not released, use a fair bank guess. The same label without reference to these pilot outcomes still attains both endpoints; the deployed error is at most $q+.003/2<e_*-\gamma$ by independence. The cost above $r_{\rm pair}$ is $O(\vartheta+f_n(L))$. This is the step which spends the positive **deployment** reserve, not the archive slack.

Set $\bar\Delta=E(1-V_P^2)\le C_0\Delta(L)\le1/64$. Use the SC6 contact with stop biases at least $z$ on a fraction rounded up from
$$
 w'=w+\frac{z^2\bar\Delta+(z-\lambda)_+^2}{z^2-\beta^2}
       \le w+5/28.
$$
The other positions are unencoded calibration signs with read bias zero. All $d$ panel slots have been reserved and the FW2 paid predictions and log certificates agree on the **actual** context: the bank code and pilot selection are independent of the calibration word and of the phase of its sign product. At the design biases $z,\beta$ the increase in mean squared loss from clipping and frame uncertainty is at most $z^2\bar\Delta+(z-\lambda)_+^2$ by GX1; larger biases only help. The vote factor $B_i$ is known and cancels from squared error even on a nonrelease. Thus the new weight suffices. As before the shell cost above $R_c$ is
$$
 O\big(\delta\Delta(L)+(z-\lambda)_+^2+\ln(e n)/n\big).
$$
The posterior phasor and disk projection are equivariant, the frozen branch is unchanged under revision, and every path fits. SC7's full-information converse and exact code give feasibility in both directions for this protocol as well. This completes FI1. $\square$

### FI5. A strict scheduling separation

Let $G=C_2$, let the raw bank cells be clean, $H\ge d\ge2$ with $d$ fixed, $n=L=K-d\to\infty$, $\Gamma=(\ln L)/L$, $\lambda=1$ and use the fixed contact. Keep FI1's same endpoints and deployment target in the two protocols. Put $r_0=r_{\rm pair}+R_c$. Then
$$
 r^*_{\rm free}-r_0\asymp\frac{\ln L}{L},\qquad
 r^*_{\rm pool}-r_0\asymp\frac{(\ln L)^2}{L\ln\ln L}.
 \tag{FI5}
$$
Indeed $\Delta(L)\asymp1/(L\sqrt{\ln L})$ by GX2a, so FI1 gives the first claim. SC4 applies to the ordered experiment. Try $j=\lfloor L\ln\ln L/\ln L\rfloor$ in its minimum. The primary term has the second displayed order; the frame term is $O(\sqrt{\ln L}/L)$. Conversely, up to $j\le3L\ln\ln L/\ln L$ the primary term alone suffices by monotonicity. Above this cutoff the frame term is at least a constant times $(\ln L)^{5/2}/L$ by monotonicity and GX2a at the cutoff (rounding changes the exponent by $o(1)$). This proves the separation. It is an excess-rate comparison at the **same path cap**, not an unbounded ratio of total label rates or an exponent gain at every fixed pilot SNR. In this construction even the winning schedule never has to show a calibration sign to the primary reader. It suffices for the early pilot statistic to influence how many bank probes are taken.
