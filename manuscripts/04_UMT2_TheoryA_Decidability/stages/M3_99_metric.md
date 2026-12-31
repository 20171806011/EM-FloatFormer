## 21. One price versus two, even for ordinary reconstruction metrics

Unlike §12, here **all** wrong answers cost money. Each question asks for a reconstruction of the same input; only the metric used to grade errors can change. We keep the entire sequence of aligned information rates.

**Theorem Metr.** Fix rational prices and budget
\[
             0<L<D<H\le1,\qquad H\le 2L .
\]
Let the answer alphabet equal the input alphabet. Require for each question a symmetric loss matrix, zero exactly on its diagonal and with all off-diagonal entries in $\{L,H\}$. These are metrics. Allow the alphabet and question list to grow.

* With just one common positive price, every question has the **same** Hamming loss, so the full curve is decidable and additive.
* With the two fixed prices above, all six exact comparison classifications of §7.1 hold. So do the impossibility of uniform approximation at any preassigned finite absolute error, the fixed-margin promise result with input cut, the c.e. degrees of individual rates, the strict-advantage results for any fixed visibility block, and the four recognition classifications of §20. One may require that **both** prices occur in every question. The premises of the preceding results are unchanged; the ordinary strict and finite-attainment lower bounds remain independent of the outside game theorem.

In particular, at **each** rational interior budget the two prices can be chosen arbitrarily close to that budget, then fixed for the entire reduction. All questions have the same unique correct answer on each input. The distinction has nothing to do with a special refusal option, missing graph edges, or determining whether a response can be correct. The number of **actions** now grows; this does not give hardness for two or three actions. An additional distinction outside that ordering is proved below.

### 21.1 The metric extension

Start with a normalized table $\rho$ on $X,Q,A$ with row minima zero. It need not yet be binary. Write $m=|X|$ and work in units of $H-L$. Set
\[
    P=L/(H-L),\qquad d=(D-L)/(H-L),\qquad D/(H-L)=P+d.
\]
Here $P\ge1$, $0<d<1$. Choose a positive integer $S\ge(\log m)/d$, for example using the bit length of $m$. Take $N\ge2$ so that
\[
          N^{-1}+(1-N^{-1})2^{-S(P+1)}\le 2^{-SP}.
          \tag{21.1}
\]
The integer $2^{\lceil S(P+1)\rceil}$ suffices since $2^S-1\ge1$.

Use the disjoint union
\[
            X^+=(X\times[N])\ \sqcup\ Y,\qquad |Y|\ge|A|+1 .
\]
Call the first letters live and the second auxiliary. Fix a surjection $\pi:Y\to A$. Each question is an old question and **every answer is a letter of $X^+$**. Put zero on the diagonal. Use the following raw distances on distinct letters in either order:
\[
 \begin{array}{c|c}
 \text{pair}&\text{distance at }q\\\hline
 \text{two live letters}&P+1\\
 \text{two auxiliary letters}&P\\
 (x,u)\text{ and }y\in Y&P+\rho(x,q,\pi y).
 \end{array} \tag{21.2}
\]
Multiply by $H-L$ for the requested units. All off-diagonal entries lie in $[L,H]$, and both endpoints occur. The triangle inequality follows from $H\le2L$ on triples of distinct letters. The only question-dependent rectangle, up to the transpose, is the old table with repetitions and an affine change of scale. No query consistency or promised relation between an input and a question is assumed.

**Claim.** Write $V^+_b$ for the exponential game in **raw units**. Then for every $b\ge1$
\[
    V^+_b(s)\ \ge\ 2^{-sbP}V_b(s)\quad (s\ge0),
    \qquad
    V^+_b(s)=2^{-sbP}V_b(s)\quad (0\le s\le S).
    \tag{21.3}
\]
Consequently $R_b^+(D)=R_b(d)$ in the respective normalized units. In fact this holds simultaneously for all budgets $D'=L+(H-L)d'$ for which $0<d'\le1$ and $S d'\ge\log m$. Neither a code on a prescribed length nor its number of labels is being asserted equal.

For the first inequality project each live input to $x$ and the other inputs to any fixed old letter. Use representatives in $Y$ for every old answer. Pointwise the extra cost is at most $P$, also on an auxiliary input. For any prior on the new words the old push-forward prior therefore gives the moment lower bound by maximizing over old strategies. Then minimize over new priors.

Conversely take an old minimizing prior at slope $s$ on $X^b$, lift it to live letters only, and add independent uniform tags. Project **any** joint decoder back to an old joint decoder as follows. At coordinate $i$ and question string $q^b$, an auxiliary answer $y$ projects to $\pi y$. A live guess $(x_0,u_0)$ projects to an old zero-loss answer at $(x_0,q_i)$, chosen without knowing the true input. This is one projected decoder for all old words.

Fix an old word and a question string, and write $\delta_z(u)$ for the raw loss of answer $z$ on the current tagged letter **minus $P$ and minus the cost of the projected answer**. For an auxiliary answer the difference is zero. For a live guess with $x_0\ne x$ the difference is nonnegative, since the old loss is at most one. For $x_0=x$ the difference is $-P$ on a tag hit and $1$ otherwise. Thus (21.1) gives $E_u 2^{-S\delta_z(u)}\le1$. Concavity of the power $s/S$ gives the same inequality for $0<s\le S$. For every randomized answer law $\lambda$,
\[
        E_u 2^{-s\sum_z\lambda_z\delta_z(u)}
          \le \sum_z\lambda_z E_u2^{-s\delta_z(u)}\le1.
          \tag{21.4}
\]
This Jensen step is on the **differences**. A bound on the moment of a randomly sampled old loss would not in general give the moment of its mean in the needed direction.

For each old word choose a string maximizing the projected decoder's **expected** total loss $l(x^b)$. It does not depend on the tags. The new decoder may use the entire chosen question string, but its marginal answer laws for that string are fixed. Its worst expected loss $l^+$ on each tagged word is at least the loss for this string. Multiplying (21.4) over the independent tags gives
\[
       E_{u^b} 2^{-s l^+(x^b,u^b)}
                \le 2^{-sbP}2^{-s l(x^b)} .
\]
This requires no independence of the answers. Average under the old minimizing prior and maximize over the new decoders. This proves the reverse inequality in (21.3), including slope zero trivially. By (8.1) the new objective at every slope is at most the old one after subtracting the respective budgets, and an old maximizing slope lies in the equality interval. This proves the claim.

For the two-price theorem first use §19 at budget $d$ to make the original table binary. Then (21.2) has precisely the stipulated entries. Apply (8.2) and the preceding classifications. In the one-price control, at price $p$, put $\delta=D/p$. For alphabet size $M\ge2$ the rate is zero for $\delta\ge1-1/M$ and otherwise
$\log M-h_2(\delta)-\delta\log(M-1)$. Indeed the uniform prior and uniform mixture of guesses give the one-letter value $(1+(M-1)2^{-sp})/M$ and ordinary differentiation gives this formula. At $M=1$ there is nothing to store. Replacing all positive entries in (21.2) by $H$ therefore gives a decidable control **on the very same zero pattern**.

**Boundary on the budget axis for a fixed price set.** If $D\ge H$ no memory is required. If $0\le D<L$ and the threshold $r>0$ **also** is fixed, then the six cut predicates for the two fixed prices are decidable in the nonuniform sense. Indeed with $\delta=D/L<1$ the one-price lower bound just proved gives
\[
              R_J\ge (1-\delta)\log |X^+|-1.
\]
For the zero branch of that formula use $1-\delta\le1/|X^+|$. Hence above the computable size cutoff $2^{(r+1)/(1-\delta)}$ the answer is forced. Below it only finitely many different questions are possible at the two given prices. Remove duplicates and order the questions canonically, an operation preserving $g$. A finite Boolean table of answers exists, so a decider exists. This does **not** give an effective generator of those Boolean tables in $r,L,H,D$, or settle arbitrary supplied thresholds below the low price. At the borderline $D=L$ neither this argument nor (21.3) supplies the full two-price classification. This qualification concerns fixing the **price pair** before varying $D$; it does not leave out any interior $D$ in the theorem allowing the pair to be chosen around it.

### 21.2 The exact bandwidth criterion for these metrics

Fix a rational $0<D<1$. Use alphabet size $2^t$, $t\ge1$, and any specified total computable rational $0<\eta(t)\le\min(D,1-D)/2$. Consider all the metrics in Theorem Metr with the two prices **prescribed** to be $D-\eta(t)/2,\ D+\eta(t)/2$. Allow any finite question list.

Some fixed finite absolute error is attainable uniformly **if and only if**
$\sup_t t\eta(t)<\infty$. In the unbounded case all the negative and completeness results of Theorem Metr persist, including at fixed positive cuts. In the bounded case the estimate does not assert exact decidability. In either case this is a statement for each specified function, not a decision procedure for an index of that function.

In fact one can always send exactly a fraction $\eta(t)/(2D+\eta(t))$ of the word (round up), with arbitrary guesses on the rest. This bounds the rate by $t\eta(t)/(2D+\eta(t))$. For the converse use a binary old table at $d=1/2$ and choose $S$ as above. Search over $t$ with $P=D/\eta(t)-1/2$ and $N=2^{\lceil S(P+1)\rceil}$ until
\[
                     mN+|A|+1\le 2^t .
\]
The search terminates: $\log(mN+|A|+1)\le\log(m+|A|+1)+S D/\eta(t)+S/2+1$, so the inequality follows for a sufficiently large product $t\eta(t)$. Fill the remaining size by taking $|Y|=2^t-mN$. Extra auxiliary letters give no leakage by (21.4). This procedure is effective on fully expanded inputs. The sparse cyclic model of §12 is different: its ordinary questions charge only their two endpoints.

### 21.3 Arbitrarily close to an additive table, in fixed dimensions

Allow **all** rational off-diagonal prices in a fixed interval $[L,H]$ as in Theorem Metr. Omit the binary lift. The construction (21.2) now has fixed dimensions when the source does. Apply §18 or §20 at the fixed interior budget $d$. This proves the fixed-dimension exact comparison, strict-advantage and recognition lower bounds for genuine metrics. For each of these reductions the prices in (21.2) depend on the same one parameter with the same respective degree bounds, and the fixed zero pattern is always diagonal. In particular one may take the interval inside an arbitrarily small prescribed neighborhood of $D$, choosing the dimensions accordingly. These claims require unbounded rational precision; a fixed finite price set **and** fixed dimensions at fixed $D,r$ would give only finitely many instances. The metric extension need not preserve input transitivity.

There is also a sharp quantitative consequence for the actual critical scale $a$ of §20.8. For any table of such metrics and any one-letter posterior $p$,
\[
       L(1-\max p)\ \le\ g(p)\ \le\widehat g(p)
                        \ \le H(1-\max p).
\]
The lower bound uses the least possible error probability. The last upper bound follows by guessing a most probable letter and using concavity of $1-\max p$. Thus the guard leaves the original penalty unchanged even through scale $L/H$. If there is a strict advantage then $a>L/H$ by continuity.

It follows that on the full class of input tables the critical scale itself has **sharp uniform absolute-error threshold $1/2$**. A constant answer $1/2$ always achieves this error. For any prescribed error $0\le e<1/2$, choose $L,H$ rational close enough to $D$ that $L/H>2e$. Apply the metric extension directly to the fixed-dimension family of §18.7 with $N_0=1$. Then $a=0$ on nonhalting, $a>L/H$ on halting. An answer within $e$ would decide halting by comparing with $L/(2H)$. This needs no S and works for suitable fixed dimensions of the **base** metrics for each tolerance. The added guard question defining $a$ need not itself be a metric. This is not the fixed-positive-margin problem for a rate cut: the magnitude of the strict **rate** advantage here need have no computable lower bound.

### 21.4 A fully expanded nontrivial example

Use the path graph on three letters and the two edge questions of §9.1 with unit price. Take $d=2/5$ and $S=4$, which suffices since $3^5<2^8$. With $L=1/2$, $H=1$, the new budget is $D=7/10$. Now $P=1$, and $N=17$ attains equality in (21.1) since $1/17+16/(17\cdot256)=1/16$. Three auxiliary letters suffice. The two $54\times54$ metric matrices (ordered in the file as input, question, action) have exact rates
\[
                R_J=R_C=R_b/b=1-h_2(2/5)>0 .
\]
Indeed the old graph has fractional chromatic number two: the edge forces two and the path is bipartite. The certificate `metrics_54.json` contains every cell; `check_metrics.py` verifies the projections, mixed-answer inequalities, tag cutoff and padding. This small instance is a transfer check, not the source of the hardness.

### 21.5 Fixed-cutpoint versus input-cutpoint below the low price

In §21.1, fixing $(L,H,D)$ with $0\le D<L$ and **also** fixing $r>0$ makes the cut comparisons decidable nonuniformly by alphabet truncation. What happens when $(L,H,D)$ are fixed below $L$ while the rational threshold $r>0$ is part of the input $(T,r)$? Write $\mathcal{M}_{L,H}^{\mathrm{metr}}$ for the class of finite rational risk tables with equal input and answer alphabets on which every question is a symmetric matrix, zero strictly on its diagonal and taking all off-diagonal entries in $\{L,H\}$.

**Theorem (Fixed- vs. input-cutpoint separation below $L$).** Fix rational prices and budget satisfying
\[
  0 < D < L < H < 2L .
\]
Then on $\mathcal{M}_{L,H}^{\mathrm{metr}}$ (with growing alphabet size and question list):

1. **(Fixed cutpoint.)** For every fixed rational $r>0$, each of the six comparison sets $\{T\in\mathcal{M}_{L,H}^{\mathrm{metr}}:R_J(T,D)\bowtie r\}$ ($\bowtie\in\{<,\ge,\le,=,\ne,>\}$) is decidable (nonuniformly in $(r,L,H,D)$).
2. **(Input cutpoint and constant-error unapproximability, conditional on S.)** Assuming the external game theorem S (§2.1, BCV II Theorem 2.31), with $r\in\mathbb{Q}_{>0}$ supplied as part of the input $(T,r)$:
   * The strict comparison language $\{(T,r)\in\mathcal{M}_{L,H}^{\mathrm{metr}}\times\mathbb{Q}_{>0}: R_J(T,D)<r\}$ is $\Sigma^0_1$-complete, and its complement $\{R_J(T,D)\ge r\}$ is $\Pi^0_1$-complete.
   * For every prescribed constant $e>0$, there is no total algorithm computing $R_J(T,D)$ within additive error $e$ bits on all $T\in\mathcal{M}_{L,H}^{\mathrm{metr}}$, nor even a total decider separating the promise $R_J(T,D)<r-e$ from $R_J(T,D)>r+e$ on inputs $(T,r)\in\mathcal{M}_{L,H}^{\mathrm{metr}}\times\mathbb{Q}_{>0}$. Thus computing $R_J(T,D)$ to any fixed additive tolerance has exact halting-oracle degree $0'$.
3. **(Boundaries and contrasts.)**
   * At $D=0$, even the input-cutpoint problem $\{(T,r):R_J(T,0)<r\}$ is uniformly decidable: every metric with zero strictly on the diagonal has $R_J(T,0)=\log |X|$ (and general $\{0,L,H\}$ tables have $R_J(T,0)=\log t(\mathcal{F}_0)$ by §8.1).
   * If off-diagonal zeros are allowed (general $\{0,L,H\}$ non-metric tables at $0<D<L$), even the **fixed**-cutpoint comparisons are already $\Sigma^0_1$/$\Pi^0_2$-complete: replacing $H$ by $L$ in a scaled §19 binary table gives budget $D/L\in(0,1)$.
   * At the endpoint $H=2L$, the asymmetric two-scale construction below sits on the strict boundary where the §19 tag-blowup factor $(1+1/d_0)$ forces $c_M<0$; input-cutpoint hardness at $H=2L$ is therefore not claimed by this reduction. Likewise, $\Pi^0_2$-completeness of $R_J\le r$ and $R_J=r$ below $L$ is not claimed here because the present construction leaves an $O(1)$ rounding slack between its Mode 1 and Mode 2 rates rather than exact rational equality on $v=1$.

**Why uniform cloning fails.** By §21.1, every $T\in\mathcal{M}_{L,H}^{\mathrm{metr}}$ satisfies $R_J(T,D)\ge(1-D/L)\log|X|-1$. Since $R_b(T,D)/b\le s^*(H-D)$ holds whenever $s^*$ is an optimizing slope at budget $D$ (from $R_b(D)=C_b(s^*)-s^* b D$ and $C_b(s^*)\le s^* b H$), every optimizing slope satisfies $s^*\ge \big((1-D/L)\log|X|-1\big)/(H-D)\to\infty$ as $|X|\to\infty$. Consequently $2^{-s^*(H-L)}\to 0$ unconditionally: any uniform-scale tag cloning collapses the $H$-cost hits relative to the $L$-cost hits and cannot transfer a fixed binary problem.

**Proof of the Theorem.** Write $L/H=p/q$ with $\gcd(p,q)=1$, $0<p<q<2p$, raw price unit $\Delta_0=L/p=H/q$, and raw budget $d=D/\Delta_0\in(0,p)$.

*Step 1 (Upper bounds).* For $(T,r)$ with $r=a/b$ ($b>0$), $R_J(T,D)<r$ holds iff $\exists n\ge 1:\; K_T(n,D)^b < 2^{na}$, which is $\Sigma^0_1$ as in §7.1; its complement is $\Pi^0_1$. On $0'$, certified upper approximations to $R_J(T,D)$ via $K_T(n,D)$ and $0'$ cuts give $0'$-computability within any $e>0$. Fixed-$r$ decidability is §21.1.

*Step 2 (Source convexity envelope from S, §6, §7.5, §7.2, and §19).* Fix $d_0=1/10$ and choose a small rational $\eta\in(0,1/4)$ satisfying $(1-\eta)\frac{p+(q-p)d_0}{(1+(1-\eta)d_0)(q-p)}>1$, which exists strictly because $2p>q$. Put $d_{19}=(1-\eta)d_0$. Given a halting-problem instance $M$ mapped via S (§2.1) to a Boolean test with constant gap $\lambda>0$ ($v=1$ on halting, $v\le 1-\lambda$ on nonhalting), apply §7.5 at budget $d_0$ with parameter $r_0=2$ and target $r_t=1$ (in $[r_0/2,r_0]$). Fix $s_0$ sufficiently large and $h=2^{\lfloor s_0/2\rfloor}$ (still satisfying $2(h+s_0)<2^{s_0}$ and $(1-d_0)h\ge 2q_{\mathrm{src}}B_{\mathrm{src}}+s_0+7$) **before** choosing $t$ below, so that $P_0=B_{\mathrm{src}}+lk_{\mathrm{src}}+h-1$ makes the ratio $\frac{P_0-1}{s_0+\log(M_0 Z_{\mathrm{num}})+\log K_{19}}$ arbitrarily large (specifically making $\frac{P_0-1}{d_0(1+1/d_{19})\log(M_0 N_{\mathrm{buf}})}$ as close to $\frac{1-\eta}{1+(1-\eta)d_0}$ as desired, where $K_{19}$ is the raw excess denominator of $\rho_{\mathrm{src}}$). For any rational $x\in[d_0,x_1)$ where $x_1=d_0\frac{P_0}{P_0-1}$, the corresponding unscaled deficit in §6.4 is $r_t'(x)=1-\frac{P_0-1}{d_0}(x-d_0)\in(0,1]$. In §6.4–§6.5, using $c=r_t'(x)/(8D_1)$ yields $L_F(r_t')=C_F/r_t'$ for a positive computable rational $C_F$ depending only on $(M,s_0,h,d_0)$; hence on NO ($v\le 1-\lambda$), taking $c_0=\lambda^2/C_F^2\in(0,1]$ (independent of $x$ and $t$, since $(1-v)^2/C_F^2\ge c_0$):
\[
  R_1^{\rho_{\mathrm{src}}}(x)\ \ge\ R_J^{\rho_{\mathrm{src}}}(x)\ \ge\ r_t'(x)+c_0\big(r_t'(x)\big)^2\qquad\forall x\in[d_0,x_1).
\]
At $x=x_1$, the passive action of §6.1 costs $P_0$ on every input, giving $R_1^{\rho_{\mathrm{src}}}(x_1)=0$. On YES ($v=1$), §6 gives $R_J^{\rho_{\mathrm{src}}}(d_0)=1$.

Now take an integer scale $t\ge 1$ (chosen large in Step 6 after $(s_0,h)$ are fixed) and form the $t$-fold parallel product $\rho_{\mathrm{src}}^{[t]}$ (§7.2), for which $R_J^{[t]}(d_0)=t$ on YES ($v=1$), $R_1^{[t]}(x)=R_t^{\rho_{\mathrm{src}}}(x)\ge t\big(r_t'(x)+c_0 r_t'(x)^2\big)$ for all $x\in[d_0,x_1)$ on NO ($v\le 1-\lambda$), and $R_1^{[t]}(x_1)=0$. Apply Theorem Y (§19) to $\rho_{\mathrm{src}}^{[t]}$ at budget $d_{19}$ (so $[d_0,x_1]\subset[d_{19},1]$ for large $h$), using §19.1's sharp balanced fiber size $L_{19}=2^{S_{19}}$ from the sharp size test (19.2a) with $S_{19}=\lceil t\log(M_0 N_{\mathrm{buf}})/d_{19}\rceil$ and excess denominator $K_{19}^{(t)}\le t K_{19}$ polynomial in $t$ (rather than §19.1's coarse quadratic choice). This produces a finite transitive binary table $\rho_0=(X_{\mathrm{bin}},Q_{\mathrm{bin}},A_{\mathrm{bin}})$ with $m_t=|X_{\mathrm{bin}}|=(M_0 N_{\mathrm{buf}})^t K_{19}^{(t)} 2^{S_{19}}$ and $L_{\mathrm{scale}}:=\log m_t=\Theta(t)$. Put $\tilde{r}_1^{\mathrm{NO}}(x)=R_1^{\rho_0}(x)/L_{\mathrm{scale}}$ and $\tilde{r}_{\mathrm{YES}}(d_0)=t/L_{\mathrm{scale}}$. Because $R_1^{\rho_0}(x)=R_1^{[t]}(x)$ on $[d_0,x_1]\subset[d_{19},1]$ and $R_1^{\rho_0}$ is convex and non-increasing on $[0,1]$, compare $\tilde{r}_1^{\mathrm{NO}}$ with the line
\[
  M_{\mathrm{lin}}(x):=\tilde{r}_{\mathrm{eff}}+\tilde{s}_{\mathrm{bit}}(d_0-x),\qquad
  \tilde{r}_{\mathrm{eff}}:=\frac{t(1+\frac{7}{16}c_0)}{L_{\mathrm{scale}}},\quad
  \tilde{s}_{\mathrm{bit}}:=\frac{t(P_0-1)}{d_0 L_{\mathrm{scale}}}\Big(1+\frac{c_0}{2}\Big).
\]
At $x\in[d_0,x_1]$, substituting $r_t'(x)=1-\frac{P_0-1}{d_0}(x-d_0)\in[0,1]$ yields the exact square
\[
  \tilde{r}_1^{\mathrm{NO}}(x)-M_{\mathrm{lin}}(x)\ \ge\ \frac{t c_0}{L_{\mathrm{scale}}}\Big(r_t'(x)^2-\tfrac{1}{2}r_t'(x)+\tfrac{1}{16}\Big)
  =\frac{t c_0}{L_{\mathrm{scale}}}\big(r_t'(x)-\tfrac{1}{4}\big)^2\ \ge\ 0.
\]
For $x_*\in[0,d_0)$, notice $\tilde{r}_1^{\mathrm{NO}}(d_0)\ge M_{\mathrm{lin}}(d_0)+\frac{9}{16}\frac{t c_0}{L_{\mathrm{scale}}}$, $\tilde{r}_1^{\mathrm{NO}}(x_1)=0$, and $M_{\mathrm{lin}}(x_1)=-\frac{1}{16}\frac{t c_0}{L_{\mathrm{scale}}}$. If $\tilde{r}_1^{\mathrm{NO}}(x_*)<M_{\mathrm{lin}}(x_*)$ held, convexity across $x_*<d_0<x_1$ would force $\tilde{r}_1^{\mathrm{NO}}(d_0)<M_{\mathrm{lin}}(d_0)-\frac{d_0-x_*}{x_1-x_*}M_{\mathrm{lin}}(x_1)<M_{\mathrm{lin}}(d_0)+\frac{1}{16}\frac{t c_0}{L_{\mathrm{scale}}}$, contradiction. Since $\tilde{r}_1^{\mathrm{NO}}\ge 0$ everywhere and $M_{\mathrm{lin}}(x)<0$ for $x>x_1$, it follows that on NO:
\[
  \tilde{r}_1^{\mathrm{NO}}(\tilde{g})\ \ge\ \max\!\Big(0,\; \tilde{r}_{\mathrm{eff}}+\tilde{s}_{\mathrm{bit}}(d_0-\tilde{g})\Big)
  \qquad\text{for all }\tilde{g}\in[0,1].
  \tag{21.5}
\]

*Step 3 (Asymmetric two-scale metric embedding).* Put
\[
  S^*:=\frac{\tilde{s}_{\mathrm{bit}}}{q-p},\qquad
  c_M:=S^*\big(p+(q-p)d_0\big)-(1-\tilde{r}_{\mathrm{eff}}).
\]
By Step 2, with $(s_0,h)$ fixed large first (fixing $c_0>0$ and making $\frac{P_0-1}{d_0(1+1/d_{19})\log(M_0 N_{\mathrm{buf}})}$ arbitrarily close to $\frac{1-\eta}{1+(1-\eta)d_0}$ and $\frac{1+c_0}{(1+1/d_{19})\log(M_0 N_{\mathrm{buf}})}$ arbitrarily small), as $t\to\infty$ the sharp size choice (19.2a) gives $L_{\mathrm{scale}}/t\to(1+\frac{1}{d_{19}})\log(M_0 N_{\mathrm{buf}})$ (since $\log(t K_{19})/t\to 0$), so $\tilde{s}_{\mathrm{bit}}$ approaches $\frac{P_0-1}{d_0(1+1/d_{19})\log(M_0 N_{\mathrm{buf}})}(1+\frac{c_0}{2})\approx\frac{1-\eta}{1+(1-\eta)d_0}(1+\frac{c_0}{2})$ and $\tilde{r}_{\mathrm{eff}}$ approaches $\frac{1+\frac{7}{16}c_0}{(1+1/d_{19})\log(M_0 N_{\mathrm{buf}})}\ll 1$; our choice of $\eta$ and $d_0=1/10<1/2$ therefore guarantees both $c_M>0$ and $S^*\frac{p+q}{2}-(c_M+1)=\tilde{s}_{\mathrm{bit}}(\frac{1}{2}-d_0)-\tilde{r}_{\mathrm{eff}}>0$ for all sufficiently large $t$. Pick a fixed positive rational $c_K<\frac{1}{2}\big(S^*\frac{p+q}{2}-c_M-1\big)$, and set integers $K=\lceil 2^{c_K L_{\mathrm{scale}}}\rceil$ and $M_1=\lceil 2^{c_M L_{\mathrm{scale}}}\rceil$.

Define the metric table $T^+$ over $X^+$ with questions $Q_{\mathrm{bin}}$ by
\[
  X^+=\underbrace{\big(X_{\mathrm{bin}}\times[K]\times[M_1]\big)}_{\mathcal{L}_{\mathrm{live}}}\ \sqcup\ \underbrace{\big(A_{\mathrm{bin}}\times[K]\big)}_{Y_{\mathrm{aux}}}.
  \tag{21.6}
\]
Put distance $0$ on the diagonal; on distinct letters at question $q\in Q_{\mathrm{bin}}$, assign raw distance (multiplied by $\Delta_0$ for normalized units): $q$ between two distinct live letters; $p$ between two distinct auxiliary letters; and between live $(x,u,v)$ and auxiliary $(a,u')$, distance $p$ if $u=u'$ and $\rho_0(x,q,a)=0$, else $q$. All off-diagonal entries lie in $\{p,q\}$; because $q<2p$, every triple of distinct letters automatically satisfies the triangle inequality. Let $N_{\mathrm{live}}=m_t K M_1$. Since $|A_{\mathrm{src}}|<|X_{\mathrm{src}}|$ in §6.1, $|A_{\mathrm{bin}}|<m_t$ and $\log|X^+|\le\log N_{\mathrm{live}}+1\le(c_K+c_M+1)L_{\mathrm{scale}}+3$.

*Step 4 (YES-side achievability).* Mode 1 transmits every letter of $X^+$ at zero loss using $\log|X^+|\le(c_K+c_M+1)L_{\mathrm{scale}}+3$ bits. For Mode 2 on blocklength $b$, take a feasible family $\mathcal{B}_0\subseteq X_{\mathrm{bin}}^b$ for $\rho_0$ at budget $d_0$ with rate $\frac{1}{b}\log(m_t^b/|\mathcal{B}_0|)\to R_J^{\rho_0}(d_0)=t$. Map every $w\in X^+$ to $\hat{w}=(\hat{x}(w),\hat{u}(w))\in X_{\mathrm{bin}}\times[K]$ by projecting live $(x,u,v)\mapsto(x,u)$ and auxiliary $(a,u)\mapsto(x_{\mathrm{fixed}},u)$ for one fixed $x_{\mathrm{fixed}}\in X_{\mathrm{bin}}$. A Mode 2 label specifies $u^b\in[K]^b$ and a translate of $\mathcal{B}_0$ containing $\hat{x}^b$ (covering all of $(X^+)^b$ by transitivity of $\rho_0$ without any live/auxiliary flag bit, at rate $\log K+t+o_b(1)\le (c_K+\tilde{r}_{\mathrm{YES}}(d_0))L_{\mathrm{scale}}+1+o_b(1)$). Given $(u^b,q^b)$, the Mode 2 decoder evaluates the $\rho_0$-decoder $(a_1,\dots,a_b)$ for $\hat{x}^b$ and outputs the auxiliary letters $((a_1,u_1),\dots,(a_b,u_b))$. On any posterior $\mu\in\Delta(\mathcal{B}_{\mathrm{Mode2}})$ with marginal live probability $\theta_i$, conditional live marginal $\tilde{\mu}_i$ on $X_{\mathrm{bin}}$, and $\hat{\mu}_i=\theta_i\tilde{\mu}_i+(1-\theta_i)\delta_{x_{\mathrm{fixed}}}$, auxiliary inputs cost at most $p\le p+(q-p)\rho_0(x_{\mathrm{fixed}},q_i,a)$, so $g_{T^+}(\mu_i)\le p+(q-p)g_{\rho_0}(\hat{\mu}_i)$. Summing over $i\in[b]$ via (1.2) on $\mathcal{B}_0$ gives raw cost at most $b(p+(q-p)d_0)$. Time-sharing Mode 1 ($\alpha$) and Mode 2 ($1-\alpha=\frac{d}{p+(q-p)d_0}\in(0,1)$) proves
\[
  \frac{1}{L_{\mathrm{scale}}}R_J^{\mathrm{YES}}(T^+,D)\ \le\ (c_K+c_M+1)-d\cdot\frac{c_M+1-\tilde{r}_{\mathrm{YES}}(d_0)}{p+(q-p)d_0}+\frac{3}{L_{\mathrm{scale}}}.
  \tag{21.7}
\]

*Step 5 (NO-side 1-letter Gibbs + entropy converse).* Fix any $b\ge 1$ and evaluate $V_b(T^+,s^*)$ on the uniform live product prior $\pi_0=U_{\mathcal{L}_{\mathrm{live}}}^b$ at raw slope $s^*=S^* L_{\mathrm{scale}}$. For every feasible $b$-letter upper vector $l$, Gibbs duality at $\pi_0$, the operational characterization (1.3) restricted to $\mu\in\Delta(\mathcal{L}_{\mathrm{live}}^b)$, and entropy subadditivity $H(\mu)\le\sum_{i=1}^b H(\mu_i)$ (with no independence assumptions and no conditioning on $Q_{\mathrm{bin}}^b$) give
\[
  \frac{1}{b}C_b(s^*)\ \ge\ \log N_{\mathrm{live}}+\frac{1}{b}\min_{\mu\in\Delta(\mathcal{L}_{\mathrm{live}}^b)}\!\big(s^* E_\mu l-H(\mu)\big)
  \ \ge\ \log N_{\mathrm{live}}+\min_{\nu\in\Delta(\mathcal{L}_{\mathrm{live}})}\!\big(s^* g_{T^+}(\nu)-H(\nu)\big),
\]
so (8.2) yields
\[
  \frac{1}{b}R_b^{\mathrm{NO}}(T^+,D)\ \ge\ \log N_{\mathrm{live}}+\min_{\nu\in\Delta(\mathcal{L}_{\mathrm{live}})}\!\big(s^* g_{T^+}(\nu)-H(\nu)\big)-s^* d.
  \tag{21.8}
\]
Fix any $\nu\in\Delta(\mathcal{L}_{\mathrm{live}})$ with $U$-marginal $p_u=\sum_{x,v}\nu(x,u,v)$, cluster peak $b_U=\max_u p_u=p_{u_0}$, overall peak $a_{\max}=\max_{x,u,v}\nu(x,u,v)$, and conditional law $\nu(\cdot\mid u_0)$ on $X_{\mathrm{bin}}\times[M_1]$ with peak $a_0=\max_{x,v}\nu(x,v\mid u_0)$. Since $\log K\ge c_K L_{\mathrm{scale}}$ and $\log M_1\ge c_M L_{\mathrm{scale}}$ both appear with nonnegative net coefficients in $\log N_{\mathrm{live}}-H(\nu)$, replacing them by $c_K L_{\mathrm{scale}},c_M L_{\mathrm{scale}}$ only lowers the bound.

*Case A ($b_U\le 1/2$).* Every live answer costs at least $q(1-a_{\max})$ and every auxiliary answer costs at least $q-b_U(q-p)\ge\frac{p+q}{2}$. Grouping into the peak atom vs. the rest gives $H(\nu)\le 1+(1-a_{\max})\log N_{\mathrm{live}}$. Retaining $\log N_{\mathrm{live}}\ge (c_K+c_M+1)L_{\mathrm{scale}}$ explicitly against the ceiling slacks $\log K-c_K L_{\mathrm{scale}}\ge 0$ and $\log M_1-c_M L_{\mathrm{scale}}\ge 0$, using $S^* q>S^*\frac{p+q}{2}>c_K+c_M+1$ yields
\[
  \log N_{\mathrm{live}}+s^* g_{T^+}(\nu)-H(\nu)
  \ \ge\ a_{\max}\log N_{\mathrm{live}}+s^* g_{T^+}(\nu)-1
  \ \ge\ (c_K+c_M+1)L_{\mathrm{scale}}-1.
\]

*Case B ($b_U>1/2$).* Every $u'\ne u_0$ has $p_{u'}\le 1-b_U$. Let $a_{\mathrm{out}}\in[0,1-b_U]$ be the largest single-atom mass outside $u_0$, so $a_{\max}=\max(a_0 b_U,a_{\mathrm{out}})$. Since $q(1-a_{\max})$ and $q-(1-b_U)(q-p)$ do not depend on $q\in Q_{\mathrm{bin}}$, maximizing over $q\in Q_{\mathrm{bin}}$ commutes inside the minimum:
\[
  g_{T^+}(\nu)\ \ge\ \min\!\Big\{q(1-a_0 b_U),\;q(1-a_{\mathrm{out}}),\;q-(1-b_U)(q-p),\;q-b_U(q-p)(1-\tilde{g})\Big\},
\]
where $\tilde{g}=g_{\rho_0}(\tilde{\nu}^{u_0})\in[0,1]$ and $\tilde{\nu}^{u_0}$ is the $X_{\mathrm{bin}}$-marginal of $\nu(\cdot\mid u_0)$. For the entropy, $H(\nu)=h_2(b_U)+b_U H(X_{\mathrm{bin}},V\mid U=u_0)+(1-b_U)H(X_{\mathrm{bin}},U,V\mid U\ne u_0)$, with $h_2(b_U)\le 1$ and $(1-b_U)H(\cdot\mid U\ne u_0)\le(1-b_U)+(1-b_U-a_{\mathrm{out}})\log N_{\mathrm{live}}$. Inside $u_0$, grouping gives $H(X_{\mathrm{bin}},V\mid U=u_0)\le 1+(1-a_0)\log(m_t M_1)$, while splitting $V$ by $a_x=\max_v P(v\mid x,u_0)$ (so $\sum_x P(x\mid u_0)a_x\ge a_0$) and applying transitivity of $\rho_0$ to $X_{\mathrm{bin}}\mid u_0$ gives $H(X_{\mathrm{bin}},V\mid U=u_0)\le 1+(1-a_0)\log M_1+L_{\mathrm{scale}}(1-\tilde{r}_1^{\mathrm{NO}}(\tilde{g}))$. Across both bounds, $\log N_{\mathrm{live}}-H(\nu)\ge (c_K+c_M+1)L_{\mathrm{scale}}-b_U h_{u_0}L_{\mathrm{scale}}-(1-b_U-a_{\mathrm{out}})(c_K+c_M+1)L_{\mathrm{scale}}-2$ where $h_{u_0}=\min\{(1-a_0)(c_M+1),\;(1-a_0)c_M+(1-\tilde{r}_1^{\mathrm{NO}}(\tilde{g}))_+\}$ (since $\log K$ and $\log M_1$ carry nonnegative net coefficients $b_U+a_{\mathrm{out}}\ge 0$ and $b_U a_0+a_{\mathrm{out}}\ge 0$ in $\log N_{\mathrm{live}}-H(\nu)$).

Define $\Phi(b_U,a_0,a_{\mathrm{out}},\tilde{g}):=S^* g_{\mathrm{lb}}-b_U h_{u_0}-(1-b_U-a_{\mathrm{out}})(c_K+c_M+1)$.
1. Whenever $q(1-a_0 b_U)=(1-b_U)q+b_U(1-a_0)q$ achieves $g_{\mathrm{lb}}$, dropping $(1-b_U-a_{\mathrm{out}})$ to $1-b_U$ and bounding $h_{u_0}\le(1-a_0)(c_M+1)$ yields $\Phi\ge (1-b_U)(S^* q-c_K-c_M-1)+b_U(1-a_0)(S^* q-c_M-1)\ge 0$. Whenever $q(1-a_{\mathrm{out}})$ achieves $g_{\mathrm{lb}}$, since $a_{\mathrm{out}}\le 1-b_U<b_U$, replacing $b_U h_{u_0}\le b_U(c_M+1)$ and $q(1-a_{\mathrm{out}})\ge (1-a_{\mathrm{out}})q$ gives $\Phi\ge b_U(S^* q-c_M-1)+(1-b_U-a_{\mathrm{out}})(S^* q-c_K-c_M-1)\ge 0$ (even after noting $q(1-a_{\mathrm{out}})=(1-b_U-a_{\mathrm{out}})q+b_U q$).
2. Otherwise one of the two auxiliary branches achieves $g_{\mathrm{lb}}$, which is independent of $(a_0,a_{\mathrm{out}})$, so $\Phi$ is minimized at $a_0=a_{\mathrm{out}}=0$ with $h_{u_0}=c_M+(1-\tilde{r}_1^{\mathrm{NO}}(\tilde{g}))_+$. If $q-(1-b_U)(q-p)$ wins, dropping $\tilde{r}_1^{\mathrm{NO}}\ge 0$ gives an affine function of $b_U\in[1/2,1]$ whose values at $b_U=1/2$ and $b_U=1$ are $S^*\frac{p+q}{2}-(c_M+1)-\frac{1}{2}c_K>0$ and $S^* q-(c_M+1)>0$. If $q-b_U(q-p)(1-\tilde{g})=(1-b_U)q+b_U(p+(q-p)\tilde{g})$ wins, $\Phi$ splits into $(1-b_U)(S^* q-c_K-c_M-1)+b_U\big(S^*(p+(q-p)\tilde{g})-c_M-1+\tilde{r}_1^{\mathrm{NO}}(\tilde{g})\big)$. By (21.5) and the definitions of $S^*$ and $c_M$, for every $\tilde{g}\in[0,1]$:
\[
  S^*\big(p+(q-p)\tilde{g}\big)-c_M-1+\tilde{r}_1^{\mathrm{NO}}(\tilde{g})
  \ \ge\ \tilde{r}_1^{\mathrm{NO}}(\tilde{g})-\big(\tilde{r}_{\mathrm{eff}}+\tilde{s}_{\mathrm{bit}}(d_0-\tilde{g})\big)\ \ge\ 0.
\]
Hence $\Phi\ge 0$ everywhere, so $\log N_{\mathrm{live}}+s^* g_{T^+}(\nu)-H(\nu)\ge (c_K+c_M+1)L_{\mathrm{scale}}+\Phi L_{\mathrm{scale}}-2\ge (c_K+c_M+1)L_{\mathrm{scale}}-2$ for every $\nu\in\Delta(\mathcal{L}_{\mathrm{live}})$, and taking $\inf_{b\ge 1}$ in (21.8) gives
\[
  \frac{1}{L_{\mathrm{scale}}}R_J^{\mathrm{NO}}(T^+,D)\ \ge\ (c_K+c_M+1)-d\cdot S^*-\frac{2}{L_{\mathrm{scale}}}.
  \tag{21.9}
\]

*Step 6 (Gap and completion).* Comparing (21.7) and (21.9), the bit separation between NO and YES is
\[
  R_J^{\mathrm{NO}}(T^+,D)-R_J^{\mathrm{YES}}(T^+,D)
  \ \ge\ d\cdot\frac{\tilde{r}_{\mathrm{eff}}-\tilde{r}_{\mathrm{YES}}(d_0)}{p+(q-p)d_0}L_{\mathrm{scale}}-5
  \ =\ t\cdot\frac{\frac{7}{16}c_0 d}{p+(q-p)d_0}-5.
\]
Given any prescribed tolerance $e>0$, choose $t$ large enough that $\frac{7}{16}\frac{t c_0 d}{p+(q-p)d_0}-5>2e$ (all constants $c_0,d,p,q,d_0$ are computable from $(M,L,H,D)$), and let $r$ be the rational midpoint between the two certified bounds in (21.7) and (21.9). Then $M$ halts iff $R_J(T^+,D)<r$ (and even $R_J(T^+,D)<r-e$ on halting versus $R_J(T^+,D)>r+e$ on nonhalting). This proves $\Sigma^0_1$-completeness of $R_J<r$, $\Pi^0_1$-completeness of $R_J\ge r$, and uniform $0'$-hardness of bounded-error approximation on $\mathcal{M}_{L,H}^{\mathrm{metr}}$ for every fixed $0<D<L<H<2L$. $\square$

The script `check_cutpoint_separation.py` independently verifies with exact rational arithmetic the fixed-cutpoint size cutoff, finite two-scale metric witnesses (including triangle inequalities), failure of uniform cloning at $0<D<L$, exact convexity bound (21.5) and YES/NO inequalities (21.7)–(21.9) across parameter regimes, and concrete small tables via `finite_cuts.py`.
