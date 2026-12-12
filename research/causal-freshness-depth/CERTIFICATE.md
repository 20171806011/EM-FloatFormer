# Exact conditional certificate

## 1. Experiment and resource

Let $X$ be a finite set of positive-probability cut histories. Under the reference experiment the physical state at the cut has conditional distribution $z_x$ on $N=n+1$ states, $x\in X$. Given that state, subsequent evolution is independent of the cut history. A fixed family of nonnegative column operators $K_o$ describes the transition with visible tag $o$:

$$
(K_o)_{j i}=\Pr(O_{t+1}=o,H_{t+1}=j\mid H_t=i),
\qquad
\sum_{o,j}(K_o)_{j i}=1.
$$

Tags are drawn, **not chosen**. For chronological word $w=o_1\cdots o_k$ put $z_{x,w}=K_{o_k}\cdots K_{o_1}z_x$, including the empty word. Assume $\mathbf 1^\top z_{x,w}>0$ for every $x,w$; the example has strictly positive entries. No restrictions on the underlying period or stationarity of the initial distribution are needed.

For each late query $j$, a bit is scored with conditional mean $f_j(H_k)\in[0,1]$, given the present state and all observations. Only its forecast is requested; the bit is not fed back. The query is external, not a signal of the hidden state, and can be any member of a fixed finite set. The target for that stop is

$$
p_j(x,w)=\frac{f_j^\top z_{x,w}}{\mathbf 1^\top z_{x,w}} .
$$

A deterministic write $E:X\to M$ must allow one decoder $d(E(x),w,j)$ at **every** stop, with the entire future word free to replay. At later stops the target concerns the updated current state. Previous answers are not a free storage channel. There is no demand that $E$ itself be updateable on $o$, nor any charged work space or code size for the decoder.

The benchmark is the conditional Bayes forecast with full $x,w$. Brier loss against a Bernoulli bit of mean $p$ has excess

$$
(1-p)t^2+p(1-t)^2-p(1-p)=(t-p)^2.
$$

Thus zero excess means equality of reports. It is equivalent whether tested cellwise or by a positive weighted mean over all histories within any fixed $(w,j)$: no error can cancel. This also handles testing at every fixed length in expectation over realized words of that length under full support. It is not a worst-case guarantee against a bit chosen after the forecast.

**Local criterion.** Write $x\sim x'$ when $p_j(x,w)=p_j(x',w)$ for all $j,w$. Exact decoding is possible iff every fibre of $E$ lies inside one equivalence class. Necessity follows because the decoder gets identical inputs. Sufficiency follows by choosing one representative of each used name. Hence for unrestricted writes the minimum number of names is the number of distinct profiles. A write constrained to see only $S(x)$ can match the full experiment iff $S$ itself passes this test, in which case it can name the same classes. For a horizon $h$, restrict profiles to $|w|\le h$.

In a read comparison, $x=(c,d,y)$ can include the potential result $y$ of a nondisturbing live read, and $S(x)=(c,d)$ the stale record. The same joint law for physical transitions and outcomes must apply when the read is skipped: this is a coupling assumption about the instrument, not a theorem from marginal data. With it the old forecast is the conditional average of the live forecasts, with weights $\Pr(y\mid c,d,w)$, **not** generally $\Pr(y\mid c,d)$. The gain for any such cell is exactly their conditional variance. The local criterion is valid even when $d$ is correlated with $y$, using only supported histories.

## 2. Finite test stated in observable laws

Set $r+1=\dim\operatorname{span}(\mathbf1,f_1,\ldots,f_q)$ with $1\le r\le n$. Let

$$
L=\binom N2-\binom{r+1}{2}.
$$

For a cell $x$ and continuation $w$ let $B(x,w)$ be the probability of $x,w$ and $A_j(x,w)$ that of $x,w$ and target 1 under the externally specified query $j$. These concern labelled joint laws under the same calibrated experiment; testing requires that those laws, or equivalent conditional means, are known. Then

$$
x\sim x'
\quad\Longleftrightarrow\quad
A_j(x,w)B(x',w)-A_j(x',w)B(x,w)=0
\quad(\forall j,\ |w|\le L).
$$

For a finite requested horizon one need only go through $\min(h,L)$. Neither the kernel nor a latent-state estimator needs to be part of a deployed name. The horizon guarantee uses the assumed state dimension and trait rank, not a rank inferred from a handful of observed examples. A larger certified $N$ and a smaller certified positive $r$ give a conservative bound. Constant-only traits ($r=0$) never distinguish histories. For $r=n$ the empty-word comparison suffices.

## 3. Why the triangular difference, not just a product dimension?

Select $r$ traits independent modulo $\mathbf1$ and renumber them $1,\ldots,r$. Agreement on their normalized expectations implies agreement for every trait by linearity. Form invertible coordinates $X=Cz$ with first row total mass, next $r$ rows $4(f_i-\tfrac12\mathbf1)^\top$, and any completion to a basis. Hence $p_i=\tfrac12+X_i/(4X_0)$. The same linear tag operator $T_o=CK_o C^{-1}$ acts on each such vector. Entries of $T_o$ need not themselves be nonnegative. Only the path masses must be positive.

For two cut histories let $X_w=Cz_{x,w}$ and $Y_w=Cz_{x',w}$. Consider the skew matrix

$$
W_w=X_wY_w^\top-Y_wX_w^\top,\qquad W_{wo}=T_o W_w T_o^\top .
$$

Normalized reports agree at $w$ iff the **entire** protected square of $W_w$, on indices $0,\ldots,r$, vanishes. Indeed, positive mass gives $X_i/X_0=Y_i/Y_0$ for each protected $i$, so all protected cross-minors vanish; conversely the minors against 0 suffice. The cross-minors between traits, not just the $r$ mass tests, are important for the bound.

Skew matrices with this zero square form a linear space with free entries $(i,j)$ for $i>r,\ 0\le j<i$. Its dimension is $\sum_{i=r+1}^n i=L$. Let $V_k=\operatorname{span}\{W_w:|w|\le k\}$. The spaces increase. If $V_k=V_{k+1}$, the common linear updates preserve $V_k$, so it contains every future witness. If the initial witness vanishes this is immediate. Otherwise $\dim V_0=1$. If all comparisons through $L$ pass, $\dim V_L\le L$, so there cannot have been $L$ strict increases. This proves all-word sufficiency; necessity is immediate. At $L=0$ the nonzero initial case is excluded.

For known matrices one can avoid enumerating the full tree: start with $W_\emptyset$, keep a basis of reached witnesses, propagate each newly independent witness through each tag and test the protected entries. A skipped linear combination cannot create a new direction beyond the span generated by propagating its basis. In contrast, the observable product criterion itself has no requirement to estimate the hidden coordinates.

## 4. Three different contracts

1. **Answers given a word**, as above. It is an equivalence relation and provides one common decoder. It does not assert that a pass at finite depth below $L$ will survive every subsequent update.
2. **Joint prediction of future tags and answers.** This asks also for agreement of the likelihoods $\mathbf1^\top z_{x,w}$, conditional on the cut. These can differ even for words on which the answers agree. Marginal predictions made *before* seeing those words can consequently also differ.
3. **Controlled sensing.** Even if one includes fixed actions in a word, equal answers for each common action/receipt word need not preserve the probability of reaching an informative branch. A policy optimizing expected or worst-case performance with an action budget must be analysed separately. The experiment below has no post-cut action selection.

The finite-depth test assumes a common supported tag experiment and exact conditional probabilities. Zero-probability continuations, misspecified sensor laws, approximate scores, peak registers and active choice require additional analysis.
