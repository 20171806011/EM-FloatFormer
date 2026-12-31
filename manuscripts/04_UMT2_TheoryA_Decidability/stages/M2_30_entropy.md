## 4. Converse I: forcing the entropy optimum

We work at the unscaled budget $D_0$. Every assertion below concerns an arbitrary **single** feasible family $\mathcal B$ of length $n$. Equip it with the uniform law solely for counting. Let $R,A_{\rm sig},Z,Y$ denote the raw, signal, tag and buffer words, and $X=(R,A_{\rm sig},Z)$. Define
\[
 g_* = H_*-\tfrac1n\log|\mathcal B|.
\]
This is a cardinality deficit, not a distortion. We first prove $g_*\ge0$, then show that $g_*\le u^2$ ($0<u\le1$) forces a genuine finite action of defect at most an explicit constant times $u$.

### 4.1 Two elementary entropy bounds

If $N$ is a law proportional to $2^{-c}$, then
\[
 H(p)-E_p c=\log\sum_x 2^{-c(x)}-D_{\rm KL}(p\Vert N).
\]
We use $D_{\rm KL}\ge2\|p-N\|_{\rm TV}^2$ in bits. For completeness, summing over the set of positive differences and its complement can only decrease divergence by convexity of $x\ln x$; the resulting binary divergence as a function of the first probability has second derivative at least $4/\ln 2$ and vanishes to first order at equality. Endpoints follow by limits. In particular
\[
 g_b(p)\ge H(p)-\log(N Z_b).
\]
Here $N$ in the latter formula is the buffer size. For **any ensemble of posteriors on main words with mean the law of $X$**, lift each by the original conditional buffer law given $X$. The label criterion applies to each lift. Within each lifted law $\lambda$, $\sum_i H_\lambda(Y_i)\ge H_\lambda(Y)\ge H_\lambda(Y\mid X)$ by nonnegative divergence. **Because the kernel is the same**, the ensemble mean of the last term equals $H(Y\mid X)$ by linearity in the main-word marginal. Consequently
\[
 E_{\rm ensemble}\sum_i g_{\rm main}(p_i)
 \le nD_0-H(Y\mid X)+n\log(NZ_b). \tag{4.1}
\]
This is why the buffer can have arbitrary correlations with the signal; we cannot charge its equilibrium loss separately to every word.

### 4.2 A causal coupling used only in the proof

Draw one raw word. Conditional on it draw two copies of the signals, then the tags, in the same fixed scalar order. At each step the two required marginals $p,p'$ are the conditional laws given the respective single-copy past. Couple them as follows, using only the two pasts. This procedure preserves both full laws by the chain rule.

* For a signal of weight $a=a_\ell$, if a symbol $c$ has probabilities at least $3/4$ on **both** sides, give all non-$c$ symbols their prescribed probabilities opposite $c$, with the residual mass on $(c,c)$. Then the probability of disagreement is $(1-p_c)+(1-p'_c)$. The nonnegative slack
\[
 L=\log Z_\ell-\frac{H(p)+H(p')}{2}+
                   \frac a2\Pr[\text{disagree}]
\]
is the average of the divergences to $N_\ell(c)$. Otherwise use independence. In this case the scalar product of the two laws is at most $3/4$: either a maximum is that small, or the two larger maxima are at different symbols, giving at most $1/2$. Hence $L\ge a/8-\log q\ge1$. Call such a step exceptional.
* For a tag, if both maxima are at most $1/4$, couple off the diagonal. For example the transportation constraints hold because a singleton has all columns except its own as neighbors, of total mass at least the demand, and any larger set has all columns. For a direct proof, start from a coupling minimizing diagonal mass. Any positive mass at $(j,j)$ can be reduced by swapping with a positive entry outside row and column $j$ (which must exist if $p_j+p'_j<1$), reducing rather than increasing diagonal mass. Otherwise use independence and call the step exceptional. The slack
\[
 L=\log T-B-\frac{H(p)+H(p')}{2}+ B\Pr[\text{disagree}]
\]
is the average divergence to uniform in the first case. In the exceptional case a distribution with largest atom $>1/4$ has entropy at most $1+\tfrac34\log T$ (separate this atom), so $L\ge(\log T)/8-1/2-B\ge1$.

Take as posterior the equal mixture of the two main words in a realization of this process. At a position with unequal tags the pair contact charges $B$ plus the weighted half-disagreements. At equal tags the pair contact still applies when the signals differ. For identical main letters the signal term is zero. Thus we may always charge
\[
 B[Z_i\ne Z'_i]+\tfrac12\sum_\ell a_\ell[A_{\ell i}\ne A'_{\ell i}].
\]
The ensemble has the required mean. Sum the slacks in expectation and use (4.1) and the entropy chain rule. This gives the finite, nonasymptotic inequality
\[
 n g_*\ \ge\ 4nk-H(R)+\sum_{\rm steps} E L\ \ge\ 0. \tag{4.2}
\]
In particular the two-sided dependence in the coupling is not a restriction on the operational decoder. The model is still J.

### 4.3 Why a center cannot depend substantially on the signal history

Condition on each raw word for now. In the preceding signal coupling, past functions on the two sides have absolute correlation at most $1/3$. Here and below this means $|\mathrm{Cov}(f,g)|\le\tfrac13\sqrt{\mathrm{Var}(f)\mathrm{Var}(g)}$, including zero variances. Indeed in the common-center case, the events of deviating from $c$ are disjoint, with probabilities $\alpha,\beta\le1/4$. Conditional means on those events determine the covariance; explicitly, it is minus $\alpha\beta$ times the product of the changes of mean from the center values. The variances dominate $\alpha(1-\alpha)$ and $\beta(1-\beta)$ times the squared changes, respectively. The ratio is at most $\sqrt{\alpha\beta/((1-\alpha)(1-\beta))}\le1/3$. Independence gives zero. To pass to the whole past, expand the two functions in differences of successive conditional means in their own histories. The conditional marginals given the joint past depend on their own past only. Cross terms from different times therefore vanish. On an equal-time term apply the conditional inequality just proved and then Cauchy–Schwarz over histories and steps; the sums of the squared differences have expectations equal to the variances. This proof needs no such property of the later tag coupling.

For a signal step choose its conditional modal letter with fixed tie breaking. In the two copies these modes agree whenever the step is not exceptional. If their common conditional-on-raw marginal distribution is $p$, summing the correlation inequality over symbol indicators gives
\[
 \Pr[\text{modes differ}\mid R]\ \ge\
 \tfrac23(1-\sum p_c^2)\ \ge\ \tfrac23(1-\max p_c).
\]
Choose the most frequent such mode as $C_{\ell i}(R)$, a **deterministic** function of the raw word. In expectation the number of changes needed from the history modes to these centers is at most $2ng_*$. This rules out a hidden sequential choice of an exponentially rich family of centers.

Suppose $g_*\le u^2$, $0<u\le1$. On ordinary signal steps the expected TV distance of the first conditional law from the noise law at its own mode is bounded on summing by $n\sqrt{l}\,u$ by (4.2), the divergence inequality and Cauchy–Schwarz. Indeed the sum of first-side divergences on these histories is at most $2nu^2$. Exceptional steps contribute at most $nu^2$; changing centers adds at most $2nu^2$. Thus the sum of expected distances to $N_\ell(C_{\ell i}(R))$ is at most $n(l+3)u$. For tags the analogous sum to uniform is at most $2nu$. The divergence of $R$ from the uniform $4n$-letter product law is at most $nu^2$, so sequentially coupling its conditional marginals to uniforms costs at most $2nu$ expected unequal raw letters.

In particular there is a coupling of a true main word and the following ideal one, differing in at most $n(l+7)u$ positions in expectation:

1. Draw $X^0$ uniform on the $4n$ raw coordinates. Draw $R$ from the conditional kernel of the raw coupling given $X^0$, using an independent finite random seed. Such a seed exists by taking a product of the finitely many kernel laws, choosing the entry indexed by $X^0$. Use $X^0$ as the ideal raw word.
2. Use $C_{\ell i}(R)$ as centers. Given the centers, apply the product noise laws and take independent uniform tags. At each step one can maximally couple the actual conditional law and the prescribed ideal law, keeping both marginal laws correct given the respective pasts and raw data. The union bound gives the preceding estimate.

Keep the seed in this description; replacing the raw word by a nearby uniform word **inside an arbitrary function** without it would not be valid. Also, by the Gibbs bound applied to each conditional law with its frozen center,
\[
 H(X)\le n(4k+\log T+\log Z_s+d_s)+ n S_a(l+3)u.
\]
Substitute $H(Y\mid X)=\log|\mathcal B|-H(X)$ in (4.1). For every permitted ensemble its left side is at most
\[
 n(B+d_s)+n\{1+S_a(l+3)\}u. \tag{4.3}
\]

### 4.4 All directions may be tested with the same maps

Select any joint law of $q$ ideal uniform raw words with each slot (one raw field, one position) either pure or Latin across the roles. Each word must separately have the uniform product law. Use independent seeds for the roles. At each position and signal field arrange the errors so that **at most one role errs**: choose each role with probability $\delta_\ell$, none with probability $1-q\delta_\ell$, and if chosen replace its symbol uniformly among all other symbols. This gives each role the required independent scalar noises by independent choices across slots. Use a uniformly random ordered list of $q$ distinct tags per position independently. Lift by the conditional law of the true main word given all ideal data (including the raw draw and seed) from the one-role coupling above; apply this kernel separately to each role. The uniform posterior on these $q$ true words has mean the true main law, so (4.3) holds for this ensemble. An ideal probe affected by some discrepancy loses at most $2B$; the expected number affected is at most $qn(l+7)u$.

Write $p_{D,i}$ for empirical distributions across the ideal roles and $\psi_i$ for the price flags of §3.2. We have proved, for **every** such joint raw law,
\[
 \frac1n E\sum_i\left[
  \sum_\ell a_\ell\{V(p_{A_\ell,i})-V(p_{r(\ell),i})-\delta_\ell\}
   +\epsilon\psi_i\right]\ \le\ e,\qquad
 e=[1+S_a(l+3)+2Bq(l+7)]u. \tag{4.4}
\]
If the center tuple in a field is pure or Latin, one error raises $V$ by exactly $1/q$ and does not change the flag. Its expected $V$ after noise is its original $V$ plus $\delta_\ell$. If the center tuple is not Latin, its empirical distribution before noise has $V\ge0$ by the $1/q$ grid. Its expected $V$ is at least $-\delta_\ell$, even if it is neither prototype.

Finally, replacing the center maps on a total of $nD'$ expected scalar rows under the uniform **one-role** law increases the usable right side of (4.4) by at most $2BqD'$. Couple unchanged rows with identical noise, apply the union bound across the $q$ roles, and compare the two heights in $[0,2B]$. This observation applies even when the directions are chosen after examining the maps. $\square$
