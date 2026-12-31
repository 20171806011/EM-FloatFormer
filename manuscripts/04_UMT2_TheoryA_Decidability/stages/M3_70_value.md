## 14. Embedding scores, not just perfect completeness

**Theorem V (value and finite-block embedding).** Let $h_{\rm test}$ be an arbitrary finite rational test of §13, $v_n$ its **maximum on exactly $n$ vertices**, and $v=\sup_n v_n$. At any given rational $0<D<1$ one can construct a finite transitive rational table and rationals $P_0,\alpha>0$ such that simultaneously
\[
             R_n/n=P_0-\alpha v_n\quad(n\ge1),\qquad
             R_J=P_0-\alpha v .
 \tag{14.1}
\]
Here $R_n$ means the information quantity of §8.2, **not** $\log K_n$. This is stronger than a quantitative stability estimate at $v=1$. Theorems P and F are retained because of their simpler proofs and F's ability to prescribe a small rational cut.

We give the construction and the first part of the proof in this chapter. §15 proves the probabilistic lemma; §16 completes the proof. The large constants below are just rational choices to make all absorptions effective.

### 14.1 Main table with paired markers

Use the names, relations, cross weights, data, $q=2^k$, flags and heights framework in §3. Write $h_{\rm test}(I)=d^{-1}\sum_{b=1}^d P_b(I)$ for Boolean predicates $P_b$: take a common denominator and test $d h_{\rm test}\ge b$. For mode vector $\theta\in\{0,1\}^d$ use the following polynomial $\Psi_j^\theta$ of the base flags:
\[
 \sum_b|\theta_b-P_b(I)|+\sum_{w\in\mathcal W} I_w(z_{w,1}-z_1)^2
       +\text{all the weighted cross terms of §3.1}.
\]
Use $K=1+d+|\mathcal W|+2\sum b'$ with $b'$ running over the cross weights. This bounds the sum of absolute terms even when checking a wrong datum. The number of raw fields is now **three**, $R_1,R_2,R_3$. The bases are $(u,r)$ for all names and $1\le r\le3$, with $(1,r)$ the raw letter, the rest signals. Add a marker signal for **each base**, raw or not. It has the same designation $r$ as that base. There are $l=6|\mathcal O|-3$ signals. Use $w_\ell=2^\ell$ starting at zero, $a_\ell=A w_\ell$, and
\[
 A=256q(l+1),\quad S_a=\sum a_\ell,\quad G=\prod(1+w_\ell),\quad
 B=100(S_a+K+1),\quad T=2^{16q(B+1)} .
\]
A main letter $X$ has all raw and signal symbols and the tag in $[T]$. Put
\[
 \begin{split}
 L&=1+\sum_{w\in\mathcal W}(1+|w|),\\
 M&=10^6 (q+1)^4(l+1)^4(K+1)^4(G+1)^2(B+1)^2(L+1)^2,\\
 u_0&=(10^5 q^4)^{-64q},\qquad b_0=u_0/(10^8 q^3),\qquad c=b_0/4,\\
 \tau&=\eta=c/(10^4 M^4),\quad \epsilon=A\eta/q,\quad
 \omega=1/(100q(l+1)),\qquad \Omega=10^4q^3/(\tau^2\omega^2),\\
 C_V&=10^4 M^6\Omega/(\eta c),\qquad \alpha=1/(2 C_V).
 \end{split}
\]
Here $M$ is an error bound constant, **not** the size of the input. We have $\epsilon K<1$ and $\alpha<1$.

Use exactly the pairs of §3.2. Use probes of §3.2 with the three raw fields pure or Latin, different tags, and replace $\psi$ in the height by $\psi^\theta$:

1. If any signal is not near a prototype, take $-K$.
2. Otherwise, if any marker flag differs from its base flag, take $K$. If all match and **no** base has flag one, take zero.
3. In all other cases seek **one common datum** $j$ such that for every base with flag one, its marker equals $(2j+1)$ times the base plus an intercept on at least $q-2$ roles. Allow separate intercepts for different pairs. If no such datum exists take $K$; otherwise take $\Psi_j^\theta$.

The datum read in rule 3 is unique. The argument list of a near-Latin base has at least $q-1$ distinct symbols, so two different slopes can agree on at most $q/2+1$ roles, whereas two successful maps must agree on at least $q-4$. For each mode and each question use the same supported actions as in §3.2 at that mode's height, which lies in $(0,2B)$. All independent translations still preserve the rule.

**Upper certificate.** Formula (3.1) holds for the maximum Bayes loss at each fixed mode, with $\Psi_j^\theta$ evaluated on the center flags, if the centers of **every** marker and its base are related almost surely by a fixed affine map of datum $j$ (raw centers are the raw symbols). Indeed, pair contacts, non-near signals and discrepancies between center and observed flags have exactly the slack proof in §3.4. If all flags match, marker and base flags agree by the affine relation. When none is Latin the polynomial is nonnegative. If a required true affine relation fails on at least three observed roles, the sum of the error probabilities in the pair is at least $3/q$. Both observed $V$ values are nonpositive, both center values at least $-1/q$, so the combined excess is at least $1/q$. A raw base has zero excess and needs no charge. This pays $2\epsilon K$ after weighting. Otherwise the datum is correct. The TV extension of §3.4 is unchanged since the mode terms are constant for fixed $j,\theta$.

### 14.2 Separate buffers for the bits of the score

Use the noise distributions and constants $N_\ell,\delta_\ell,Z_\ell,Z_s,d_s$ of §3.3 with the new weights. In particular $1<Z_s<2$ and $\delta_\ell<\omega/2$. Set $H=64q(B+1)$ and append a word of buffers $Y$ to $X$, as follows per position.

* For each bit $b$ use an alphabet of size $N=2^H+1$. In mode $\theta_b=0$ guess its symbol at cost $2H$ if incorrect, zero otherwise. The uniform exponential mean at slope one is $Z_b=(1+2^H 2^{-2H})/N=2^{-H}$. Mode $\theta_b=1$ costs **$H-\alpha/d$** constantly.
* Add one always-guessed tuning buffer. Use a cyclic zero set as in §3.3 with positive price $2H$, uniform exponential mean $Z_t=2^{-H}/Z_s$, hence zero fraction $(Z_t-2^{-2H})/(1-2^{-2H})\in(0,1)$. Use its denominator $N_t$ as alphabet size.

A question reads the main fields only. An action chooses the modes, the corresponding main answer and the permitted guesses. Prices add. This is the **core** table; the final one-question component and normalization will be in §16. The size of the core input and its reference price are
\[
 m=q^{3+l}T N^d N_t,\qquad
 P_0=B+lk-\log Z_s-\sum_b\log Z_b-\log Z_t=B+lk+(d+1)H.
\]
The core prices are at most $J_0=2qB+2H(d+1)$, have row minimum zero and are transitive. The tuning alphabet makes $P_0$ rational without changing the score gain.

Let $l'$ be **any** upper vector (1.3) of the length-$n$ core. For this converse take any law of the words $(X,Y)$; notation for a letter is reused for the whole word where unambiguous. For the conditional distribution $p$ of buffer $ib$ given the whole $X=x$, write $b_p=2H(1-\max p)$, $l_p=H(p)-\log(N Z_b)$ (entropy is always written with an argument), and
\[
 \theta_{ib}(x)=[b_p>H],\quad
 \bar p=(nd)^{-1}E\sum_{ib}\theta_{ib}(X),\qquad
 ns=n\log m-H(X,Y)+E l'-n P_0+n\alpha\bar p .
 \tag{14.2}
\]
This $\theta$ is a function of the law, **not** an assumed common mode of an optimal strategy. We prove $s\ge0$ and $\bar p\le v_n+C_V s$.

For each fixed main question $Q$ let $g_Q^\theta$ denote the Bayes price on a main posterior at fixed mode. As before $0\le g_Q^\theta\le2B$. At a conditional buffer type we have $b_p\ge l_p$ by Gibbs, $H\ge l_p$, and
\[
 H-l_p=\log N-H(p)\ge (1-b_p/(2H))H-1
\]
by separating a largest atom. If $\theta=0$ the passive choice thus pays at least $l_p+H/2-2$, while if $\theta=1$ the active choice pays at least $l_p+H/2-1$. Consequently for any fixed mode vector chosen by the decoder, its buffer prices after optimal guessing dominate $\sum_b(l_p-\alpha\theta_{ib}(x)/d)$, with more than $2B$ extra on any mode disagreement. This extra pays the **entire** possible change of main Bayes price. The tuning buffer supplies its usual Gibbs lower bound.

Take any ensemble of posteriors $\lambda$ on main words with mean the law of $X$. Lift each by the true conditional kernel of the buffers given $X$. For each coordinate use any question $Q_i$ chosen for that posterior. Concavity of the guessing minima, or simply allowing the guesses additionally to know $x$, gives the preceding lower bounds averaged over $x$ even before taking the minimum over mode vectors. The main Bayes price uses the **marginal of $\lambda$**, not a point mass at $x$, because at a fixed mode the guesses and the main action are separate decisions. Applying (1.3), adding the conditional entropies and using their subadditivity as in §4.1 gives
\[
 E_{\lambda} E_{x\sim\lambda}\sum_i g_{Q_i}^{\theta_i(x)}(\lambda_i)
 \le H(X)-n(3k+\log T+\log Z_s-B)+ns .
 \tag{14.3}
\]
Indeed the lower bound from buffers alone before the main term is $H(Y|X)-n\sum_b\log(N Z_b)-n\log(N_t Z_t)-n\alpha\bar p$. This step permits fully joint decoder choices, depending even on the other questions.

### 14.3 Linear entropy slack

Apply the two-role coupling of §4.2 to (14.3), using its pair questions wherever applicable, any question with nonnegative loss otherwise. The pair prices are mode independent. Precisely the same summation yields
\[
 ns\ge 3nk-H(R)+\sum_{\rm steps}E L_{\rm step}\ge0 .
 \tag{14.4}
\]
As in §4.3 freeze deterministic centers $C_{\ell i}(R)$ for every signal; the expected number of discrepancies from the history modes in one word is at most $2ns$. Use the **true** error cost, not a comparison to the cost $d_s$ of the equilibrium noises. The Gibbs bound with these centers gives
\[
 H(X)\le n(3k+\log T+\log Z_s)+\sum_{\ell i} a_\ell\Pr(A_{\ell i}\ne C_{\ell i}(R)).
 \tag{14.5}
\]
No square-root estimate has been used. For a single role, summed over its scalar histories:

* The probabilities that a signal's conditional probability of missing its frozen center exceeds $\omega$ sum to at most $(3+4/\omega^2)ns$. Indeed exceptional pair steps cost at most $ns$, changed modes at most $2ns$, and on remaining steps a violation requires TV from the ideal noise at least $\omega/2$, while first-side ordinary divergences sum to at most $2ns$.
* The probabilities of tag conditional maximum $>1/q$ sum to at most $(1+4q^2)ns$ by the same ordinary divergence bound, since $1/T<1/(2q)$.
* For scalar raw letters in any fixed order the sum of the probabilities that their conditional distributions are more than $\tau/(8q)$ from uniform is at most $32 q^2 ns/\tau^2$ by the entropy deficit in (14.4).

Here a probability of a violation is over the corresponding history, not over an additional sampled symbol.

### 14.4 Coupling the actual words and probing them

Fix **any** requested pure/Latin mask $z$ of the $3n$ raw slots. Build $q$ roles, each with the law of $X$, sequentially, raw first, then signals, then tags, in the fixed scalar orders. At each step preserve the requested one-role marginals given the whole past, namely the conditional laws given their respective own pasts. The conditional law of a role's entire future given the joint past is then its own ordinary continuation by backward induction.

**Raw slots.** If any history is bad by the last test of §14.3, draw independently and call the slot exceptional. Otherwise, with probability $1-\tau$ use a fresh uniform Latin list or common uniform symbol according to the request. The remaining weight $\tau$ has marginal matrix $P$ with row sums one and all entries within $1/(8q)$ of $1/q$. This residual can **always** be filled by pure and Latin lists. At each symbol $x$ spend probability $\overline P_x-1/(2q)$ on its pure list, where the bar averages the column. The remaining matrix is nonnegative with row and column sums $1/2$, hence a mixture of permutation matrices of total weight $1/2$. For completeness, a square nonnegative matrix of equal positive line sums has a positive permutation: every row subset has at least as many neighboring columns by summing entries; for that matching criterion, split off a proper nonempty tight subset and induct on it and its complement, or if none exists choose any edge, remove its endpoints and induct. Subtract the least weight on the permutation and iterate, removing a positive entry each time. We will also use this result for rectangular matrices of row sums one and column sums at most one, by filling extra rows from the deficits up to one.

Put $\tilde z=z$ at exceptional slots, otherwise let $\tilde z$ denote the actual Latin bit. At every slot $\Pr(\tilde z\ne z)\le\tau$; even **given any one full role** the switch probability is at most $2\tau$. Indeed, given its sampled symbol and the joint past, the residual branch has probability at most $\tau(9/8)/(1-\tau/8)$ on ordinary slots. The future of the given role, including its signals and tags, adds no information about the branch once its own past and symbol are fixed. On exceptional slots no switch is counted. One may presample the primary uniform lists independently for every slot and only then use or ignore them according to the sequential procedure.

**Signals and tags.** Whenever every role meets the signal condition of §14.3 choose errors disjointly: select at most one role with its respective error probability and, if selected, draw its conditional wrong symbol. This is possible since $q\omega<1$. If all tag maxima are $\le1/q$, use the rectangular version of the matrix decomposition to ensure distinct tags. Use independent draws on violations. Call a position discarded if it includes any exceptional raw slot or any of these signal or tag violations. By the estimates of §14.3 and union bounds across roles the expected number of discarded positions is at most
\[
 W_*=\Omega ns .
\]
The expected number of individual exceptional raw slots is also at most $W_*$. Discarding is for the probe comparison only; the original law and its entropy are not conditioned away.

Use the equal mixture of these $q$ words as posterior. At each nondiscarded position choose their probe question. Let $\psi_i$ be the average of its $\psi^{\theta_i(x)}$ over the roles, set to zero at discarded positions. At a nondiscarded site all main letters are distinct by tags, so each fixed mode charges exactly its own height. Write $Y_{\ell i}$ **in the next display only** for the list of frozen centers in this signal row, and use $\phi$ of §15. Then
\[
 E\sum_{\ell i} w_\ell\{\phi(Y_{\ell i})-(1-\tilde z_{r(\ell),i})\}
        +\eta E\sum_i\psi_i\ \le\ M^{1/2} W_* .
 \tag{14.6}
\]
To verify the error budget, put (14.5) into (14.3) and multiply by $q/A$. The true error price for a row becomes $w_\ell N_e$, where $N_e$ counts wrong roles. At a nondiscarded position the row expression is therefore
\[
 w_\ell\{qV(p_{A_{\ell i}})-N_e+1-(1-\tilde z_{r(\ell),i})\}.
\]
Extend this expression to all positions for the comparison. Charging the missing main heights by nonnegativity and the bounded extended formula adds at most $10q(B+1)$ per discarded position after scaling. Now take conditional expectations, **not** conditioning on later successes. Given the past, on an ordinary signal step $qV-N_e+1$ is identically zero for Latin centers, one for pure centers. On other center tuples the grid gives $V\ge0$ before noise; the quantity is at least one without an error and at least $-1$ with one, giving expectation $\ge1-2q\omega\ge1/2$. On a violating signal step the loss in this estimate is at most $3q$ before weighting. The sum of all such extra charges is bounded by $3q S_a W_*$. Together with $qns/A$ these costs fit $M^{1/2}W_*$. This establishes (14.6) for the **same** center functions and conditional mode bits across all masks.
