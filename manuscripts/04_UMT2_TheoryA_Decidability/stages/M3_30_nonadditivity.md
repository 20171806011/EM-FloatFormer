## 10. The additivity decision itself

The finite-witness observation in §8.4 gives an upper bound. Here we give a matching reduction. It uses **a localized estimate**; the square-root estimate of §6 with a fixed lower bound on the density of active sites would not suffice.

**Theorem N.** For each fixed integer $b\ge1$, it is $\Sigma^0_1$-complete to decide $R_J<R_b/b$, and $\Pi^0_1$-complete to decide equality. In particular strict advantage over causal decoding is c.e.-complete. More strongly, given any $N_0\ge1$, one can compute from a machine a transitive rational table at $D=1/4$ for which
\[
 R_b/b=1\quad(1\le b\le N_0),\qquad
 R_J=\begin{cases}1&\text{nonhalting},\\ <1&\text{halting}.\end{cases} \tag{10.1}
\]
The strict side has an effective instance-dependent margin. A finite list of exact short information rates therefore cannot even distinguish equality from strict improvement on this family.

Take S and append a fresh permutation letter $u$ with the added demand that none of $u,u^2,\ldots,u^{N_0}$ fixes the root. Perfection extends by a product with a cycle of length $N_0+1$; soundness cannot worsen. On any set of size at most $N_0$ no root can pass. Let $v_{\le n}$ denote the greatest acceptance among nonempty models of size at most $n$ for this enlarged test. Write $\lambda$ for the positive soundness gap in S.

### 10.1 A discounted active branch

Use §6 with $r_0=1$, still in raw units, **before** normalization. Write $M_h=M_0N$ for the alphabet size of these main and buffer letters. Change every active price by the factor $1-\sigma$, leaving the passive price $P_0$ alone. Choose constants
\[
 \begin{split}
 H'&=H_0-1,\qquad J_0=l+9+2q,\\
 E_3&=1+S_a(l+5)+4(2B+H_0)+2BqJ_0,\\
 E_4&=E_3(1+8B+4Bq),\\
 u_*&=\min(1,1/(4E_3),\lambda/(4 L_* E_4)),\\
 \zeta&=u_*^2/8,\qquad \sigma=\zeta/(4h).
 \end{split}
\]
$H'/2-8B\ge1$ and $H'/q-2B\ge1$. We will prove that if $v_{\le n}\le1-\lambda$, then for every upper vector $l'$ of this discounted $n$-strategy game,
\[
 E_{\rm unif} 2^{-l'}\ \le\ 2^{-nP_0}. \tag{10.2}
\]
Only a single slope is needed. All symbols of §§3–6 not explicitly changed retain their values.

Suppose not. Take $\mu$ proportional to $2^{-l'}$ on words of main and buffer letters $(X,Y)$. Then
\[
 n s=n\log M_h-H(X,Y)+E_\mu l'-nP_0<0.
\]
By (1.3) for each posterior, **every** ensemble with this barycenter has expected total Bayes loss at most $E_\mu l'$. Use exactly the conditional buffer laws, indicators $\theta_i$, majority masks $S_i(R)$ and $\Gamma$ of §6 (using the *undiscounted* $g_b$ for $\theta_i$). Set $a=n^{-1}E\sum_i S_i(R)$ and $a'=n^{-1}E\sum_i\theta_i(X)$.

The discounted minimum is $\min(P_0,(1-\sigma)(g_{\rm main}+g_b))$. At any posterior the active branch drops by at most $\sigma(2B+2h)\le\zeta$. The two lower estimates of §6.2 therefore give (6.1) with $H'$ instead of $H_0$ and $s'=s+\zeta a'$ instead of $s$. In detail, for an individual conditional type, subtract $\zeta\theta$ from the common lower bound; at $\theta=0$ the remaining active drop is paid for by reducing the penalty from $H_0$ to $H'$. Concavity of $g_b$ justifies averaging the conditional bounds, as before. The right side is $H(X)-n\log M_0+ns'$ by the definition of $s$. This reasoning needs no uniform-on-a-label assumption.

The pair proof of (6.2) gives the same inequality with $s'$ because the modified penalty still absorbs the mask cost. In particular $s'\ge0$, $|a-a'|\le4s'$, and
\[
 0\le s'<\zeta(a+4s'),\qquad a>0,\qquad s'\le 2\zeta a\le u_*^2 a . \tag{10.3}
\]
We cannot replace the right side merely by $u_*^2$.

### 10.2 Localizing every error to active sites

Write $u=u_*$. In the one-role coupling to the ideal main word count mismatches **only where that role has $S_i(R)=1$**. We claim expected count at most $n a J_0 u$ and
\[
 H(X)\le n\log M_0-r_a n a+na S_a(l+5)u . \tag{10.4}
\]
For active signals only, the sum of expected ordinary first-side divergences is at most $2ns'$ from (6.2), the expected number of active scalar sites is $nla$, and hence the TV sum is at most $n\sqrt{la s'}\le na\sqrt l\,u$. Exceptional steps and mode changes cost at most $5ns'$. Use the same argument on active tags at cost $\le2nau$. All these estimates condition on the full raw word first. The entropy estimate uses the active signal Gibbs bound of §6.4 and full log sizes everywhere else.

For the raw slots take the ordinary sequential maximal coupling to independent uniforms, generating the next true raw symbol from its own history alone. Given the entire true raw word the probability of a mismatch at a step of true conditional law $p$ and actual symbol $x$ is
$(p_x-1/q)_+/p_x\le q\|p-U_q\|_{\rm TV}$.
Indeed one may generate the true word first and apply the stepwise maximal-coupling kernels given its symbols; equivalently the true continuation is independent of past ideal draws given the true history. Thus conditioning on a mask chosen using *future* true raw symbols costs at most this explicit factor $q$. There are $4na$ expected active raw slots and the sum of unconditional expected squared TV distances is at most $ns'/2$ by the entropy deficit of $R$. Weighted Cauchy–Schwarz gives at most $2qnau$ mismatches there. Reverse the joint kernel as in §4.3, preserving the seed when evaluating the mask and centers. The three costs prove the claim.

Use the all-Latin coupling of §6.4. On **all-active** coordinates the loss from replacing true letters by ideal ones is charged to the active mismatches, at most $2Bqn a J_0 u$ in expectation. At mixed coordinates simply use $g_{\rm main}\ge0$, so after subtracting $B+d_s$ the possible negative term is at worst $-2B$ and the penalty pays at least $H'/q$. At all-passive sites the weight is zero. Replacing $\bar\theta_i$ by $\bar S_i$ throughout costs at most $4ns'(2B+H_0)$. On all-active sites the conditional expected ideal probe surplus is nonnegative by §5.2; this conditioning uses just the raw words and seeds, **not** the noise or the event of no mismatches. With (10.4) the expected number of mixed coordinates is at most $naE_3u$. The spectral rounding in §6.4 gives a deterministic subset $S$ with
\[
 E|S\triangle S(R)|\le2naE_3u,\qquad m'=|S|\ge na/2>0 .
\]

For arbitrary probes on $S$ follow the exact forced-mask construction of §6.5. The expected number of changed **positions in $S$** is at most $na(J_0+2E_3)u$ per role: charge originally active mismatches there to (10.4)'s coupling, and every site of $S$ originally passive to the symmetric difference, regardless of all its fields. No estimate on edits outside $S$ is needed. Drop nonnegative penalties and $\Gamma$ and move $r_a n a$ to the left. Replacing this by $r_a|S|$ costs at most $2Bna E_3u$, and replacing the weights costs at most $2B(4ns'+2naE_3u)$. With (10.4) this gives
\[
 E\sum_{i\in S}(H_i-B-d_s)\le na E_4 u.
\]
Indeed the summed coefficient is bounded by $1+S_a(l+5)+2BE_3+2B(4+2E_3)+2Bq(J_0+2E_3)\le E_4$. Divide by $m'$ and apply §5. The actual extracted model has size **$m'\le n$** and defect at most $2L_* E_4u\le\lambda/2$, a contradiction. This proves (10.2). The localization is what rules out arbitrarily dilute active sets even when the boundary is reached on a completely passive scheme.

### 10.3 Adding an independent one-question component at tangency

Take the independent sum with the single-question six-letter table of cyclic shifts of $(0,2,4,4,4,4)$. The new action chooses both an old action and a shift; prices add. The budget is $P_0+1$; divide all prices by $4(P_0+1)$ to obtain $D=1/4$. The maximum is at most $2qB+2h+4\le4(P_0+1)$ and every row has a zero. The table is transitive.

If (10.2) holds, each joint $n$-strategy on the combined table has exponential mean under uniform product inputs at most $2^{-n(P_0+2)}$. Indeed the extra guesses may depend on the entire old query, but for each old word $w$ choose the string $Q_w$ maximizing the **old** loss alone for the projected strategy, giving an old worst vector $l'(w)$. It is common to all extra words $z$. A combined upper vector obeys
\[
 l(w,z)\ge l'(w)+\sum_i E c(z_i,D_i(Q_w)).
\]
For every pure shift the exponential mean over a uniform extra symbol is $1/4$; Jensen for the action and independence of the extra inputs give $E_z 2^{-l(w,z)}\le 2^{-l'(w)}4^{-n}$. Average over $w$ and use (10.2). Thus $C_n(1)\ge n(P_0+2)$ and $R_n/n\ge1$. Conversely use the passive action and, under any input law, shifts $D_i=z_i-e_i$ modulo six with independent offsets $e_i$ of law $p=(16,4,1,1,1,1)/24$ independent of the inputs. This channel has cost $n(P_0+1)$ and information at most $n(\log6-H(p))=n$; vertex decomposition preserves the upper bound. This proves all equalities required in (10.1).

If the machine halts the enlarged test has a perfect finite model. Write $d_f=P_0-r_f=B+d_s+d_b>0$. The active construction of §6.1 reaches rate at most $r_f$ at discounted cost $(1-\sigma)d_f$ per active site; the passive cost is $P_0$. Put $g=r_f+\sigma d_f$ and $\beta=\sigma d_f/g>0$. Use the active scheme on a rational fraction $f=2t/g$ for any positive rational $t\le\min(1/2,g/4,\beta/100)$. The saved budget is $2t$. In the extra component mix the tilted law $p=(16,4,1,1,1,1)/24$ with the uniform law $U$ to type target $p_t=(1-t)p+tU$, costing $1+2t$. Rounding to the zero-cost symbol and translating gives rate at most $\log6-H(p_t)$. Its entropy obeys
\[
 H(p_t)=H(p)+2t-\mathrm{KL}(p_t\Vert p)\ \ge\ H(p)+2t-48t^2 .
\]
For the last step use $\ln x\le x-1$, $1/\ln2<2$, and $\sum(U_i-p_i)^2/p_i=\sum U_i^2/p_i-1\le24$. Matching rational lengths by repetition and taking limits, the combined rate is at most
\[
 f r_f+1-2t+48t^2\ \le\ 1-\beta t <1 .
\]
The saving is positive no matter how small the chosen discount. The construction does not fix a uniform positive gap independent of the instance.

Finally $R_J<R_b/b$ iff some finite $k$ has $R_k/k<R_b/b$ by (8.2), a c.e. test by §8.3. The reduction with $N_0=b$ gives hardness and the equality assertion follows by complementation. The same proof handles any nonempty finite list of lengths via its maximum. This completes Theorem N. $\square$
