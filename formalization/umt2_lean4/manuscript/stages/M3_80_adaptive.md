## 15. A rigidity estimate for sequential, nonproduct raw laws

This is the part that permits a **linear** rather than a square-root error in the score. The raw word can have any law on $[q]^d$, $d\ge1$ (here the dimension is $3n$, unrelated to the number of score predicates). We repeat the following choices to isolate the probabilistic lemma. At slot $t$ let each role ask for its own conditional distribution given its own history. A history is good if this law is within $\tau/(8q)$ in TV of uniform. If all $q$ histories are good, use the coupling of §14: with probability $1-\tau$ take the requested uniform pure or Latin list, otherwise a residual mixture of pure and Latin lists. If **any** history is bad, draw independently from the required marginals and call the slot exceptional. Fix the decomposition and tie-breaking choices for each mask and supported history in advance, using fresh draws at each step. In particular the same all-Latin experiment is used to select the read slots for **all** rows. The effective bit $\tilde z_t$ is the actual Latin indicator on ordinary slots and the requested bit on exceptional slots. Put
\[
 \phi(y)=\begin{cases}0& y\text{ is Latin},\\1&y\text{ is pure},\\1/2&\text{otherwise}.\end{cases}
\]
Define rational constants
\[
 \xi=1/(32q),\quad p=2-\xi,\quad
 u_0=(10^5 q^4)^{-64q},\qquad
 b_0=\frac{u_0}{10^8 q^3},\qquad c=b_0/4.
\]
Use $0<\tau\le b_0/4$, $q\ge32$.

**Lemma D.** For any deterministic function $f$ of the raw word with values in $[q]$, one can choose a slot $j$, a symbol permutation $\sigma$, and a number $u\in[0,1]$ such that, writing $Y^a=f(R^a)$ for the outputs in the $q$ roles and $Y$ for their list,

1. on requesting Latin at every slot, $E[\phi(Y)-(1-\tilde z_j)]\ge c u$;
2. for **every** requested mask, $E[\phi(Y)-(1-\tilde z_j)]\ge -q u$. Except with probability at most $q u$ the slot $j$ is ordinary and $Y^a=\sigma(R_j^a)$ for all roles.

The same choices work for all masks. The constants are independent of dimension. Distinguish the *requested* list from the *effective* list; charging for all departures from a uniformly random ideal word would give the wrong order of error.

### 15.1 Two properties of the all-Latin experiment

We first work only with all slots requesting Latin. All conditional statements are given the **joint** past. Let $\lambda=1/(q-1)$. On an ordinary slot, for two distinct roles and vector functions $D,D'$ of their respective next letters centered under their requested marginals,
\[
 \left| E\langle D(x),D'(x')\rangle+
             \lambda\langle D,D'\rangle_U \right|
 \le 5\tau\sqrt{E\|D(x)\|^2 E\|D'(x')\|^2}.
 \tag{15.1}
\]
Here the array inner product uses a **single** uniform argument. Indeed the distinct uniform pair contributes $(1+\lambda)\langle E_U D,E_U D'\rangle-\lambda\langle D,D'\rangle_U$. Each uniform mean has norm at most $(\tau/8)\|D\|_U$ (and likewise for $D'$), by centering and the relative error of the law. The residual marginals are bounded by $9/8$ times uniform. Also the squared uniform norm is at most $1+\tau$ times the requested squared norm. The triangle inequality and Cauchy–Schwarz give (15.1). At an exceptional slot the conditional covariance is zero. Hence conditional absolute correlation is at most $1/2$, and this also holds for functions of the two entire histories by the martingale argument in §4.3. In that argument the joint past may include **all** the roles.

We will also need a rare-event bound. For events $F,G$ each in just one of two distinct roles,
\[
 \Pr(F\cap G)\le(\Pr F\Pr G)^{1/p}.
 \tag{15.2}
\]
For a single ordinary step let $f\ge0$ have second moment one under its marginal. It is bounded by $\sqrt{2q}$. Then
\[
 1-E f^p\le \xi E f^2\ln f
  =\xi E\!\left(f^2\ln f-(f^2-1)/2\right)\le4q\xi\,\operatorname{Var} f .
\]
For the last inequality the parenthesis, as a function of the argument, vanishes to first order at 1 and has second derivative at most $2+\ln(2q)$, with continuity at zero for the function itself. Use $E(f-1)^2=2(1-E f)\le2\operatorname{Var} f$. Since $2/p<2$, $\|f\|_p^2\ge1-8q\xi\operatorname{Var} f\ge(E f)^2+\tfrac12\operatorname{Var} f$. By homogeneity, the correlation bound and two-dimensional Cauchy–Schwarz, $E fg\le\|f\|_p\|g\|_p$ for nonnegative functions of the two next symbols. Independence gives it also on exceptional steps, with no support bound. Iterate backwards: each conditional $p$-norm is a function of its own role's past only, and repeated $p$-norms give the full $p$-norm. Taking indicators proves (15.2).

### 15.2 A coarse structural conclusion

Put $b=\Pr(Y\text{ not Latin})$. Suppose $b<b_0$. Encode the first role's categorical output as a unit vector $F$ and set $\mu=EF$. Write $D_t(H,x)$ for its difference of conditional expectations on revealing slot $t$ after its own history $H$. Write $A_t(H)$ for the array $D_t(H,\cdot)$ on own good histories, zero otherwise, with uniform array inner product. Set
\[
 W=1-\|\mu\|^2,\quad W_b=\sum_t E[\|D_t(H,R_t)\|^2\,1_{\mathrm{own\ bad}}],
 \qquad Z=100q(b+\tau).
\]
The energies of the differences sum to $W$. Moreover,
\[
 \|\mu-U_q\|^2\le Z,\qquad W_b\le Z,\qquad
 \sum_t E\|A_t-EA_t\|_U^2\le Z .
 \tag{15.3}
\]
To see this, expand the collision probability of the first two roles in these differences. Cross-times vanish, and the mean term is $\|\mu\|^2$. At equal times (15.1) applies when all histories are good, and otherwise the contribution is zero. Crucially one may drop even those terms lost because of a **third** bad history, using the pointwise upper bound
\[
 1_{\rm all\ good}\langle A,A'\rangle_U
 \le \tfrac12(\|A\|_U^2+\|A'\|_U^2)-\tfrac14\|A-A'\|_U^2 .
\]
This holds also when the indicator is zero. By the whole-history correlation bound $E\|A_t-A_t'\|_U^2\ge E\|A_t-EA_t\|_U^2$. The sum of the expected squared array norms is at most $(1+\tau)(W-W_b)$. Cauchy–Schwarz sums the (15.1) errors to at most $5\tau W$. Since any collision implies non-Latin, this gives
\[
 b\ \ge\ (1+\lambda)\|\mu-U_q\|^2+\lambda W_b+
  (\lambda/4)\sum_t E\|A_t-EA_t\|_U^2-6\tau,
\]
which proves (15.3).

For a **single role** couple to a new independent-uniform sequence $(U_t)$, slot by slot by maximal coupling to the true conditional law. The joint history here is just of these two words. Let $d_t=EA_t-E_U(EA_t)$, subtracting the array's uniform mean. Then
\[
 E\left\|F-\mu-\sum_t d_t(U_t)\right\|^2\le8 Z .
 \tag{15.4}
\]
Indeed both differences are centered given the joint past. For the error at a time step, using $EA_t$ uncentered can only increase the unconditional mean square. Replace $D_t(H,R_t)$ by $A_t(H)(R_t)$, change the argument to $U_t$, then replace the random array by its mean. The first costs $W_b$ in summed mean square, the second at most $4q\cdot\tau/(8q)$ times the summed array energy by maximal coupling on good histories (zero array on bad), and the third at most $Z$. Multiply their sum by three and use orthogonality across steps. This proves (15.4); it makes no assertion that changing a few raw letters preserves $f$.

View $F$ as a function of the independent uniforms and an independent seed using the conditional kernel, as in §4.3. The orthogonal projection onto the constant and the one-uniform-coordinate spaces has squared residual $e_0\le8Z$ by (15.4). The rectangle argument of §5.1, starting at the split into two blocks, applies without any pair-law hypothesis: the sum of the projection weights is $1-\|\mu\|^2-e_0>3/4$. Thus there is a slot $j$ of weight at least $1-\|\mu\|^2-1501e_0>3/4$ and a modal predictor from $U_j$ with error $\le1501e_0$. It is a permutation $\sigma$, since every output has mass at least $1/q-\sqrt Z>1501e_0$. The norm of $d_j$ is at least $\sqrt{3/4}-\sqrt{8Z}>1/2$ by projecting (15.4). In particular $\|EA_j\|_U^2\ge1/4$; on own bad histories $A_j=0$, so their probability $w$ is at most $4Z$ by (15.3). Transferring the predictor to $R_j$ costs at most $w+\tau/(8q)$. Consequently, with
\[
 e=\Pr(f(R)\ne\sigma(R_j)),\qquad u=e+w ,
\]
we have $u\le13000 Z\le u_0$ by the chosen constants. These are one-role probabilities, the same for any mask. A union bound proves both assertions of part 2 of the lemma.

### 15.3 From closeness to a linear charge

For $b<b_0$, at slot $j$ let $E_a$ be the predictor error and $W_a$ the own bad history of role $a$. For two distinct roles, the intersection of their respective $E_a\cup W_a$ events has probability at most $u^{1+\kappa}$ by (15.2), where $\kappa=2/p-1=1/(64q-1)$. In particular $u^\kappa\le1/(10^5q^4)$.

* On ordinary slots with effective bit zero, $\phi-(1-\tilde z_j)$ is zero unless some predictor errs, and is bounded below by $-1$. The negative part costs at most $2q\tau e$: by §14 the ordinary switch away from the requested list has conditional probability at most $2\tau$ given **a full single role**, including that role's error.
* On ordinary Latin lists, exactly one predictor error prevents Latin output and gives at least $1/2$. Just using error in role one, the expected contribution is at least $\tfrac12(e-w-2\tau e-q u^{1+\kappa})$. Indeed exclude its bad history, a switch, and any error or bad history of another role.
* At an exceptional slot the subtracted term is zero. The probability that role one alone has a bad history is at least $w-q u^{1+\kappa}$. Conditional on such pasts roles two and three draw independently and their symbols coincide with probability at least $1/(2q)$. Their output symbols also coincide unless one of them errs, losing probability at most $2u^{1+\kappa}$ by intersection with $W_1$. Hence this contribution is at least $w/(4q)-2u^{1+\kappa}$.

Use just $1/(4q)$ of the second bound (the contribution there is nonnegative), and all of the first and third. The total is at least
\[
 \frac{u}{8q}-(2q+1)\tau u-3u^{1+\kappa}\ \ge\ u/(16q).
\]
This deals even with errors chosen to occur only on a role's own bad histories. For $b\ge b_0$ choose any slot and permutation and set $u=1$. The all-Latin experiment gives $E\phi\ge b_0/2$ and $E(1-\tilde z_j)\le\tau$; both other estimates are trivial. This concludes Lemma D. $\square$
