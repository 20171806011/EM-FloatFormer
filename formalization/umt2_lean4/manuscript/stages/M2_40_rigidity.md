## 5. Converse II: recovering a finite action

In this chapter a row is a signal field and a position. Distances between permutations are fractions of points on which they disagree. Every error below is per original position, not per bit of the table description.

### 5.1 A finite, dimension-free coloring lemma

**Lemma.** Let $X$ be uniform on $[q]^d$, $q\ge32$, $d\ge1$. Conditional on $X$, choose $X'$ by replacing each symbol independently by a uniform different one. Let $\xi,\xi'$ be independent copies of a seed, independent of the two words. For a $q$-valued function $f$ put
\[
 \eta=\Pr[f(X,\xi)=f(X',\xi')].
\]
There is a coordinate $i$ and a permutation $\sigma$ of the symbols with
$\Pr[f(X,\xi)\ne \sigma(X_i)]\le C_d\eta$ where **$C_d=10^5q^2$ is independent of the dimension**.

**Proof.** Use the unit vector of the output, denoted by $Y$. Its squared norm is one. Take an orthonormal basis consisting of the constant and zero-mean functions in each input coordinate and seed, and their tensor products. The conditional expectation operator for the pair has eigenvalues $1$ on constants, $(-1/(q-1))^j$ on products involving $j$ nonconstant coordinates but not the seed, and zero for any term nonconstant on the seed. This follows by averaging a mean-zero function over all symbols other than the current one. Set $\lambda=1/(q-1)$. Let $\mu=EY$, let $W_i$ be the squared $L^2$ norm of the one-coordinate projection $g_i$, and put $W=\sum W_i$. For the residual squared norm $e_0$ after projection to $L=\mu+\sum g_i$,
\[
 \eta\ge(1+\lambda)\|\mu-U_q\|_2^2+(\lambda-\lambda^3)e_0 .
\]
Indeed expand $E\langle Y,Y'\rangle$, use the lower eigenvalue $-\lambda^3$ on the residual and $\|\mu\|^2=1/q+\|\mu-U_q\|^2$. Thus $e_0\le2q\eta$. We may suppose $\eta<1/C_d$, else there is nothing to prove. In particular $W>3/4$.

Split the coordinates into two blocks $S,T$ and take two independent draws of each block to form a rectangle. Attach fresh seeds at the four corners. The alternating sum of $L$ vanishes. The probability that the alternating sum of $Y$ is nonzero is at most $16e_0$: a nonzero integer vector has squared norm at least one, and the expected squared norm of the four residual terms combined is at most $16e_0$. If both edges out of the first corner change its categorical value, the alternating sum cannot be zero. On the edge resampling $S$, the probability of a value change is at least $W_S=\sum_{i\in S} W_i$ by expanding the conditional variance (resample also the seed). The edge difference of $L$ is within $1/4$ of that of $Y$ except with probability at most $64e_0$, by the second moment bound. Therefore it has norm $>1/2$ with probability at least $W_S-64e_0$. The two edge differences of $L$ are independent because they depend on disjoint block pairs. If both have norm $>1/2$, both $Y$ edges change except on the union of the two approximation failures. Combining these bounds gives $W_S W_T\le272e_0$ (truncate negative lower bounds at zero).

Under a fair random split $E W_S W_T=(W^2-\sum W_i^2)/4\ge W(W-\max W_i)/4$. Hence $W-\max W_i\le1500e_0$. Choose a maximizing coordinate. The modal prediction from it errs with probability at most $1501e_0$, since $1-\max p\le1-\sum p^2$ and the remaining conditional variance is at most this much. This predictor cannot miss a symbol: each true symbol has mass at least $1/q-\sqrt\eta>1/(2q)$, whereas $1501e_0<1/(2q)$. A surjection on $q$ symbols is a permutation. The asserted constant covers this error. $\square$

### 5.2 All-Latin test and the assignment to coordinates

In (4.4) use independent uniformly random Latin lists in **all** raw slots. Each pair of roles has the law in the lemma. Conditional on the center tuples, a Latin output field has zero expected main difference after the subtraction of $\delta_\ell$. A non-Latin one contributes at least
$a_\ell(1/q-2\delta_\ell)\ge a_\ell/(2q)$ in expectation. With all fields Latin at a position, $\psi_i$ is nonnegative: all flags are one and only potential rejection or the invalid-marker charge remains. Otherwise it is at least $-K$. Therefore the sum of non-Latin probabilities over rows divided by $n$ is at most $4qe/A$. A collision of the first two roles implies non-Latin. Apply the lemma and (4.4)'s replacement rule. We may now take each center row to be a symbol permutation of **one** raw slot, at right side
\[
 e_1=e+2Bq C_d\,4qe/A. \tag{5.1}
\]

Fix arbitrary masks of raw slots, taking a uniform Latin list on each selected slot and a common uniform symbol elsewhere, independently across slots. Denote the bits by $z_{ri}$ for raw field $r$ at position $i$, including the fourth (marker source) field. Now every center is pure or Latin. Its post-noise flag equals the selected bit of the raw slot it reads. At each raw slot let $L_{ri}$ be the total weights $w_\ell$ of the reading rows; put $T_r=\sum_{\ell:r(\ell)=r}w_\ell$. Equation (4.4) becomes
\[
 \frac A q\sum_{ri}(T_r-L_{ri})z_{ri}
       +\epsilon E\sum_i\psi_i\ \le\ n e_1. \tag{5.2}
\]
Let $P_+=\sum(L_{ri}-T_r)_+=\sum(T_r-L_{ri})_+$ by equal total weights.

**Repair lemma.** At most $lG P_+$ row reassignments suffice to make each field read its designated raw column by a permutation of the $n$ positions. Process weights from largest down. Remove each already corrected layer from both actual and target loads. The remaining target in a wrong column is at most $w-1$, in the designated column at most $2w-1$. Thus $h$ copies of the current weight $w$ in a wrong slot force positive excess at least $h$, and $h\ge2$ in a correct slot force at least $h-1$. Reassign just these extra copies to omitted slots. They are equal in number since the field has $n$ rows. Total positive excess increases by at most a factor $1+w$ (one move can add at most $w$), and removing the corrected weights does not change it. This proves the bound. Symbol permutations can be retained.

To bound the cost **before** actually repairing, activate in turn only one raw column, selecting its positive-deficit slots. At a position where no row needs to change, all cross terms vanish because every product uses two distinct designated raw columns. Rejection and fixed-point terms are nonnegative. The marker can also give $K$, never a negative exceptional charge: every field is near. Hence each such test has $E\sum\psi_i\ge-KlG P_+$. Summing the four tests and absorbing $4\epsilon KlG P_+$ gives
\[
 P_+/n\le8q e_1/A,\qquad
 e_2=e_1+2Bq lG\,8q e_1/A. \tag{5.3}
\]
This is the new bound after repair. The coefficient was chosen **before** seeing the maps. Merely fixing a small constant perturbation without the absorption would lose the equality theorem.

### 5.3 Reading the color datum rather than presupposing it

Now the main differences cancel after summation **in conditional expectation over the noise** for every mask. Denote by $P_{u,r}$ the positional permutations in transport notation and by $P_m$ the marker one. Output symbol permutations do not change the flags. Vary only the fourth raw mask $z_t$. Cross terms vanish and the remaining scores are nonnegative. Where $P_m z_t\ne z_t$, the marker is Latin at a pure source or pure at a Latin source, up to one error. In the latter case no affine map can agree on $q-1$ roles since $q\ge32$. Both cases cost $K$. Randomizing the selected subset by fair independent bits detects each moved position with probability $1/2$. Hence we may reset $P_m$ to identity, at bound
\[
 e_3=e_2+2Bq\,2e_2/(\epsilon K). \tag{5.4}
\]
Use all-Latin again. A marker symbol permutation which is not one of the allowed affine maps differs from each such map in at least two symbols. When the marker incurs no error, of probability $1-q\delta_m\ge1/2$, it pays $K$. With a single error it still pays nonnegative cost. A valid affine datum failing the predicate pays one regardless of that error. Thus the fraction of invalid or rejecting positions is at most $2 e_3/\epsilon$. Replace invalid symbol permutations by an arbitrary allowed one. At most this same fraction can now reject. The new bound is
\[
 e_4=e_3+2Bq\,2e_3/\epsilon,\qquad \nu=e_4/\epsilon. \tag{5.5}
\]
Keep the fourth raw column Latin in all subsequent masks. Although the tag, the order of the roles and the raw symbols may vary, every position now exposes a **fixed** $j_i$, unchanged by any allowed single error. In particular the bits used for the acceptance predicate cannot be chosen anew for different masks.

### 5.4 Composition, inverse and fixed points

Use $P_{1,r}$ equal to the identity. Let $z_1,z_2,z_3$ be any bit columns of length $n$ and put $z_{u,r}=P_{u,r}z_r$. With the now-fixed color data write $C(z)$ for the **sum**, not average, of all weighted cross terms at all positions. Let $Z(z_1)$ be the sum of the fixed-point squares and $D_{\rm fail}$ the count failing the color predicate. The probe inequalities say
\[
 D_{\rm fail}+Z(z_1)+C(z)\le n\nu .
\]
Complement **both** $z_2,z_3$. Each composition term changes sign after summation because a positional permutation preserves a column sum. The color differences change sign pointwise. Thus $D_{\rm fail}+Z\le n\nu$ and $|C|\le n\nu$. In particular an $I_w=1$ position where $P_{w,1}$ reads a different index is detected with probability $1/2$ under fair $z_1$, so the fraction of such false positives for each word is at most $2\nu$.

Set $z_3=0$. Then $C=z_1^\top H z_2$ for the weighted sum of the matrices
\[
 P_{u,1}^{\top}P_{v,2}-P_{w,1}^{\top},
 \qquad
 P_{w,1}^{\top}\operatorname{diag}([b_w=d])P_{w,2}
             -\operatorname{diag}([c_w=d]).
\]
Zeroing $z_2$ instead gives the column-three comparisons with the opposite color sign. Each individual entry in a summand is $0,\pm1$, so zero in the weighted sum forces zero in every summand there, by the largest nonzero power of two. For each $z_2$, test positive and negative row indicators as $z_1$ to get $\|Hz_2\|_1\le2n\nu$. Each nonzero integer row gives a nonzero value with probability at least $1/2$ on a uniform bit vector, by conditioning on all but one nonzero coefficient. There are at most $4n\nu$ nonzero rows. The same calculation applies to column three.

Rows of a product of permutation matrices disagree on exactly the normalized Hamming distance times $n$, invariant under multiplication and inversion. We obtain
\[
 d(\pi_{u,1},\pi_{v,2}\pi_{w,1})\le4\nu,\quad
 d(\pi_{u,1},\pi_{u,2})\le4\nu,\quad
 d(\pi_{u,1},\pi_{u,3})\le4\nu .
\]
The second uses $u=u\,1$. Write $\pi_u=\pi_{u,1}$. Then $d(\pi_u,\pi_v\pi_w)\le8\nu$. From the inverse relations and then induction over literal prefixes, for the actual word $\sigma_w$ evaluated from the recovered generator permutations we have $d(\pi_w,\sigma_w)\le16|w|\nu$.

For each color, multiply the color matrix by the all-ones vector: outside its at most $4n\nu$ exceptional rows, $P_{w,1}^\top[b_w=d]=[c_w=d]$. Thus among the fixed points of $\pi_w$, at most $12n\nu$ have $I_w=0$. This is the needed **no missed fixed points** direction. Passing to $\sigma_w$ changes at most $16|w|\nu$ of the positions in fraction. Taking the union over words and adding the direct rejection fraction proves that the finite action has defect at most
\[
 \left[2+\sum_{w\in\mathcal W}(14+16|w|)\right]\nu . \tag{5.6}
\]
One unit in the first constant would suffice.

### 5.5 Effective uniform modulus and conclusion

Define $L_*$ to be the maximum of one and the right side of (5.6) evaluated via (4.4), (5.1), (5.3)–(5.5) with $u=1$. These are rational operations. The unmaximized expression is linear in $u$. Taking $u=\sqrt{g_*}$ when $0<g_*\le1$, and arbitrarily small positive $u$ when $g_*=0$, proves $1-v\le L_*\sqrt{g_*}$; for $g_*>1$ it is trivial. Consequently **every** feasible label satisfies
\[
 \tfrac1n\log|\mathcal B|\le H_*-\big((1-v)/L_*\big)^2 .
\]
A union of $K_n$ such labels covers $M^n$ inputs. Division by $n$ and the infimum over lengths give the lower bound in Theorem P. The other direction was §3.5. No code can evade this argument by using a vanishing fraction of exceptional positions, by correlating labels across nominal blocks or by a specially chosen subsequence. $\square$
