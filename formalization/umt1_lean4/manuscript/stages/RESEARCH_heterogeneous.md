## Theorem II-E. When heterogeneous sites can share the same protected directions

An archive may have a few reliable sites and many nearly ambiguous ones. Changing their experimental laws by a public permutation is not always permitted. Here we keep the **individual frozen laws fixed** in SL3, without requiring an identical distribution, and ask for the least worst leakage. The projection bound is exact for every such collection when the response cap is at least one. Below one, even its order can fail as the cap shrinks. We give the exact feasibility test and quantify the gap.

### LH1. Eliminating the unknown feature functions

Use one selected site at a time, two polarities, common gain $u>0$, $1\le D\le n$, and the frozen and initially zero branches of SL1–SL3. Denote the least leakage by $\mathcal L_*$, setting it to infinity if a single site cannot achieve the gain even at cap $b$. The intended update cannot see the record and the feature map cannot see the request. Normalize the positive updates to $p_i=h_{i,+}/\rho$ in the closed unit ball in $\mathbb R^D$, and use their negatives for negative requests. This loses nothing because the responses are linear. Write $e_i=m_i/X_i$ for the direction of the posterior mean at $X_i>0$, and $e_i=0$ at zero.

It suffices to have rows of the form
$$
       F_i(Z_i)h = e_i\, f_i(X_i)^\top h/\rho,
                  \qquad \|f_i(x)\|\le b .
$$
Indeed, project every output onto the real span of $m_i$, zeroing it if $m_i=0$. This preserves its expected linear reward and can only lower both the squared output and the off-site leakage. For the remaining real coefficient vector take its conditional mean given $X_i$. This again preserves the linear reward and decreases every quadratic term by Jensen. Conversely the displayed features are admissible, also with the equivariant posterior versions of SL1, and may be set to zero at $X_i=0$.

Let $\lambda_j,\omega_i\ge0$ with $\sum_j\lambda_j+\sum_i\omega_i=1$. Define
$$
 \begin{aligned}
 A_j&=\lambda_j p_jp_j^\top+\sum_{i\ne j}\omega_i p_i p_i^\top,
 & z_j(x)&=\lambda_j x p_j,\\
 V_j(x)&=\max_{\|f\|\le b}\{2z_j(x)^\top f-f^\top A_j f\}.
 \end{aligned}
$$
Then at any $L\ge0$ the exact test is
$$
 \boxed{\quad \mathcal L_*\le L\ \Longleftrightarrow\
 \min_{\|p_i\|\le1}\ \max_{\lambda,\omega}
 \left\{u\sum_j\lambda_j-L\sum_i\omega_i
                     -\sum_j E V_j(X_j)\right\}\le0 .\quad} \tag{LH1}
$$
There are only finitely many outer variables, irrespective of the number or type of leaves. For the inner evaluation, $z_j(x)$ lies in the range of $A_j$: a null vector is orthogonal to every positively weighted column. Use $f=A_j^\dagger z_j(x)$ if its norm is at most $b$. Otherwise use $f=(A_j+tI_D)^{-1}z_j(x)$ at the unique $t>0$ giving norm $b$. In an orthonormal eigenbasis that norm decreases continuously from the unregularized norm to zero. Completing the square after subtracting $t(\|f\|^2-b^2)$ proves optimality. This prescription is measurable in $x$ for fixed parameters.

**Proof.** At fixed updates, consider all lower bounds on the $n$ gains $E[2X_j p_j^\top f_j-(p_j^\top f_j)^2]$ and the $n$ negative leakages $-\sum_{j\ne i}E(p_i^\top f_j)^2$ that can be met simultaneously. This set is downward closed and convex by pointwise mixing of features and concavity of the scores. It is closed, including when the laws have atoms or continuous parts. To see this, for any putative limit require its inequalities with slack $1/k$ and let $a_k$ be the infimum of $\sum_j E\|f_j\|^2$ in that nonempty convex set of features. The $a_k$ increase to a finite limit. Choose feasible arrays within $1/k$ of these infima. The midpoint of two arrays indexed by $l\ge k$ and $k$ is feasible in the $k$th problem, so the parallelogram identity bounds their squared distance by $2(a_l-a_k)+2/l+2/k$. A subsequence with successive squared distances at most $4^{-r}$ at step $r$ has summable expected distances. It converges almost surely on each site, with the bound on the features intact; bounded convergence passes the inequalities to the limit. The exceptional sets in $x$ can be filled with zero.

A point outside this closed convex set separates by a nonnegative normal because of downward closure. Its attainable support is $\sum_j E V_j(X_j)$ by the optimizing rows just derived. This gives exactly the inner test, including normals with zero weight on leakage. The objective is continuous on compact outer domains: compare the **same** $f$ before taking each maximum, using $\|f\|\le b$ and $0\le X_j\le1$. Hence the outer extrema exist, and feasibility is closed in $L$. If all single-site tests pass, putting all updates on one common direction gives finite leakage. This proves LH1 and attainment without exchanging the outer minimum and maximum. For instance replacing every $X_j$ on a coupling by an approximation within $\epsilon$ changes the test by at most $2b\epsilon$, by the same comparison and $\sum_j\lambda_j\le1$. $\square$

### LH2. Exact equality in the projection bound

Assume all individual tests pass and $D<n$; for $D=n$ the answer is zero. Write $g_i$ for the SL3 minimum-energy prediction, $w_i=E|g_i|^2=d_i^2>0$ and $\kappa_i=\operatorname{ess\,sup}|g_i|$. The minimizing prediction is unique almost surely since the gain constraint is convex in the report and squared norm is strictly convex. Write $L_0>0$ for the unique solution of
$$
  \sum_i\frac{w_i}{w_i+L_0}=D,\qquad
  a_i=w_i+L_0,\qquad \alpha_i=w_i/a_i .
$$
These $a_i$ are local to this calculation, not the radii of SL1. SL3 says $\mathcal L_*\ge L_0$. Equality holds **if and only if** there are real unit vectors $v_i\in\mathbb R^D$ and a positive definite symmetric matrix $B$ such that
$$
 \boxed{\quad
 \sum_i \alpha_i v_i v_i^\top=I_D,\qquad
 v_i^\top Bv_i\le 1/a_i,\qquad
 v_i^\top B^{-1}v_i\le a_i b^2/\kappa_i^2
 \quad(i=1,\ldots,n).\quad} \tag{LH2}
$$
In particular a sufficient test is
$$
             \kappa_i^2\max_j a_j \le b^2 a_i
                         \qquad\text{for all }i. \tag{LH2a}
$$

**Proof.** At equality, every intermediate inequality of the SL3 projection proof is tight: the functions on the diagonal are $g_i$, the projection has rank $D$ and diagonal $\alpha_i$, the column norms use all their leakage allowances, and every off-diagonal response in row $j$ is a real multiple of $g_j$ almost surely, by equality in Cauchy–Schwarz. Each column of SL3's matrix $C$ is a multiple of the corresponding projected basis vector. Write the projection as $Q^\top Q$ with $QQ^\top=I_D$, and let $q_i=\sqrt{\alpha_i}v_i$ be the columns of $Q$. Thus
$$
 C=Q^\top Q\,\operatorname{diag}(d_i/\alpha_i).
$$
The normalized updates span $\mathbb R^D$ since $C$ has rank $D$. Their matrix has the same row space as $C$, so it is $A Q\operatorname{diag}(d_i/\alpha_i)$ for an invertible $A$. In particular $p_i=\sqrt{a_i}A v_i$. The responses on these spanning inputs determine the feature functions:
$$
        \rho F_j(Z_j) = \frac{g_j(Z_j)}{\sqrt{a_j}}\ v_j^\top A^{-1}.
$$
Indeed applying this row to $p_i$ gives $g_j C_{ji}/d_j$. Thus $B=A^\top A$ gives exactly the two norm constraints of LH2. Conversely take the positive square root $A$ of such a $B$, and use these updates and features. Normalize the features on null sets if necessary, for example by radial clipping $g_j$ at $\kappa_j$ everywhere. The diagonal prediction is $g_i$ and the entire squared column norm is $a_i\sum_j \alpha_j(v_j^\top v_i)^2=a_i$, leaving $L_0$ in off-site leakage.

For LH2a take $B=I_D/\max_j a_j$. The required system of unit vectors exists for **any** positive weights $\alpha_i\le1$ summing to an integer $D$. Here is a short construction. Build an orthogonal projection with that diagonal. For a zero-one diagonal it is immediate. Otherwise choose two fractional entries and replace them by their sum and zero, or by one and their sum minus one, keeping both in $[0,1]$. By induction on the number of fractional entries a projection with the new diagonal exists. The zero or one coordinate has all cross terms zero, since the sum of squares of its row equals its diagonal. A rotation in the chosen plane now restores the original two diagonal entries by taking complementary convex combinations, leaving all others unchanged. Factoring the resulting projection as above and normalizing columns gives the unit vectors. $\square$

**Fixed-law consequence for a full cap.** If $b\ge1$, LH2a always holds, even without public permutations. Let $V_i=E X_i^2\ge u$. By SL4 the minimum energy is $w_i=(\sqrt{V_i}-\sqrt{V_i-u})^2\le u$ and $\kappa_i^2\le w_i/V_i\le w_i/u$. Therefore $\kappa_i^2\max_j a_j\le (w_i/u)(u+L_0)\le a_i$. This is an exact law on the individual sites; replacing $V_i$ by their average need not give their exact answer.

**Saturated sites.** If every $\kappa_i=b$, equality holds exactly when each group of identical $w_i$ has an integer sum of the $\alpha_i$. Indeed $(v_i^\top Bv_i)(v_i^\top B^{-1}v_i)\ge1$ by Cauchy–Schwarz. Equality forces $Bv_i=v_i/a_i$, so distinct groups are orthogonal. Taking traces on each group gives necessity, and the preceding projection construction within the respective subspaces gives sufficiency. Saturation of the **minimum-energy** predictor is all that is needed for this equality test.

### LH3. Projection failure at every subunit cap, and an exact all-rank family

Fix $0<b<1$, $0<u<2b-b^2$, and any $D\ge1$. There exist $n=D+1$ binary experiments, all with fair signs and individually feasible, for which $\mathcal L_*>L_0$. The restriction on $u$ is exact: above the displayed range the cap makes the task infeasible; at equality $E h_b(X_i)\ge h_b(1)$ forces $X_i=1$ almost surely for every site, hence identical energies.

Choose $x$ with $\max\{b,(u+b^2)/(2b)\}\le x<1$. On each of the first $D$ sites let $X_i=x$ with probability $u/(2bx-b^2)$ and zero otherwise. On the last replace $x$ by one in both places. These are actual posteriors: toss an independent activation coin and if active pass the fair sign through a binary symmetric channel of correlation $x$ or one, respectively. This can also be done before querying, storing only the erasure or noisy sign at each site. The pointwise optimal gain just equals $u$. Thus the intended prediction must equal $b e_i$ on activation and zero otherwise, where $e_i$ is the posterior direction in LH1. With
$$
 W=\frac{u b^2}{2bx-b^2},\qquad
 q=\frac{2bx-b^2}{2b-b^2}\in(0,1),
$$
the energies are $W$ at the first $D$ sites and $qW$ at the last. Every site is saturated. The last group consists of just one site with $0<\alpha_i<1$, so the projection bound is strict by LH2.

The **exact leakage**, not just strictness, is as follows:
$$
 \boxed{\quad
  \mathcal L_*=Wt_D(q),\qquad
  t_1(q)=1,\qquad
  t_D(q)=\frac{(1-t_D(q))^2}{D-1}+\frac{q t_D(q)}{D}
       \quad(D\ge2),\quad 0<t_D(q)<1/D .
 \quad} \tag{LH3}
$$
For $D\ge2$ the right side minus the variable is strictly decreasing on $[0,1]$, positive at zero and negative at $1/D$. The projection price is $L_0=W l$ with
$$
              D l^2+q(D-1)l-q=0,\qquad l>0 . \tag{LH3a}
$$

**Proof.** Activation has positive probability at every site. To reach norm $b$ there, every normalized update must be a real unit vector $v_i$, and on an active record the real row $\rho F_i$ must equal $b e_i v_i^\top$ by equality in the norm bound. Zero rows suffice on inactive records. Thus on request $i$ the exact least leakage at these vectors is $\sum_{j\ne i} w_j (v_j^\top v_i)^2$, $w_j\in\{W,qW\}$ as above. Rank one is immediate.

Write $M$ for the matrix of the first $D$ columns, $v$ for the last unit vector and $t$ for the least eigenvalue of $M^\top M$, lying in $[0,1]$ since the trace is $D$. In units of $W$ the last leakage is $\|M^\top v\|^2\ge t$. The first $D$ leakages have average at least
$$
 \frac{\|M^\top M-I_D\|_F^2+q\|M^\top v\|^2}{D}
 \ \ge\ \frac{(1-t)^2}{D-1}+\frac{qt}{D}.
$$
The other $D-1$ eigenvalue deviations sum to $1-t$. The latter function is decreasing on $[0,1/D]$, so the maximum of the two lower bounds is at least $t_D(q)$. For equality set $t=t_D(q)$, $v=\mathbf1/\sqrt D$ and
$$
 M=\sqrt t\,vv^\top+\sqrt{(D-t)/(D-1)}\,(I_D-vv^\top).
$$
The Gram matrix has unit diagonal, equal off-diagonal entries and all entries of $M^\top v$ equal to $\sqrt{t/D}$. Every leakage matches. Substitution in the projection equation gives LH3a. $\square$

Take in particular $x=b,\ u=b^2$. Then $q=b/(2-b)$, and at fixed $D$ as $b\downarrow0$ the projection price divided by $W$ is asymptotic to $\sqrt{q/D}$, while $t_D(q)$ tends to a positive constant. For $b=2/5$ and $D=1$ the two energies are $4/25,1/25$, the projection price is $2/25$, and the exact leakage is $4/25$. This example is not a failure of the rank-only lower bound, but a failure of its sufficiency under the **pointwise** feature norm.

### LH4. The exact rank-one price and the sharp worst-case factor

For $D=1$ and $n\ge2$, at arbitrary $b>0$ and individually feasible laws, let $c_i$ be the minimum feasible scalar cap from SL1 and $e_i(t)$ the minimum energy of SL3 at cap $b\sqrt t$ for $t\in[\theta_i,1]$, $\theta_i=(c_i/b)^2>0$. The notation $e_i(t)$ here refers to energy, not direction. Each $e_i$ is nonincreasing and continuous. Indeed the gain and energy of $\operatorname{clip}_{b\sqrt t}(s m_i)$ are continuous by bounded convergence for $0\le s\le1$. Limits of multipliers attaining gain $u$ still attain it and give minimum energy by SL3; subsequences prove the assertion.

For a proposed budget $L$, let $S$ range over
$$
 \sum_i w_i \ \le S\le\
            \min_i (L+e_i(\theta_i))/\theta_i .
$$
For each such $S$, take $t_i(S)$ to be the largest $t\in[\theta_i,1]$ satisfying $St-e_i(t)\le L$. This is a one-variable monotone test with a continuous boundary. Then
$$
 \mathcal L_*\le L\quad\Longleftrightarrow\quad
 \text{there is such an }S\text{ with }\sum_i e_i(t_i(S))/t_i(S)\le S .\tag{LH4}
$$
Indeed if squared normalized updates are $t_i>0$, make each intended prediction its minimum-energy one at that cap. It minimizes every other leakage component it affects, since leakage from row $j$ on update $i$ is $t_i e_j(t_j)/t_j$. With $S=\sum_j e_j(t_j)/t_j$ the resulting total on $i$ is $St_i-e_i(t_i)$. Increasing each $t_i$ to its largest value allowed at that $S$ cannot increase the required sum for $S$. This proves necessity and, by using the same choices with the actual sum no larger than $S$, sufficiency.

For $0<b<1$ put
$$
             R=\sqrt{(2-b)/b},\qquad C=u/R^2 .
$$
Uniformly over individually feasible fixed laws, common $u>0$ and $n\ge2$, one has
$$
                     L_0\le \mathcal L_*\le R L_0\qquad (D=1). \tag{LH4a}
$$
The upper factor is **sharp for every $b$** by LH3 with $n=2,x=b,u=b^2$.

We prepare a normalized construction also useful for arbitrary rank. Put
$$
  W_i=w_i/C,\qquad r_i=\kappa_i^2/b^2,\qquad l=L_0/C .
$$
Then
$$
 0<W_i\le R^2,\qquad r_i\le\min(1,W_i),\qquad
 \sum_i\frac{W_i}{W_i+l}=D . \tag{LH4b}
$$
In fact $w_i\le u$ because the minimum-energy prediction has amplitude no greater than $X_i$. If its clipping multiplier $s$ from SL3 satisfies $s\ge b$, then $|g_i|\ge bX_i$ since $X_i\le1$, whence $u\le(2/b-1)w_i$. Otherwise $|g_i|=sX_i$, $w_i=u s/(2-s)$ and $r_i\le(s/b)^2\le W_i$ by $s(2-s)\le b(2-b)$. For unit vectors $v_i$ choose squared scales $t_i\in[r_i,1]$ and set
$$
       h_{i,y}=y\rho\sqrt{t_i}\,v_i,\qquad
       F_j(Z_j)h=g_j(Z_j)\langle v_j,h\rangle/(\rho\sqrt{t_j}) .
$$
These realize exact intended predictions. By clipping on null sets the norm bounds hold everywhere. In units of $C$ the leakage on $i$ is
$$
         t_i\sum_{j\ne i}(W_j/t_j)(v_j^\top v_i)^2 . \tag{LH4c}
$$

Here is a useful group rule. In any group with $W_i\le A$, $A\ge1$, a leakage of at most $A l'$ in these units is achievable in
$$
                  \left\lceil\sum_i W_i/(W_i+l')\right\rceil
$$
directions for any $l'>0$. In fact the upper bound is $(A+l')l'/(1+l')$. Increase the fractions $W_i/(W_i+l')$ to weights $\alpha_i'\le1$ with that integer sum and use LH2's projection construction for unit $v_i$. Take $t_i=\min(1,(W_i+l')/(1+l'))\ge r_i$. Then $W_j/(t_j\alpha_j')\le A+l'$ and $t_i(1-\alpha_i')\le l'/(1+l')$. The rule follows from $\sum_{j\ne i}\alpha_j'(v_j^\top v_i)^2=1-\alpha_i'$. Different groups using orthogonal subspaces have no cross leakage.

**Proof of LH4a.** For $l\ge R$ take $A=R^2,l'=l$ in the group rule; $(R^2+l)/(1+l)\le R$. For $l<R$ set $B=Rl$, $S_*=\min_i(B+W_i)/r_i$, and $t_i=\min(1,(B+W_i)/S_*)$. By LH4c it suffices to show
$$
       \sum_i\max\{W_i/S_*,W_i/(B+W_i)\}\le1 .
$$
Write $W=\max_i W_i$. If $S_*\ge W+l$, use LH4b. Otherwise any minimizer $k$ for $S_*$ is distinct from a maximizing index for $W$, so $W W_k\le l^2$ by the two corresponding terms of LH4b. The term for $k$ is $W_k/(B+W_k)$ and all others together are at most $(W+l)l/[S_*(W_k+l)]$, again by LH4b. This is at most $B/(B+W_k)$ since
$$
          (W+l)r_k\le(W+l)W_k\le l(l+W_k)\le R(l+W_k).
$$
This proves the claimed sum bound. $\square$

### LH5. The uniform gap order at all ranks

For every $1\le D<n$, every $0<b<1$ and all SL3 laws with a feasible common gain,
$$
                  L_0\le\mathcal L_*\le 4 R L_0 . \tag{LH5}
$$
Consequently the sharp **order** of the worst ratio, uniformly over dimensions, is $b^{-1/2}$ at a small cap. LH3 gives the same order already at any fixed $D$ with a constant depending on $D$. We do not assert that the number four is optimal.

**Proof.** Work in the normalized units of LH4b–c. The group rule with $A=R^2,l'=l$ suffices if $R\le4$ or $l\ge R/4$, since then $(R^2+l)/(1+l)\le4R$. Otherwise $R>4$ and $l<R/4$. Call the indices with $W_i>R$ heavy, write their set as $H$ and their count as $m$, and put
$$
        p_i=W_i/(W_i+l),\qquad
        h=\sum_{i\in H}(1-p_i)\le m l/(R+l).
$$
If $m=0$ apply the group rule with $A=R$. A group with no members needs no directions.

Suppose first that
$$
                  U=\frac{4m l}{R+4l}\ \ge1 .
$$
Then $U\ge 2h$ and $\lceil h\rceil\le U<m$. Use $m-\lceil h\rceil$ directions for the heavy sites with all $t_i=1$ and equal weights in the projection construction. Each heavy leakage is at most $R^2\lceil h\rceil/(m-\lceil h\rceil)\le4Rl$. On the other sites $\sum p_i=D-m+h$, so the group rule with $A=R,l'=l$ fits in the remaining directions.

Suppose $U<1$. Then $m l<R/4+l<R/2$, $h<(R/4+l)/(R+l)<2/5$ and $D\ge m$ by integrality. If $\sum_{i\notin H}p_i'\le D-m$ for $p_i'=W_i/(W_i+4l)$, take heavy directions orthonormal and apply the group rule to the rest with $A=R,l'=4l$. Otherwise
$$
 \sum_{i\notin H}(p_i-p_i')<h,\qquad
          p_i-p_i'=\frac{3p_i(1-p_i)}{4-3p_i}.
$$
Among the nonheavy sites let $G$ contain those with $p_i>2/3$ and $J$ the others. The displayed saving is at least $1-p_i$ on $G$ and at least $p_i/2$ on $J$. Thus $\sum_G(1-p_i)<h$, $\sum_J p_i<2h$. Since $D-m-|G|=\sum_J p_i-\sum_G(1-p_i)-h$ is an integer in $(-2h,h)$, it is zero. Moreover
$$
            S=\sum_J W_i=\sum_J l p_i/(1-p_i)<6h l .
$$

Assign the $D$ orthonormal basis vectors to $H$ and $G$, using scales one. If $J$ is nonempty all its sites share a single unit direction $v$ in the heavy subspace, with squared coordinates
$$
 c_i=\frac{1/W_i}{\sum_{j\in H}1/W_j}\quad (i\in H).
$$
Write $g=\max_{H} c_i\le l/(R h)$ and $q=\sum_{H} W_i c_i\le m l/h$ by $\sum_{H}1/W_i\ge h/l$. Use the common squared scale
$$
              t=\max\{\min(1,S),\, Sg/(4Rl)\}.
$$
It lies in $(0,1]$ and is at least every $r_i$ in $J$ by LH4b. The new leakage to a heavy request is at most $Sg/t\le4Rl$; sites in $G$ are unaffected. For a request in $J$ the leakage is at most $S+tq$. If $t\le S$, then
$$
 S+tq\le S+6m l^2<(12/5)l+3Rl<4Rl.
$$
Otherwise
$$
 tq=\frac{Sgq}{4Rl}\le\frac{3m l^2}{2R^2 h}
 \le\frac{3l(R^2+l)}{2R^2}<\frac85 l ,
$$
using $h\ge m l/(R^2+l)$, $R>4$ and $l<R/4$. This again suffices. All constructions use a single feature map per site, and the scale choices are made before any request. $\square$

