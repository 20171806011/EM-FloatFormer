## 3. Exact reduction: the table

Here and in §§4–6 we give a separate proof. It borrows the idea of representing a permutation by its action on long strings, and the composition and color checks of U/E. **It does not pass to a limit of different risk matrices.** The new ingredients are an entropy optimum attained by noisy signals, two kinds of posterior contacts, a local encoding of color data by a slope, and a rational adjustment of a Gibbs normalizer. They are needed because an error of even a millionth of a bit in a reduction is not a proof about equality.

**Theorem P (quantitative exact contact).** From a Boolean test one can compute a finite transitive rational excess-loss table, $D=1/4$, and positive rational numbers $r,L_*$, $L_*\ge1$, such that
\[
 R_J\ge r,\qquad 1-v\ \le\ L_*\sqrt{R_J-r},\qquad
 v=1\ \Longrightarrow\ R_J=r .
\]
In particular $R_J=r$ if and only if $v=1$, whether or not a finite model attains one. The actions here are unrestricted in number. No fixed input size is claimed.

### 3.1 Controls and weights

Use a set of distinct tested formal words $\mathcal W$ and a Boolean predicate $P$ on their fixed-point vector. Repeated words may simply be identified in $P$. Let $\mathcal O$ contain the empty word $1$, every generator, its formal inverse, and every literal prefix of a tested word. Never freely reduce names in this list. Retain the following relations $u=vw$:

* $u=u\,1$ for all names;
* $1=s\,s^{-1}$ for each generator;
* each prefix of length at least two as its previous prefix times its last letter.

A label $j$ here means an **internal color datum**, not the transmitted label. It assigns $c_w,b_w\in\{0,1,2\}$ to each tested word. Write $I_w=[c_w=b_w]$, $J=9^{|\mathcal W|}$ and index the data $0,\ldots,J-1$ lexicographically. Choose $q=2^k$ the smallest power of two at least $\max(32,2J)$. Work over the cyclic **set** $\mathbb Z/q$, not a field. Datum $j$ is represented by the affine symbol permutations
\[
 t\longmapsto (2j+1)t+\gamma\pmod q,\qquad \gamma\in\mathbb Z/q.
\]
Any two with different data agree at at most half the symbols: the kernel of multiplication by a nonzero residue has size at most $q/2$. Equal slopes and different intercepts never agree.

An input before the two final auxiliary alphabets has four **raw** letters $R_1,R_2,R_3,t$, and **signal** letters $A_\ell$, all $q$-ary. The latter are the fields $(u,i)$, $u\ne1$, $i\in\{1,2,3\}$, plus a marker $m$ with designated raw field $t$. For $(u,i)$ the designated field is $R_i$. Write $r(\ell)$ for the designation. There are $l=3(|\mathcal O|-1)+1$ signals; index them from zero in any fixed order. In expressions involving name $1$ use the raw field itself. Define
\[
 w_\ell=2^\ell,\quad a_\ell=A w_\ell,\quad A=64q,\quad
 S_a=\sum_\ell a_\ell,\quad G=\prod_\ell(1+w_\ell).
\]

We specify a polynomial $\Psi_j$ in flags $z_{u,i}\in[0,1]$, writing $z_i=z_{1,i}$. Start with
\[
 1-P((I_w)_w)+\sum_{w\in\mathcal W} I_w(z_{w,1}-z_1)^2 .
\]
Add the following terms, **each with its own distinct weight** $1,2,4,\ldots$:

1. $z_{u,1}z_{v,2}-z_{w,1}z_2$ for every retained relation $u=vw$;
2. $z_{u,1}z_{u,3}-z_1 z_3$ for every name $u$;
3. for each $w$ and each color $d$,
\[
 [b_w=d]\, z_{w,1}(z_{w,2}-z_{w,3})
 -[c_w=d]\, z_1(z_2-z_3).
\]

Let $K=1+|\mathcal W|+2\sum b$, summing the distinct weights $b$ just assigned. Thus $|\Psi_j|\le K$ (a color difference can cost two). Take
\[
 \epsilon=\frac1{1000 q K(l+1)G},\quad
 B=100(S_a+K+1),\quad T=2^{16(B+1)} .
\]
Append a free tag $z\in[T]$ to the input. The flag variables are not this tag. Denote the resulting main letter by $(R,A_{\rm sig},z)$; the scalar $A=64q$ will always be used without a subscript. All parameters are chosen before the blocklength or a model is known.

### 3.2 Posterior prices

For a distribution $p$ on $\mathbb Z/q$ put
\[
 d_U(p)=\|p-U_q\|_{\rm TV},\qquad
 V(p)=\min(1-\max_x p_x,\ d_U(p)-1/q),\qquad
 F(p)=\min(1,\max(0,2-4d_U(p))).
\]
Total variation is half the $\ell^1$ distance. Both parts of $V$ are 1-Lipschitz. $V$ equals zero at a point mass, $1/2$ at a fair pair of distinct symbols, and $-1/q$ at the uniform law. Use “pure” and “Latin” for an ordered $q$-tuple of identical letters and a tuple listing every letter once, respectively. Their flags $F$ are 0 and 1. Call a distribution **near** a prototype if within $1/q$ in total variation of a point mass or the uniform law; its flag is then that of the prototype. These neighborhoods are disjoint.

Each main question specifies distinct main letters and a height $H$. For support size $b\in\{2,q\}$ take $b$ actions, each costing $bH$ only on its own specified letter and zero elsewhere. Pad to $q$ actions by duplication, not by an all-zero action. Thus the Bayes loss for a question is $bH$ times the minimum of the specified probabilities, exactly $H$ at the uniform contact. Questions are the following finite list; duplicates are harmless.

* **Pair.** Two distinct main letters with identical entire raw tuple. The tags may coincide. Signals arbitrary. Use
\[
 H=B+\tfrac12\sum_\ell a_\ell [A_\ell\ne A'_\ell].
\]
* **Probe.** $q$ different tags, each raw field separately pure or Latin. Compute empirical distributions $p_D$ for each field $D$ across these roles. Use
\[
 H=B+\sum_\ell a_\ell\{V(p_{A_\ell})-V(p_{r(\ell)})\}+\epsilon\, \psi .
\]
If any signal is not near a prototype, take $\psi=-K$. Otherwise read the flags by $F$. For Latin $t$, look for an affine marker above agreeing with the observed $m$ on at least $q-1$ roles. If none exists use $\psi=K$; if one exists its datum is unique and use $\psi=\Psi_j$. For pure $t$, use $\psi=K$ if the marker flag is 1 and otherwise use $\psi=\min_j\Psi_j$.

Every height is in $(0,2B)$, because the oscillation of $V$ is at most $1+1/q$ and $\epsilon K<1$. Hence $g_{\rm main}$, the maximum over questions of Bayes loss, lies in $[0,2B]$, even though the individual prices can be much larger. Translations of each raw and signal field independently, and tag permutations, preserve the list up to relabeling. In particular translating $t$ or $m$ changes the permitted intercept, not the slope. Order the roles and include every order to transport action names unchanged.

### 3.3 Making the limiting rate rational

For each signal put
\[
 Z_\ell=1+(q-1)2^{-a_\ell},\quad
 \delta_\ell=(Z_\ell-1)/Z_\ell,\quad
 d_s=\sum_\ell a_\ell\delta_\ell,\quad Z_s=\prod_\ell Z_\ell .
\]
The distribution $N_\ell(c)$ on a signal has probability $1/Z_\ell$ at its center $c$ and $2^{-a_\ell}/Z_\ell$ elsewhere. Its entropy is $\log Z_\ell+a_\ell\delta_\ell$. Here and below logs are to base two. We have $\delta_\ell\le1/(8q)$, $d_s<1$, $1<Z_s<2$: indeed the sums of $q2^{-j}$ and $qj2^{-j}$ over integers $j\ge64q$ are respectively $q2^{1-64q}$ and $q(64q+1)2^{1-64q}$; the first is below $1/4$ and the product is bounded by the geometric series in that sum.

Take $h=2qB$ and
\[
 p_0=\frac{2/Z_s-1}{2^h-1},\quad
 Z_b=p_0+(1-p_0)2^{-h}=2^{1-h}/Z_s,\qquad
 d_b=\frac{h(1-p_0)2^{-h}}{Z_b}.
\]
Use a cyclic buffer alphabet of size $N$, the reduced denominator of $p_0$ (or any multiple of it). A guess $y$ costs $b(x-y)$, with $b=0$ on the first $Np_0$ residues starting at 0 and $h$ on the others. The normalizer of $2^{-b}$ is $NZ_b$ and its tilted mean is $d_b$. Since $p_0\le1/(2^h-1)$ and $Z_s-1\ge2^{-A}$ with $h>A+2$, we have $(1-p_0)Z_s\ge1$, so $d_b\ge h/2$. 

The final input appends this buffer. A question ignores it; each action is a main action **and** a buffer guess. Add their prices. Scaling all prices by $1/(4D_0)$ for
\[
 D_0=B+d_s+d_b
\]
puts them in $[0,1]$, since their sum is at most $2h\le4D_0$. The threshold is $D=1/4$. Every row has minimum zero. Bayes loss in original units is exactly $g_{\rm main}+g_b$ with $g_b(p)=\min_y E_p b(x-y)$. This remains true for correlated posteriors. The full input alphabet has size $M=q^{4+l}TN$. It is transitive, with buffer guesses translated as needed. Define
\[
 H_* =4k+\log T+\log Z_s+d_s+\log(NZ_b)+d_b,\qquad
 r=\log M-H_*=lk+h-1-d_s-d_b>0 .
\]
The right side is rational. The extra buffer is important: an arbitrary real-valued threshold would not prove the claimed arithmetic classification for rational inputs.

### 3.4 One-coordinate domination for arbitrary posteriors

For one coordinate allow any joint law of the main input and hidden centers $C_\ell$. Assume just that $C_m=(2j+1)t+\gamma$ for some **fixed** $j,\gamma$ at this coordinate. Write $p_D$ for its one-field marginals; evaluate $\Psi_j$ with flags of the **center** fields and the raw fields, using $F$. Then
\[
 \boxed{\quad g_{\rm main}\ \le\
 B+\sum_\ell a_\ell\{\Pr[A_\ell\ne C_\ell]+V(p_{C_\ell})-V(p_{r(\ell)})\}
 +\epsilon\Psi_j .\quad} \tag{3.1}
\]
There are no independence or injectivity assumptions on this law.

First verify the bound on a uniform contact, for its own question. The excess
\[
 E_\ell=\Pr[A_\ell\ne C_\ell]+V(p_{C_\ell})-V(p_{A_\ell})
\]
is nonnegative by coupling and the Lipschitz property. At a pair contact, if every center flag is zero then all cross terms vanish, the remaining terms are nonnegative, and $V(p_{A_\ell})$ is the half-disagreement. If a flag is positive, $d_U(p_{C_\ell})<1/2$ and $V(p_{C_\ell})=d_U(p_{C_\ell})-1/q$ since $\max p\le1/q+d_U(p)$. The error plus $V$ is then at least $d_U(p_{A_\ell})-1/q\ge1-3/q$, leaving more than $1/4$ extra on that field. This pays any adverse $\epsilon K$.

At a probe, $\psi=-K$ needs no check. If all signals are near but some center flag differs, there is again ample excess. For a signal near pure and a positive center flag the previous estimate applies since $d_U(p_A)\ge1-2/q$ and $V(p_A)\le1/q$. For a signal near uniform and center flag less than one, $d_U(p_C)>1/4$, hence $E_\ell\ge1/4-2/q$ using $V(p_C)\ge-1/q$ and $V(p_A)\le0$. These bounds pay $2\epsilon K$. With all flags equal, pure $t$ forces a pure center marker, so the minimum over data suffices. With Latin $t$ the center marker is uniform. If its actual affine map does not agree with the observed marker on at least $q-1$ roles, the mismatch probability is at least $2/q$. Since $V(p_{A_m})\le0$, this leaves $E_m\ge1/q$. Otherwise the datum was read correctly. This proves the contact bound.

For a general law and a fixed question of size $b$, put $u=b\min p(\text{specified letter})$. Remove a submeasure of mass $u$ uniform on its specified letters, preserving each conditional center law. For $u>0$ its normalization is a contact within TV $1-u$ of the original joint law. The right side of (3.1) has TV Lipschitz constant at most $3S_a+32\epsilon K$: an event costs one, either $V$ costs one, a flag costs four, and the displayed products, squares and differences cost at most 32 per weight. This constant is smaller than every height $H$ by the choice of $B$. Thus the right side is at least $H-(1-u)H=uH$, the Bayes loss of this question. If $u=0$ use positivity of the right side. Taking the maximum proves (3.1). The dominating expression applies to every question; the maximizer may change at every coordinate.

### 3.5 Attainment in the limit when $v=1$

Given a finite action on $[n]$, let $P_u$ transport a column by $(P_u x)_i=x_{\pi_u^{-1}(i)}$. For each tested word color each cycle properly on its nonloop edges using three colors (alternate two and use a third at the end if necessary), take the resulting column $c_w$, and put $b_w=P_w c_w$. Then $I_w$ is exactly the fixed-point indicator. These data prescribe $j_i$ independently of the raw records. All raw words are free. Take center columns $C_{u,r}=P_u R_r$ and $C_{m,i}=(2j_i+1)t_i$.

For **any** posterior on records, in (3.1) the $V$ differences sum to zero because each center marginal column is a permutation of the corresponding raw marginal column (with relabeled symbols for the marker). The same holds for flags. Thus every composition check sums to zero by $P_u=P_vP_w$, the color terms by $b_w=P_wc_w$, and the squared differences vanish on marked fixed points. The remaining sum is just $n$ times the test defect $\alpha$.

Repeat the action to arbitrarily large multiples. For every raw word let each signal have an error pattern of a fixed type tending to $N_\ell(0)$, and the buffer a type tending to the tilt $2^{-b}/(NZ_b)$ relative to guess zero, with arbitrary tags. In rounding each type, choose one designated zero-cost symbol $x_0$; assign **every** symbol $x\ne x_0$ the count $\lfloor n p_x\rfloor$, including the other zero-cost symbols. Assign the remainder to $x_0$. This preserves convergence as well as the cost bound; concentrating the entire zero-cost mass at $x_0$ would generally lose a nonvanishing entropy term. Thus the total extra loss is at most $n(d_s+d_b)$ and the family exponent tends to $H_*$. In this paragraph $n$ can denote the repeated length. Equation (3.1) and the one-label criterion give budget $D_0+\epsilon\alpha$. Add $\lceil n\epsilon\alpha/D_0\rceil$ fixed coordinates and take the repetition limit. Transitive covering gives
\[
 R_J\le \log M-\frac{H_*}{1+\epsilon\alpha/D_0}.
\]
For $v=1$ take finite actions with $\alpha\to0$. This uses one table and exact budgets throughout, not a change of alphabet as $n$ grows. $\square$
