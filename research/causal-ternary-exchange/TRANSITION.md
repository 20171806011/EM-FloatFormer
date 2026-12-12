# The first failure of simultaneous optimality

Put $u=\lambda$, and use the [event notation and lower tables](FRONTIER.md). Define two depth-three events of size nine:

$$
\text{Cobalt}=[e_1,e_4,e_4],\qquad \text{Amber}=[e_0,e_4,e_5].
$$

Let

$$
\begin{aligned}
D&=9+12u+6u^2,& X&=9+15u,\\
Y&=9+14u+4u^2,& Z&=9+15u+2u^2,\\
F&=9+15u+6u^2-3u^3 .
\end{aligned}
$$

The complete list of minima in **total** units is:

| Budget $(r,s)$ | $27W_3(r,s)$ | Attainment |
|---|---|---|
| $(0,0)$ | $9$ | Every event of size nine |
| $(1,0)$ | $9+6u$ | Cobalt |
| $(0,1)$ | $9+12u$ | Cobalt |
| $(2,0)$ | $D$ | Cobalt |
| $(1,1)$ | $\max(D,\min(X,Y))$ | Amber if $u<1/4$, Cobalt otherwise |
| $(0,2)$ | $\max(D,Z)$ | Cobalt |
| $r+s\ge3$ | $F$ | Cobalt |

The table is a coordinatewise minimum, not necessarily a realizable vector.

## Universal lower bounds at depth three

Use $H(a,b,c)=(1-u)^2a+(1-u)ub+u^2c$ and
$J(a,b,c,d)=(1-u)^3a+(1-u)^2ub+(1-u)u^2c+u^3d$.
The saturated depth-two lower bound $H(m,b_2(m),c_2(m))$ is proved in [CROSSING.md](CROSSING.md#polynomial-certificate). For the root let $v=(v_0,v_1,v_2)$ be the child sizes with $\sum v_i=9$, $h=\max v_i$, $Sg=\sum_i g(v_i)$. Introduce the following **pairs** of coefficients:
$$
I=(Sb_2,Sc_2),\quad P=(Sp_2+3h,3p_2(h)),\quad Q=(Sq_2+3h,3q_2(h)).
$$
All route comparisons use coordinatewise order on these pairs.

* With two opportunities, simply passing the root gives the $H$ bound with first coefficient 9 and pair $I$: both remaining positions can be covered whichever child is reached. Spending one toward a largest-size child and retaining one pre gives the pair $P$. This route is available with two pre, or with one of each by always using the post. Two post can do at least as well since the remaining post dominates a remaining pre. At every split either $I$ or $P$ dominates $(30,27)$. This proves $D=H(9,30,27)$ for a lower bound on all three budgets.
* With one pre and one post, spending the pre toward a largest child gives pair $Q$. Every split satisfies $Q\succeq(33,24)$ or $Q\succeq(32,27)$. These give $X$ or $Y$, hence at least their minimum. If $b_2^{\rm post}(v)=\sum_i\max\{q_2(v_i),h\}\le21$, the first inequality always holds; the extra lower bound is $X$.
* With two post, for each proposal $i$ one can keep it and obtain the lower bound $H(v_i,b_2(v_i),c_2(v_i))$, or try to go to a largest-size child, retaining one post. The latter gives $H(v_i,q_2(v_i)+h,q_2(h))$. Choose the second if its middle coefficient is strictly larger; break ties toward keeping. The sum of the selected middle coefficients is at least 33 and the sum of the **corresponding** last coefficients is at least 26. This proves the lower bound $Z=H(9,33,26)$ without presuming that the routing choice is optimal.
* In saturation, direct toward a largest-size child. Expanding the resulting lower bound gives $J(9,Sb_2+3h,Sc_2+3b_2(h),3c_2(h))$. The last three coefficients are at least $42,63,27$ respectively, hence the lower bound $F=J(9,42,63,27)$.

These small integer inequalities can be checked by looping over $v_0=0,\ldots,9$, $v_1=0,\ldots,9-v_0$, $v_2=9-v_0-v_1$: 55 ordered splits. [Ledger.lean](Ledger.lean) verifies the whole list as `RootAudit`. [Routes.lean](Routes.lean) and [PostTwo.lean](PostTwo.lean) lift it to real strengths by nonnegative polynomial coefficients. All checks apply at both endpoints.

## Matching upper bounds

The depth-two values follow by the exact recursion:

| Event | One pre | One post | Saturated |
|---|---:|---:|---:|
| $e_0$ | 0 | 0 | 0 |
| $e_1$ | $1+2u$ | $1+4u$ | $1+4u+4u^2$ |
| $e_4$ | $4+2u$ | $4+4u$ | $4+4u+u^2$ |
| $e_5$ | $5+4u$ | $5+4u$ | $5+5u-u^2$ |

For Cobalt, passing with two opportunities gives $D$. Using a pre with another pre left gives $9+9u\le D$. Using a pre with one post left gives $X$. In the inspection option only the $e_1$ proposal can profitably be changed: the alternative to passing is $9+13u+2u^2\le X$ with one pre left, or $Z$ with one post left. The exact mixed total is therefore $\max(D,X)$, and the two-post total is $\max(D,Z)$. Saturation gives $F$. For Amber with one of each, directing a pre toward $e_5$ gives $Y$. Inspecting also gives $Y$: spend on $e_0$ toward $e_5$, keep $e_4,e_5$. Direct comparison with the table shows no better per-proposal choice exists. See [Examples.lean](Examples.lean) and [Cobalt.lean](Cobalt.lean).

For $u>0$, $Y-X=u(4u-1)$, and $Y-D=2u(1-u)\ge0$. Thus Amber meets the mixed lower bound for $u<1/4$; from $1/4$ on Cobalt meets all lower bounds. Below the threshold any one-post minimizer has $Q(A)=21$, forcing $b_2^{\rm post}(v)\le21$ and hence mixed total at least $X>Y$. This rules out **every** common optimizer, not just Cobalt. At zero all events of the required size tie. [Transition.lean](Transition.lean) proves both directions.

## Why the depth-three one-post event is rigid

This additional counting argument is written and CPU-checked. The sorted root splits of size nine have the following one-post lower bounds, from $q_2$:

```text
split   009 018 027 036 045 117 126 135 144 225 234 333
bound    27  25  23  23  22  23  22  22  21  23  23  24
```

Only $(1,4,4)$ can give 21. The two size-four sections must each have post price eight. Among their possible splits $(0,1,3),(0,2,2),(1,1,2)$ the prices are $9,8,9$. The size-one section is unique up to relabellings. Thus the entire optimizer set at positive strength is a single Cobalt orbit. There are three choices for the size-one root branch, nine possibilities for its single word, and $3\binom32^2=27$ choices for each size-four branch. The product is **19,683** labelled events. By symmetry, all of them are simultaneous minimizers at $1/4\le u\le1$.

At depth one any singleton works for all budgets. At depth two, $e(0,1,2)$ attains both one-opportunity lower bounds and the full lower bound $H(3,12,9)=3+6u$. [Shallow.lean](Shallow.lean) combines these with the depth-four obstruction. At positive strength the **first** failure is depth three below the switch, depth four at and above it. No monotonicity of failure beyond four is asserted.

## Saturation is not a depth invariance law

At depth three, even the saturated value $F/27$ lies below the one-coordinate benchmark $(1+2u)/3$ by $u(1-u)^2/9$ when $0<u<1$. At depth four pad Cobalt with an ignored first letter: all three root branches are Cobalt. This attains $3F$ total. The unexpectedly matching lower bound is as follows.

For arbitrary depth-three mass $m$ define arrays $b,c,d$ for the last three slots in a lower bound $J(m,b(m),c(m),d(m))$. The entries of each array are the minima, **taken separately** over splits summing to $m$, of $Sb_2+3h$, $Sc_2+3b_2(h)$ and $3c_2(h)$ respectively. Only lower bounds are needed, so separate minimization is valid. The 1,000 possible triples at this level are checked in [Layers.lean](Layers.lean).

Now direct the depth-four root to a child of largest size. Expanding in the five nonnegative basis functions $(1-u)^{4-j}u^j$ for $0\le j\le4$ gives coefficients bounded below by

$$
(27,Sb+3h,Sc+3b(h),Sd+3c(h),3d(h))
\succeq (27,153,315,270,81).
$$

The right vector is checked over all 406 ordered splits summing to 27. Its polynomial is exactly $3F$ after multiplication by $(1-u)+u=1$. [Plateau.lean](Plateau.lean) proves equality of the normalized saturated optima at depths three and four.

No general depth-independence follows. For $u=1/2$ write $a_n(m)=6^n\min_{|A|=m}V_{n,0}(A)$. Then $a_0=(0,1)$ and
$$
a_{n+1}(m)=\min_{\sum v_i=m}\left(\sum_i a_n(v_i)+3\max_i a_n(v_i)\right).
$$
Here scalar child minima are independently attainable and the parent expression is monotone. [oracle.py](oracle.py) evaluates the finite recurrence: at depth five, mass 81, the answer is $211/324$, strictly below $47/72$. This extension is not in Lean.
