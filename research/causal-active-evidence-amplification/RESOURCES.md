# The price of forgetting a randomized choice

This result gives an exact finite worst-case interpolation. It distinguishes a common stochastic controller using fresh coins at each decision from a lottery over complete controllers. The latter requires either enough legitimate recall or a retained seed.

## 1. Contract and sharp statement

Consider one old cell of $m\ge1$ indices, fixed before the controller's coins. The continuation has $d\ge1$ public decision stages. A stage may choose an action and a contingent within-stage update. A later choice that needs its own independent selector counts as another stage. Local hardware tables have a **common rectangular interface**. Any selection of one installed legal table per stage is a legal controller. A public clock, fixed alphabets, common register graph with a legal action and legal writes at every installed row, and arbitrary table programming give such an interface. A pathwise budget allowing only some combinations of whole tables may violate it. The theorem below would then require a separate closure proof.

Specialist $j$ is a deterministic controller with risk $v_j\in[0,1]$ at $j$ and at most $v_j+g$ everywhere else, with $0\le g\le1$. The benchmarks can be optima in this **same** register class. A deterministic optimum for a single index exists if private stage randomization just samples legal tables with independent coins, because its expected cost is an average of deterministic costs. If the physical plant supplies a discrepancy bound by [Theorem 3](JOINT.md), [Theorem 5 or 7](WEAK.md), or an independent estimate, take that bound for $g$. All hybrid controllers have loss at most 1.

The controller may sample **one retained seed with at most $L$ values** after the cell is fixed. Its law can be designed for the cell. Every stage can read the same value. All other coins are fresh. Unless explicitly provided by the register or a receipt, no old coin or action is visible later. This seed cannot help encode a hidden history at the preceding cut. Distinct seed values are priced separately from the ordinary work register.

Let $L'=\min(L,m)$, $k=\lfloor m/L'\rfloor$ and $r=m-kL'$. Write

$$
D=(L'-r)k^d+r(k+1)^d .
$$

**Theorem 8.** A common implementation has worst excess over the specialists at most

$$
\boxed{F(m,L,d,g)=\min\left\{g,\ 1-\frac{m-(m-1)g}{D}\right\}.}
\tag{17}
$$

This is the exact largest possible optimal regret at the stated transfer allowance, even allowing unequal specialist values in the upper bound. Equality is attained on a blind, single-work-state plant with every fixed action word's joint TV at most $g$. It is a worst case over the stated class. It does not assert equality at an arbitrary prescribed nonuniform $\delta_w$, register, or plant.

For $L\ge m$ or $d=1$, (17) gives $g(1-1/m)$. Otherwise a pure constant specialist is worst-case optimal for

$$
g\le\frac{D-m}{D-m+1}.
$$

Above that threshold, the retained seed and within-group lotteries improve on it. For $m=3,d=2,L=2$ the bill is $D=5$, the threshold is $2/3$, and at $g=4/5$ the value is $18/25$. For $L=1$ the same $g$ gives $4/5$. For $L=3$ it gives $8/15$. With larger work memory the blind obstruction can disappear if the controller writes its first choice and repeats it.

## 2. Achievability for any transferable specialists

First, repeat the complete specialist with least $v_j$. At any index its risk is at most $v_j+g\le v_i+g$. This is the first branch.

For the other branch, take the optimality-based sampling weights $p$ constructed in [Theorem 3](JOINT.md). If one could retain the entire selected index, the risks would be at most $v_i+g(1-1/m)$. Divide the $m$ specialists into $L'$ groups of the balanced sizes above. Let $n_b$ be the size of group $b$, let $P_b$ be its total $p$-mass, and choose the assignment so

$$
E=\sum_b n_b^{d-1}P_b\le D/m .
$$

A uniform random permutation of the specialists has expected $E=D/m$ since each specialist occupies a uniformly chosen slot. A minimizing assignment puts larger probabilities in smaller groups by a pairwise swap. Also $E\ge1$.

Draw seed $b$ with probability $n_b^{d-1}P_b/E$. In the first stage select specialist $j$ in that group with probability $p_j/P_b$ and run its stage table. Subsequent stages select a specialist independently and uniformly in the group for that stage only. For zero-mass groups install any distribution in the first row. Every stage is defined even if earlier choices came from a different specialist. The probability that every stage chooses the same $j$ is exactly $p_j/E$. This event depends only on selector coins, independent of physical noise. On the remaining probability mass, charge the full loss 1. Writing $y_i=\sum_jp_j(1-R_{ij})\ge0$, the achieved risk is at most $1-y_i/E$. It is thus at most

$$
1-\frac mD\big[1-v_i-g(1-1/m)\big].
$$

Subtracting $v_i$ and dropping the nonpositive term $-(1-m/D)v_i$ proves (17). In particular the proof does not require all the $v_i$ to vanish or to agree.

## 3. A blind plant forcing the bound

At each of $d$ public dates choose one of $m$ commands, without feedback before the final scoring. There is one ordinary work state, no access to earlier choices, and the allowed seed. If the commands are inconsistent, the run fails with probability 1. If all equal $j$, it succeeds surely at index $j$ and fails with probability $g$ at each other index. The hidden plant can remember the first command, a consistency bit and the context. Its terminal flag is a Bernoulli outcome of the given success probability. Use a singleton report and loss equal to the failure flag. Equivalently at the last decision one may choose the command together with a report table for a later independent question. The flag still forces failure and an answerable side question can be filled correctly at no extra cost. The basic sharp instance is a terminal scoring task, not an inference claim about an immutable target.

Every constant word has pairwise joint TV at most $g$ and inconsistent words have zero TV. A knowledgeable specialist has zero risk. Conditioned on the seed, the stage choices are independent by the one-state interface. Write $q_b$ for seed probabilities and $p_{btj}$ for stage probabilities. Let

$$
x_j=\sum_b q_b\prod_{t=1}^d p_{btj},\quad
X=\sum_j x_j,\quad z=\min_j x_j.
$$

The worst success is exactly $(1-g)X+gz$. The critical restriction on these numbers is

$$
\boxed{X+(D-m)z\le1.}
\tag{18}
$$

It is stronger than a bound on $z$ alone. Since $X\ge mz$, (18) implies $z\le1/D$. Therefore

$$
(1-g)X+gz\le 1-g+[g-(1-g)(D-m)]z .
$$

The right side is affine on $[0,1/D]$. Its larger endpoint is $\max\{1-g,[m-(m-1)g]/D\}$. One deterministic command attains the first endpoint for $m>1$. For the second, choose a group of size $n_b$ with probability $n_b^d/D$ and use independent uniform commands in that group at every date. This gives $x_j=1/D$ for every $j$. If $m=1$ the result is immediate. This proves sharpness once (18) is shown.

## 4. Proof of the seed inequality

Use $L$ rows including zero probabilities for unused seed values. The balanced bill can also be computed with $L$ instead of $L'$ by allowing zero loads when $L>m$. Define

$$
u_{bj}=q_b^{1/d}\prod_t p_{btj}^{1/d}.
$$

By the arithmetic-geometric mean inequality, $\sum_j u_{bj}\le q_b^{1/d}$. Thus $\sum_b(\sum_j u_{bj})^d\le1$ and $\sum_b u_{bj}^d=x_j$. If $z=0$, (18) follows from nonnegativity or disjoint constant words. Otherwise let $w_{bj}=u_{bj}/x_j^{1/d}$. These entries are in $[0,1]$, and $\sum_b w_{bj}^d=1$.

For any row, the polynomial $(\sum_j u_j)^d-\sum_j u_j^d$ has nonnegative mixed coefficients, so it is nondecreasing in each nonnegative coordinate. Substituting the smaller $z^{1/d}w_{bj}$ in each row gives

$$
1-X\ \ge\ z\left[\sum_b\left(\sum_j w_{bj}\right)^d-m\right].
\tag{19}
$$

It remains to lower-bound the bracketed sum of powers before subtracting $m$. With $k=\lfloor m/L\rfloor$ set $s=(k+1)^d-k^d$. For any row $w$ in the unit cube,

$$
\left(\sum_j w_j\right)^d\ \ge\
 k^d+s\left(\sum_j w_j^d-k\right).
\tag{20}
$$

To prove this, consider the left side minus $s\sum_j w_j^d$. Holding all coordinates but $u$ fixed with other sum $a$, use

$$
(a+u)^d\ge (1-u^d)a^d+u^d(a+1)^d .
$$

Expand both sides in powers of $u$ and use $u^j\ge u^d$ for $1\le j\le d$. Thus rounding $u$ to one of 0 or 1 cannot increase the objective for at least one choice of endpoint. Repeat for each coordinate. At a vertex with $n$ ones the desired inequality is $n^d\ge k^d+s(n-k)$, since integer increments of $n^d$ are nondecreasing. This proves (20). Sum (20) over seeds. The lower bound is $Lk^d+s(m-Lk)=D$. Equation (19) proves (18) for all real probabilities. The formal proof uses monotonicity of power increments in place of the polynomial expansion.

## 5. Consequences and limits

For an old write incidence graph as in Corollary 4, keep the selected label readable after the cut. Install the seed construction separately on each label, padding small cells to $m_*$ by duplicating specialists. The worst-case bound (17) with $m=m_*$ is exact for deterministic loading if the number of commands may grow to the total history count. For the lower bound use one distinct command per old history in the blind plant. In any cell of size at least $m_*$ restrict attention to $m_*$ histories and map commands outside that subset to one fixed command inside it at every date. This cannot destroy a previously correct constant word and cannot decrease the payoff of any incorrect constant word. An inconsistent word can only improve. Thus no outside commands beat the converse for that subset. The same argument applies to hidden index blocks with $m=s m_*$ under the whole-family diameter assumption.

For a general task the declared number of stages is substantive. If sampling a new specialist for each measurement, writing, and final report consumes separate decisions, use that actual count. In the blind plant there are exactly $d$ randomizable commands, followed by a forced terminal evaluation. Rectangular stage composition, independent conditional coins, and a seed available **after** the old label are separate assumptions. Neither a free old-to-new shared secret nor a free internal state is used.
