# Uniform regret, small witnesses and independent prices

## One optional read

An encoder sees a finite old history $i$, writes one deterministic name, then loses access to the record. Fix a nonempty name class $S$. Every member has the same fair prior on an unchanged bit $Y$. A controller sees a public nonnegative fee $c$ only after the write. It can stop and forecast, or buy one observation, see its label $o$ in an alphabet of size $k\ge1$, and forecast. The loss is $(Y-d)^2$ plus the fee actually incurred. Witnesses are automatic, so reports have no proof constraints. A common policy knows $S$, the experimental law and the quote, but not $i$.

For each member let $q_i(o)$ be the label probability and $\mu_i(o)=\Pr(Y=1\mid i,o)-1/2$ the centered posterior. A label of zero mass allows arbitrary admissible filler. A valid experiment has

$$
q_i(o)\ge0,\quad \sum_o q_i(o)=1,\quad
|\mu_i(o)|\le1/2,\quad \sum_o q_i(o)\mu_i(o)=0 .
$$

Conversely these data specify a channel: given $Y$, draw a tag with probability $q_i(o)[1+(2Y-1)2\mu_i(o)]$. This does not resample the bit. Require equal free informed saving $U=\sum_o q_i(o)\mu_i(o)^2$ across members. This restriction is substantive.

Define
$$
D(S)=\sup_{c\ge0}\min_\pi\max_{i\in S}
[J_i(\pi,c)-\min_{\pi_i}J_i(\pi_i,c)].
$$
Here $J$ is expected loss. The informed policy $\pi_i$ knows the old history. The common policy $\pi$ is either deterministic or a history-independent lottery over contingent plans at this quote. There is no prior over $i$ in the requirement. Randomizing the **encoder** or furnishing a hidden-record-dependent seed is not allowed.

Write $f(o)=d(o)-1/2$ and set
$$
E_i(f)=\sum_o q_i(o)(f(o)-\mu_i(o))^2 .
$$
A purchase costs $1/4-U+c+E_i(f)$ in expectation; stopping at $1/2$ costs $1/4$. Informed cost is $\min(1/4,1/4-U+c)$. At zero fee even a stopping policy can be replaced by a purchase with centered report zero, which cannot make any member worse. Averaging any resulting report tables over the independent tape reduces squared errors simultaneously. Conversely a table of radius at most $\epsilon$ works at every $c\le U$ and immediate stop works at $c>U$. Consequently for both classes
$$
\boxed{D(S)=\min_{f\in\mathbb R^k}\max_{i\in S}E_i(f)\le U.}
$$
Coordinatewise clipping to $[-1/2,1/2]$ weakly improves every row, so compactness gives attainment. For arbitrary lotteries, conditioning the expected report on the public choice and tag gives the same reduction: the sensor kernel depends only on the action and history, not on the private randomization. Equivalently under clipping the attainable cost vectors belong to the convex hull of a compact finite-dimensional set; finite mixtures suffice. This is the [one-read reduction](https://github.com/20171806011/EM-FloatFormer/blob/d7e9b2fd7b9ec3b8ae7a617d338d44b04df7fc94/research/causal-rare-receipts/DIAMETER.md).

## Exact witness at any tolerance

A **witness** here is a subset of histories, not a proof label on an individual receipt. For every finite group
$$
D(S)=\max_{\varnothing\ne T\subseteq S,\ |T|\le k+1}D(T).
$$
Equivalently, at any inclusive threshold $\epsilon\ge0$, feasibility of every subset of size at most $k+1$ is necessary and sufficient. This does **not** require the policies for smaller groups to agree with one another.

Proof: assume all small subsets pass but choose a smallest failing group $S$. For each $i\in S$ choose $f_i$ meeting the threshold on $S\setminus\{i\}$. If $|S|>k+1$, the augmented reports $(f_i,1)$ are linearly dependent. Split a nonzero relation into positive and negative parts. Their sums of coefficients coincide and are positive, so normalization writes one table as two convex averages of the $f_i$ with disjoint index supports. For each member $i$ at least one average omits $f_i$. All reports used in that average meet its threshold. Convexity of $E_i$ gives feasibility for the common table, a contradiction. Applying this argument at the largest small-subset radius gives the value identity.

[The strict construction](FRAME.md) attains the worst witness size $k+1$ for every $k\ge3$, even with strictly positive joint atoms and any allowed contrast greater than 1. The following refinements explain why the extra history can disappear.

## Active weights and a dimension reduction

At an optimal table $f_*$ call $i$ active if $E_i(f_*)=D$. Write the half-gradient
$$
g_i(o)=q_i(o)(f_*(o)-\mu_i(o)).
$$
Zero belongs to the convex hull of the active $g_i$. Otherwise take the closest point $b\ne0$ of that compact hull to zero. By comparing $b$ with the segment to each $g_i$, $b\cdot g_i\ge\|b\|^2$. Moving a sufficiently small distance along $-b$ decreases all active errors. Inactive errors stay below $D$ by continuity and finiteness. One may optimize over all real vectors because clipping never hurts.

Thus some nonnegative weights $\lambda_i$ on active members sum to one and satisfy $\sum_i\lambda_i g_i=0$. The weighted quadratic expansion
$$
\sum_i\lambda_i E_i(f_*+y)
=D+\sum_o\left(\sum_i\lambda_i q_i(o)\right)y(o)^2
$$
proves that their support itself attains $D$. If the gradients belong to a linear space of dimension $d$, the support can be reduced to $d+1$: whenever it is larger there is an affine dependence among the gradients. Subtract a multiple of its coefficients from the weights until the first positive coefficient reaches zero weight. This preserves nonnegativity, normalization and balance. Repeat.

Three useful cases:

1. Generally $d\le k$. If $D=U$, choose $f_*=0$. Fairness gives $\sum_o g_i(o)=0$, hence $d\le k-1$ and a witness of size at most $k$. This **saturation** case means all the free informed advantage is lost, not that the informed error is zero.
2. Suppose the tag masses are identical across histories, $q_i=q$. On the positive coordinates, stationarity gives $f_*=\sum_i\lambda_i\mu_i$. Thus $\sum_o q(o)f_*(o)=0$ and again every $g_i$ has zero coordinate sum. At most $k$ histories suffice. The symmetric example in [FACTOR.md](FACTOR.md) has all proper subsets strictly cheaper and makes this sharp for $k\ge2$.
3. If $k=1$, fairness forces no saving and all groups cost zero. For $k=2$ and $U>0$, put $p_i=q_i(1)$. Necessarily $0<p_i<1$ and
   $$
   (q_i(1)\mu_i(1),q_i(2)\mu_i(2))=
       s_i\sqrt{U p_i(1-p_i)}(1,-1),\qquad s_i\in\{-1,1\}.
   $$
   Opposite signs give an attaining pair of value $U$ by balancing their gradients at zero. If all signs match, reverse all centered signs if necessary so that $s_i=1$. Reports with $f_1<f_2$ cannot improve on zero. For $f_1\ge f_2$ the row cost
   $$
   U+p_i f_1^2+(1-p_i)f_2^2
     -2\sqrt{U p_i(1-p_i)}(f_1-f_2)
   $$
   is convex in $p_i$, since $\sqrt{p(1-p)}$ is concave on the unit interval. Its maximum is at the minimum or maximum observed $p_i$. Therefore the two extreme rows certify the full radius. The case $U=0$ is immediate. Two histories can be necessary even with full support.

## One purchase from a menu

Now let $a$ range over a finite menu. Sensor $a$ has $k_a$ labels and saving $U_a$ independent of $i$, possibly different across sensors. The controller may buy **at most one sensor**. The whole vector of separately variable nonnegative fees $c_a$ is public. No joint observation law is needed: the old history and same fair bit can generate each potential reading using its calibrated conditional law. Let $D_a(S)$ be its one-sensor diameter.

For both pure and mixed policies,
$$
\boxed{D_{\rm menu}(S)=\max_a D_a(S)}
$$
(with zero for an empty menu). For the upper bound choose any maximizer of $0,\{U_a-c_a\}_a$, stopping if 0 is chosen, and on purchase use that sensor's own group table. The informed optimizer has exactly the same best saving, so the only possible regret is the chosen table's error. For the lower bound isolate $a$ by quoting it at zero and all others at 1. Buying a competitor can be replaced by immediate stop at $1/2$ without increasing any member's cost. Replace stopping with the zero table on $a$, then average tables. The lower bound is $D_a(S)$.

Only the isolating schedules and the common informed-saving ordering are needed; arbitrary fixed-price ties alone need not permit isolation. Thus with $k=\max_a k_a$, size $k+1$ witnesses still suffice. For $k\ge3$ this is sharp over menus already by one action, and uninformative extra actions may be appended. Pair-to-group factors take the maximum of the per-sensor bounds: if every pair passes at $\epsilon$, every pair passes for each isolated sensor at $\epsilon$. In particular the general factor is at most $k$, not $\sum_a k_a$. This says nothing about buying a second observation after seeing the first, histories with unequal $U_a$ for the same sensor, or hard verification constraints.
