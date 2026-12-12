# An all-price witness of $2^H+1$ histories without sensor choice

For each integer $H\ge2$ there exists a fixed chain of at most $H$ individually purchased binary reads, with stopping allowed before each one, for which **every** one of $k+1=2^H+1$ histories is needed to witness the all-price diameter. This holds for both pure and randomized controllers. There is one action at each nonterminal and a separately posted nonnegative fee at **every** public node of purchase. Each receipt has full support given the target, earlier receipts and old history. All nonterminal posteriors are fair. No initial name reveals the old member within the block.

Precisely, put $m=2^{H-1}$, $k=2m$, $u=1/16$, $U=u^2$. In the [single-write contract](SWITCH.md#1-exact-contract-and-law) the whole set has diameter
$$
U D,\qquad D=\frac59+\frac7{36m}.
$$
There is a number $\epsilon<UD$ at which all nonempty proper subsets pass but the whole set fails. The claim is a lower bound for the general witness problem. We do not assert that $k+1$ is a universal upper bound for independently priced binary chains.

## 1. Physical experiment

Fix one fair bit $Y$. The first $H-1$ purchases reveal successive bits of a branch label $\ell\in\{1,\ldots,m\}$ drawn independently of $Y$ given the member, with row probabilities $\pi_\ell$. Use any bijection of the labels with the length-$(H-1)$ bit strings. The final purchase at $\ell$ gives one tag, $+$ or $-$. A stop at any earlier node has centered posterior zero.

Normalize centered forecasts by dividing by $u$, and all fees, regrets and savings from the baseline $1/4$ by $U$. To specify the last read in a row at $\ell$, take $s>0$, $r^2+s^2=1$. Set
$$
q_\pm=(1\pm r)/2,\qquad
\mu_+=s/(1+r),\qquad \mu_-=-s/(1-r).
$$
Here $q$ is the tag law and $u\mu_z$ is the actual centered posterior. Indeed $\sum_z q_z\mu_z=0$ and $\sum_z q_z\mu_z^2=1$. The physical probabilities conditional on $Y$ are
$$
\Pr(z\mid Y,\ell,h)=q_z[1+2(2Y-1)u\mu_z].
$$
They sum to one; positivity is checked below. The target need never change. The normalized free saving of the final read is one in every row and branch. For the normalized report pair $(x,y)$ the conditional excess over the informed last-read forecast is
$$
E(s,r;x,y)
=\frac{1+r}{2}(x-\mu_+)^2+\frac{1-r}{2}(y-\mu_-)^2
=1+\frac{1+r}{2}x^2+\frac{1-r}{2}y^2-s(x-y).
$$

## 2. Rows, splitting and the contact table

Begin with $2m$ rows $(j,\sigma)$, $1\le j\le m$, $\sigma\in\{-1,+1\}$, with uniform $\pi$. Use
$$
d_1=\tfrac12,\quad d_\ell=\tfrac23\ (\ell>1),\quad B=\tfrac7{72},
\qquad s_{j\ell}=d_\ell+B\frac{\mathbf1_{\{j=\ell\}}-1/m}{d_\ell},
\qquad r_{j\sigma,\ell}=\sigma\sqrt{1-s_{j\ell}^2}.
$$
For $m\ge2$ these choices satisfy $2/5\le s_{j\ell}\le5/6$ by substitution. Thus $|r|<1$ and $|\mu_\pm|\le(1+|r|)/s\le5$, so $u|\mu_\pm|<1/2$. All tags have strictly positive probability conditional on either truth value.

At each branch use the candidate report table $f_\ell=(d_\ell,-d_\ell)$. Its conditional error is
$$
E_{j\ell}=1+d_\ell^2-2d_\ell s_{j\ell}
=D+\frac7{36}\big(\mathbf1_{\{\ell=1\}}-\mathbf1_{\{\ell=j\}}\big).
$$
Every entry is greater than $1/3$. Each row averages to $D$, and the two rows with $j=1$ have error exactly $D$ at **each** branch.

Now replace just row $(1,+1)$ by two copies with unchanged final tag laws, but prefix laws
$$
\pi^\pm=(1/m,\ldots,1/m)\ \pm\ \tau(e_1-e_2),
\qquad \tau=\frac1{100mH}.
$$
Here $e_i$ is the coordinate vector. Both laws are strictly positive. The split leaves every row's average error equal to $D$ and gives $2m+1$ rows. Give the unsplit rows analysis weights $1/(2m)$ and each split copy weight $1/(4m)$. These weights are strictly positive and sum to one. They are a lower certificate, not a prior supplied to the controller.

## 3. The terminal radius and strict descent on every deletion

For a row $h$ let $F_h$ be its average terminal error, the $\pi_h$-weighted sum of $E$ over branches. Perturb the table at $\ell$ to
$$
(d_\ell+a_\ell+b_\ell,\ -d_\ell+a_\ell-b_\ell).
$$
The half-gradient of $F_h$ at the original table, in the $a,b$ coordinates, is
$$
g_h=\big((\pi_{h\ell}d_\ell r_{j\sigma,\ell})_{\ell=1}^m,\ 
          (\pi_{h\ell}(d_\ell-s_{j\ell}))_{\ell=1}^m\big).
$$
The weighted average of the half-gradients is zero. Indeed the split copies recombine to the original row, opposite signs cancel the $a$ components and $\sum_j(\mathbf1_{\{j=\ell\}}-1/m)=0$ cancels the $b$ components. The positively weighted sum of the convex quadratic errors is therefore minimized at $f$ with value $D$. No common table has smaller worst error.

At zero fees, a plan that would stop early can be extended to the final tag by purchasing all remaining reads and ignoring them, preserving the report it had selected. The branch and final tag laws of these extensions do not depend on the plan or tape: there is only one prescribed next read. Averaging their reports over the independent tape conditional on the full path cannot increase any row's squared loss. The informed agent can buy every read and save one normalized unit. Consequently the terminal radius gives the same zero-price lower bound $D$ even for arbitrary randomization and early stopping.

**Rank before splitting.** For the original rows, half-sums over the signs span $m-1$ directions in the $b$ coordinates: these are a common nonzero scalar times
$( (\mathbf1_{\{j=\ell\}}-1/m)/d_\ell )_\ell$. They span the hyperplane perpendicular to $d=(d_\ell)_\ell$, since the unscaled centered coordinate vectors span the zero-sum hyperplane.

Half-differences over signs span all $m$ directions in the $a$ coordinates. To see this, discard the invertible column scaling $d_\ell/m$. The remaining matrix has a common off-diagonal entry $\mathrm{off}_\ell$ in each column $\ell$ and diagonal entry $\mathrm{on}_\ell$, with
$0<\mathrm{on}_\ell<\mathrm{off}_\ell$ because $s_{\ell\ell}$ strictly exceeds the off-diagonal $s_{j\ell}$. A right-null vector $y$ would satisfy
$$
(\mathrm{off}_\ell-\mathrm{on}_\ell)y_\ell
   =T:=\sum_t \mathrm{off}_t y_t
\quad\text{for each }\ell .
$$
If $T>0$, all $y_\ell>0$ and already $\mathrm{off}_\ell y_\ell>T$, contradicting the sum. If $T<0$, negate the vector. For $T=0$ it must vanish. So the old row span is precisely the codimension-one hyperplane perpendicular to $(0,d)$.

**Rank after splitting.** The average of the two split gradients recovers the removed one, so the entire old span remains. Their projections onto $(0,d)$ are $\mp\tau B$, since $d_\ell(d_\ell-s_{1\ell})=-B(\mathbf1_{\{\ell=1\}}-1/m)$. This adds the missing direction. The $k+1$ gradients have rank $k$ and their only dependence, up to scale, has all coefficients positive. In particular every deletion leaves $k$ linearly independent gradients.

For any one deletion solve $g_h\cdot v=-1$ for the $k$ remaining rows. Perturb the $a,b$ coordinates by $t v$ for sufficiently small $t>0$. Each of the remaining $F_h$ then equals $D-2t+O(t^2)<D$. Because the table starts strictly inside the legal report range and each conditional $E_{j\ell}>1/3$, take $t$ so small that every retained conditional error is still at least $1/4$ and all actual forecasts remain in $[0,1]$. These are finitely many strict continuity conditions. A proper subset may use the table from any deletion outside that subset.

This proves a strict terminal-radius gap. By itself it would **not** prove a gap at the supremum over all independent tariffs.

## 4. Protection against arbitrary node fees

For a prefix, the probability of taking its left edge under any row differs little from the uniform-prefix law. Put $b=1/(100H)$. Every $\pi_\ell$ is between $(1-b)/m$ and $(1+b)/m$. Write $p$ for the uniform conditional left probability and $x,y$ for the row's left-child and current-node masses divided by the uniform current-node mass. Then $|x-p|\le bp$, $|y-1|\le b$. Hence
$$
|x/y-p|\le\frac{2b}{1-b}.
$$
Any two rows' binary transition probabilities differ in total variation by at most
$$
\delta=\frac4{99H},\qquad (H-1)\delta<1/4.
$$
This is a uniform bound for every preterminal prefix edge, not a sum over terminal table entries. It does not constrain the last tag kernels.

At each node let $W_h$ be the normalized informed continuation saving, ignoring sunk fees. At a last-read node, $W_h=[1-c]_+$. At a prefix purchase, with row left probability $q_h$ and children $L,R$,
$$
W_h=[q_h W_{h,L}+(1-q_h)W_{h,R}-c]_+.
$$
All $W_h$ lie in $[0,1]$. At a node with $a$ remaining prefix purchases before the last-read node the spread between members is at most $a\delta$. For the induction compare the two child-value averages using first the same probabilities (cost at most $(a-1)\delta$) and then the other probabilities acting on the same two numbers in $[0,1]$ (cost at most $\delta$). Subtracting the common fee and taking positive part does not enlarge the spread.

Fix the full table from Section 2 or a strict deletion table from Section 3. For each member define a **budget** at a prefix to be its conditional expected table excess if all remaining reads were taken; at a last-read node the budget is the local $E$. Every budget is at least $1/4$. It is an analysis quantity, not a free extra observation.

Use the following common policy for the actual, fully posted price list:

- Stop with forecast $1/2$ if **any** member of the block has $W_h=0$ at this node, including ties.
- Otherwise buy the single next read. At the final purchase use the fixed table, and at earlier purchases repeat the rule on the observed child.

This is executable from the name, public prefix and prices alone. Its regret at any node, for each true member separately, is at most that member's budget. At a common stop, all members' continuation savings are at most $a\delta<1/4$ by the spread bound; at a last-read stop they are zero. At a last-read purchase, the regret is exactly $E$. At an earlier purchase, every informed comparator is strictly buying too, so the fee cancels and regret is the same row's conditional average of child regrets, bounded by its budget. This induction charges every actual purchase and works for arbitrary unbounded nonnegative quotes.

At the root the full table thus guarantees $D$ at **every** price list. Together with the zero-price lower certificate this proves exact normalized diameter $D$. For each deletion the corresponding upper bound is strictly below $D$ **uniformly over prices**. The maximum of these finitely many deletion bounds, multiplied by $U$, is the promised common tolerance $\epsilon<UD$. No equality for arbitrary proper subsets is needed. At $H=2$ the full normalized value is $47/72$ and the minimal witness size is five.

[General bounds](TREES.md) · [Exact CPU and Lean scope](COVERAGE.md)
