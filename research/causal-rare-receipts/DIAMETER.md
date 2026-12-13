# Uniform informed regret at one optional read

## Contract

There is one entrance memory cut. A deterministic encoder sees the old history $i$, writes a name and loses the old record. There is no prior over histories in the performance requirement. A public scalar price $c\ge0$ is then announced. The controller can stop and forecast a bit or pay once, see a tag $o$ and forecast. Witnesses are automatic. It knows the experiment and the name, not the member of the name. An informed controller still knows $i$. The same unchanged bit $Y$ has conditional prior $1/2$ for every $i$. The loss is the Brier loss $(Y-d)^2$ plus the fee if purchased.

For each nonempty group $S$ let

$$
D(S)=\sup_{c\ge0}\min_\pi\max_{i\in S}
\left[J_i(\pi,c)-\min_{\pi_i}J_i(\pi_i,c)\right].
$$

Here $J$ averages over the physical experiment and any controller randomness. The policy at a given price must be **one** public policy for all members. We compare deterministic policies with a common history-independent lottery over such policies. Nature fixes a member before any lottery draw; the deterministic encoder is not randomized. A group passes at tolerance $\epsilon$ iff for every price there exists one policy with every member's regret at most $\epsilon$. Values at the endpoints are included. The action and report spaces can be taken compact: clip forecasts to $[0,1]$, and average randomized reports conditional on the chosen action and visible tag, which never increases any squared loss. Equivalently use finite lotteries; the performance vectors lie in the convex hull of a compact set in finite dimension.

Write $q_i(o)$ for the tag masses and $\mu_i(o)=\Pr(Y=1\mid i,o)-1/2$ for the centered posterior, taking any admissible filler at zero mass. Impose **equal free saving**

$$
U=\sum_o q_i(o)\mu_i(o)^2
$$

for all members. This is a restriction on the experiment, not inferred from similar accuracy. The informed optimum is $\min(1/4,1/4-U+c)$. Price variation is public and independent of the hidden member. Any price family containing zero gives the same uniform diameter in this equal-value model.

## 1. Reduction to report error

For a centered report table $f(o)=d(o)-1/2$ put

$$
E_i(f)=\sum_o q_i(o)(f(o)-\mu_i(o))^2,\qquad
V(S)=\min_f\max_{i\in S}E_i(f).
$$

The expected cost of buying is $1/4-U+c+E_i(f)$ by completing the square. Stopping optimally costs $1/4$ for every member. Thus for a deterministic common policy at fee $c$ the least worst regret is

$$
\min\{V(S),(U-c)_+\}.
$$

For $c\le U$, a lottery buying with probability $t$ and using a conditional mean report on purchase has worst regret at least
$(1-t)(U-c)+t V(S)$. That cannot improve the smaller endpoint. At $c\ge U$ stopping already attains zero. At zero price, $V(S)\le U$ by the constant centered report 0. Consequently **$D(S)=V(S)$** for both policy classes, with worst price zero. In particular this is an excess over the informed optimum with the same price, not total prediction error.

## 2. Sharp dependence on group size

Let $D_{ij}=D(\{i,j\})$. For all such finite experiments,

$$
D(S)\le\min\left(U,\ \max_{i\in S}\sum_{j\in S\setminus\{i\}}D_{ij}\right).
$$

For each unordered pair choose one attaining report table $f_{ij}=f_{ji}$. For each tag center an interval at $\mu_i(o)$ with radius the largest $|f_{ij}(o)-\mu_i(o)|$ over $j\ne i$, or zero on a singleton. Every two intervals intersect at their pair report. Finite intervals on a line have common intersection: the largest left endpoint works. Use it as the report, projecting onto $[-1/2,1/2]$ if necessary; this cannot increase any deviation from a centered posterior. Its squared deviation at $i$ is at most the sum of the pairwise squared deviations at $i$. Multiply by that member's own tag mass and sum over tags. This proves the bound, with no ratio assumption on the masses.

If every pair passes at $\epsilon$, the group passes at $(|S|-1)\epsilon$. Over the stated equal-value class the worst possible diameter for $m\ge2$ at pair cap $\epsilon\ge0$ is exactly $\min(1/4,(m-1)\epsilon)$. Use the clean construction below on $n=m$ histories and, if needed, scale all posterior deviations by a common factor $t\in[0,1]$. This preserves fair priors, realizes valid calibrated bit channels and scales all diameters by $t^2$ (rescale the minimizing reports in the squared-error expression). The clean endpoint has pair diameter $1/[4(m-1)]$ and whole-group diameter $1/4$. With strictly positive tag-bit masses the same number is a supremum: take the positive-contamination limit toward the clean endpoint and scale down as needed to meet the cap. The zero cap gives zero directly.

## 3. Full-support construction

Let the histories be the $n\ge2$ vertices of a complete graph. Conditional on $i$, first draw an unchanged fair bit. Choose $j\ne i$ uniformly. If $Y=1$ emit the ordered tag $(i,j)$; if $Y=0$ emit $(j,i)$. Independently, with probability $\rho$ **replace** this tag by a uniform draw among all $n(n-1)$ ordered distinct pairs, with no flag. Resampling can return the same tag. Use $0<\rho<1$ for full support; $\rho=0$ denotes the clean comparison.

For tag $o=(a,b)$ let $\sigma_i(o)=\mathbf1\{i=a\}-\mathbf1\{i=b\}$. Write

$$
v=\frac{\rho}{n(n-1)},\qquad
w=v+\frac{1-\rho}{2(n-1)},\qquad
s=\frac{w-v}{2w}.
$$

Then $q_i(o)=v+(w-v)\sigma_i(o)^2$ and $\mu_i(o)=s\sigma_i(o)$. Indeed the joint mass for either bit contains the common replacement contribution $v/2$; the clean part supplies $w-v$ on each incident tag at the prescribed bit only. This gives positive mass to every pair of tag and bit when $\rho>0$, not just positive marginal tag mass. The true bit is not resampled. The equal saving is

$$
U=2(n-1)ws^2=\frac{(1-\rho)^2}{4(1-\rho+2\rho/n)}.
$$

## 4. Matching lower and upper bounds

Let $|S|=m$. Minimize the **uniform average** over members as a lower certificate for worst-case excess; this does not assume a prior in the contract. On each tag the average is a weighted quadratic. Its minimizing centered report is

$$
f_S(o)=\frac{ws}{w+(m-1)v}\left(\mathbf1\{a\in S\}-\mathbf1\{b\in S\}\right).
$$

With both endpoints in $S$, opposite signals cancel. With neither, the report is zero (a harmless choice also at zero aggregate mass). With one endpoint, it is the displayed shrinkage of the signed signal. The denominator is the tag's aggregate mass in this last case.

The risk is equal across members by permutation symmetry, so this table attains its average lower bound also for the worst member. Explicitly the centered constant table has average excess $U$. On each of $2m(n-m)$ crossing tags, optimizing subtracts $(ws)^2/[m(w+(m-1)v)]$ from that average. Therefore

$$
\begin{aligned}
D_m&=U-\frac{2(n-m)(ws)^2}{w+(m-1)v}\\
&= U\,\frac{m-1}{n-1}\frac{w+(n-1)v}{w+(m-1)v}.
\end{aligned}
$$

The centered terminal forecasts are not given to the agent; the table is computed from the group and public calibration. The formulas also hold for $m=1$ and $m=n$. At $\rho=0$ they reduce to $D_m=(m-1)/(4(n-1))$. For $0\le\rho<1$ the sequence is strictly increasing since $x/(w+xv)$ is strictly increasing for $x\ge0$ and $w>0$.

## 5. Exact width and failure of constant-factor gluing

For any $\epsilon\ge0$, let $m_*$ be the largest integer $m\in[1,n]$ with $D_m\le\epsilon$. Equivalently $D_{m_*}\le\epsilon<D_{m_*+1}$ if $m_*<n$; the last interval is $[D_n,\infty)$. A code with $K$ possible old names works iff $n\le K m_*$. Necessity follows by counting each name's capacity. Sufficiency follows by partitioning into blocks of at most $m_*$; each block uses its own report and price rule. Hence the exact width is $\lceil n/m_*\rceil$, not the number of pairwise incompatible cliques. This concerns one write before the price and the read; it does not charge the later decoder table or the public alphabet as old memory.

At $\epsilon=D_2$ every pair passes but every triple fails, and the pair-conflict graph is empty. The required $\lceil n/2\rceil$ names are unbounded. More strongly,

$$
\frac{D_n}{D_2}=(n-1)\frac{1-\rho+4\rho/n}{1+\rho}
\ \ge\ (n-1)\frac{1-\rho}{1+\rho}.
$$

For any fixed $0<\rho<1$ and finite constant $C$, choose $n$ with the lower expression larger than $C$. Pairwise tolerance $\epsilon=D_2$ does not even imply joint tolerance $C\epsilon$, although every receipt and truth atom is possible. In this limit $D_2$ tends to zero but $D_n$ tends to $(1-\rho)/4$. This is a failure of dimension-independent quantitative gluing, not a contradiction to exact gluing at zero regret.
