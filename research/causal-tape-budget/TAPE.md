# A quantitative obstruction to finite fixed seeds

All savings and fees on this page are in units of $U$, as in the [model](MODEL.md). Write $b=1/s$ and $N=2K$. Assume $s\ge2$. A seed atom of mass $w$ yields two cells of mass $w/2$ corresponding to the independent fair gate receipt, not two independent sets of random bits.

## 1. Free private keys

Use zero entrance price. At branch $r$, the exclusive keys $(i,r)$ for $i\in S$ are free and all other actions cost one. Each informed member saves one. Under a uniform analysis prior over members, a free key has centered posterior $Zub$; its best average saving is $b^2$. No paid action can provide positive net saving, and neither can stopping. A lottery's worst regret is at least the prior average, hence at least $1-b^2$. Together with (3) of [MODEL.md](MODEL.md) this gives the exact unrestricted all-price value.

Equality in this lower bound requires all positive-mass cells to read a free key and use the unique prior-optimal reports, since a stop or a paid action gives a strictly worse prior average. With $q_i$ the total cell mass assigned to key $i$, member $i$ then saves $2b q_i-b^2$. To save at least $b^2$ simultaneously one needs every $q_i=b$.

For a uniform $K$-seed source, this single schedule is solved exactly. If some $q_i=0$ then a member can save at most zero, so stopping is optimal in the worst case. Otherwise put $A=\sum_i 1/q_i$. The prior with masses $1/(Aq_i)$ bounds the minimum saving by $1/A$, and forecasts of those same amplitudes equalize all members at $1/A$. This argument allows skipped cells, which save at most zero and cannot help the upper bound. Since both branches offer the same keys at no charge, any nonnegative integer allocation of at most $N$ cells can be packed into whole plans. Unused cells cannot improve the best minimum. With $N\ge s$, write $N=as+r$, $0\le r<s$. Minimizing the reciprocal sum uses counts $a$ and $a+1$: moving a cell from a count at least two larger to the smaller count strictly lowers the sum. Thus
$$
D_{\rm free}/U=
\begin{cases}
1 & N<s,\\
1-\displaystyle\frac{1}{N((s-r)/a+r/(a+1))} & N\ge s.
\end{cases}
$$
This test alone gives exactly the unrestricted cost whenever $s\mid N$. It is not the all-price answer.

## 2. Spacing, not denominators

Fix a law or finite catalogue of laws on finitely many seed atoms, **before** seeing prices. Permit all remappings of their atoms to complete plans after prices. Assign every cell to a label in $S$, padding a stop, root stop or non-key action with any label. For each possible map let $q_i$ be the mass assigned to label $i$. These finitely many occupancy vectors all sum to one. Take $0<z\le b$ so that on every such vector
$$
q_i>q_j \quad\Longrightarrow\quad q_i-q_j\ge z.
$$
Such a $z$ exists by finiteness, regardless of rationality. For the uniform $K$-seed source with $N\ge s$, take $z=1/N$.

Partition the members into $m=\lfloor s/2\rfloor$ disjoint ordered pairs and at most one leftover. Again use zero entrance fee and price every non-key at one. On **both** branches post the pair's exclusive keys at prices $0,d$ respectively, where $d=bz/6$. The leftover key costs $d/2$. Denote these normalized prices by $d_i$. Informed saving is exactly $1-d_i$. This quote is fixed independently of the subsequent controller.

For any one controller at that quote, read off its padded occupancy vector. Use the following **analysis prior**, not an executable policy. In a pair with occupancies $l,r$ (cheap key first) put weights $b+x,b-x$, where
$$
x=\begin{cases} z/20,&l\le r,\\ -z/20,&l>r.\end{cases}
$$
Give a leftover weight $b$. These weights $\lambda_i$ sum to one and are at least $19b/20$. In particular $\lambda_i^2-d_i\ge0$. The best prior-average saving of an exclusive key is $\lambda_i^2-d_i$: the prior posterior shift on that tag is $Zu\lambda_i$. A padded stop or other action has nonpositive net saving and is also bounded by the credited key's nonnegative value. The prior-weighted regret is therefore at least
$$
1-\sum_i[\lambda_i d_i+q_i(\lambda_i^2-d_i)]. \tag{4}
$$
This applies to **every** assigned plan and every forecast, with the same source masses. The prior may depend on a proposed policy because a maximum is at least any weighted average. Prices were already fixed. No minimax interchange is used.

For one pair the subtracted contribution in (4) is
$$
(b^2-d/2+x^2)(l+r)+bd+(2bx+d/2)(l-r)-dx .
$$
If $l\le r$, the last two terms total at most $-bz^2/120$. If $l>r$, the coefficient of $(l-r)$ is $-bz/60$ and $l-r\ge z$, so the same bound holds. A leftover contributes at most $(b^2-d/2+z^2/400)q_i+bd/2$. Summing, using $sb=1$ and $mb\ge1/3$, the sum in (4) is at most
$$
b^2+\frac{z^2}{400}-\frac{mb\,z^2}{120}
\ \le\ b^2-\frac{z^2}{3600}.
$$
Thus every fixed finite catalogue has a strict gap, even if an arbitrary real-valued controller processes its output. In particular the uniform-source excess over the unrestricted diameter is at least $U/(3600N^2)$ when $N\ge s$. For $N<s$ the previous free quote already gives diameter $U$.

## 3. Rounding a fresh price-dependent allocation

Start from the exact strip (2) of [MODEL.md](MODEL.md). For any positive integer $M$, assign $\lfloor M p_i\rfloor$ tickets to each member. Distribute the remaining tickets, one each, to the members of **largest positive $p_i$**. This is not largest fractional remainder. There are enough positive members because each fractional part is less than one. For the resulting proportions $q_i$ and $v=1/M$,
$$
\sum_i q_i=1,\quad |q_i-p_i|\le v,\quad
q_i>0\ \Longrightarrow\ q_i\ge v,\ p_i>0,
\quad \sum_i(q_i-p_i)p_i^2\ge0.
$$
For the last inequality subtract a common cutoff between the promoted and other $p_i^2$'s. Each product of the centered score and its signed rounding error is nonnegative.

Give the assigned report amplitude $x_i=p_i^2/q_i$ on a positive cell. For $q=q_i>0$, $p=p_i$,
$$
q(2p^2-x_i^2)=p^3+3(q-p)p^2-\frac{p^2(q-p)^2}{q}
\ \ge\ p^3+3(q-p)p^2-2v^2p,
$$
because $p\le q+v\le2q$. For $q=0$, the right side is nonpositive and $p\le v$. Sum to obtain at least $b^2-2v^2$. Formula (3) then gives
$$
W_h-G_h\le1-b^2+4/M^2. \tag{5}
$$

**Whole-plan implementation, $M=K$.** Each ticket is one whole plan assigned to its member on both branches, with the option of stopping initially. This gives upper constant $16/N^2$ in normalized units and is formally checked end to end.

**Branch-cell implementation, $M=N=2K$.** Let $B=1-b^2+4/N^2$. If $\max_i W_i\le B$, stop at the root. Otherwise $B<1$ and $c<b^2$. Pair the $N$ tickets arbitrarily, put one pair on each of $K$ equal seed atoms, and orient each pair by the charge comparison in [MODEL.md](MODEL.md). The only remaining issue for (1) is a cell assigned to a member with $W_i=0$, since that branch must still pay for entrance.

For such a cell $p_i$ is minimal, so $p_i\le b$, and $x_i\le2p_i$. If $s\ge3$, $2b\le1-b$, whence $c<(1-x_i)^2$ as required. For $s=2$ and $N\le4$, $B\ge1$ already. For $s=2$ and $N\ge6$, write $p=p_i$. Since $p>0$ on an assigned cell, (2) gives
$$
\max_j W_j=2((1-p)^2-p^2)=2-4p>B,\qquad
p<5/16-1/N^2 .
$$
If $q_i\ge2/N$ then $p\le3q_i/2$ so $x_i\le3p/2<1/2$. If $q_i=1/N$ and $N\ge8$ then $p\le2/N$ and $x_i\le4/N\le1/2$. For $N=6$ the bound $p<41/144$ gives $x_i=6p^2<1/2$. Again $c<(1-x_i)^2$. This covers even non-dyadic uniform $K$.

A zero-value assignment therefore stops at its branch using the valid charge bound one, not a fictitious return of the entrance fee. All other assignments use the ordinary branch rule. Formula (5) holds with $M=N$, proving the claimed upper constant 4. The root choice is deterministic for these prices. If a read is made, one can wait for its receipt and then sample the index of one paired plan. For a uniform power-of-two source this consumes at most $r$ bits on the actual path, just as pre-sampling those bits would.

The estimate is a rate, not a claim that re-priced singleton keys are the worst list for every $s,K$. The separate [strict threshold](SUPPORT.md) matters when the numerical upper bound in (5) is at least one.
