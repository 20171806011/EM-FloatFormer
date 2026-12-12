# A sharp one-read representation theorem

The arbitrary-depth result concerns how many **old names** an agent must write for a given physical tree. Here the inverse question is different: how many **public receipt labels** does an experiment need in order to realize a prescribed conflict graph?

## Restricted model for this theorem

For every nonempty finite vertex set $H$ and every finite receipt alphabet $O$, consider a single optional action from the root with nonnegative posted fee $c$. Conditional on each old history $h$, the same target bit $Y$ is fair before the read. The action does not change it. Its public outcome $o\in O$ has probability $q_h(o)$; the **informed** observer can recover $Y=v_h(o)\in\{0,1\}$ on that support. The map may depend on the old history, which the compressed controller no longer has. Equivalently

$$
\sum_o q_h(o)=1,\qquad q_h(o)\ge0,\qquad \sum_o q_h(o)v_h(o)=1/2 .
$$

These numbers define a fixed-bit experiment, not just two unrelated calibrations: sample the fair bit first and use
$\Pr(o\mid h,Y=b)=2q_h(o)\mathbf 1\{v_h(o)=b\}$.
Each conditional row sums to one. Allowed forecasts use Brier loss, proofs are automatic, the only options are root stop and pay-then-report. No other instrument, hidden tag or sequential coding is permitted in the receipt-count result.

The informed cost is $\min(1/4,c)$. At $c<1/4$ it must buy and predict perfectly; at $c\ge1/4$ it can stop with forecast $1/2$. Therefore two histories clash precisely when some tag is possible under both and has opposite answers. A fixed informed decoder is **not** presumed to work without its history. This is the conflict graph of one partially specified binary answer table.

## Exact alphabet criterion

For a finite simple graph $G$ on $H$, a signed cover on $O$ assigns each vertex and label an entry $0,1$ or blank, with two requirements:

1. In each column, every pair of opposite nonblank entries is an edge; the union of all these crossing pairs is exactly $E(G)$.
2. **Every row has at least one 0 and at least one 1.** A column may be one-sided.

**Theorem.** An experiment of the stated type on $O$ has exactly graph $G$ iff such a signed cover on $O$ exists.

For necessity, mark the positive-probability entries with their informed bit and leave the other entries blank. The clash test gives condition 1. Fairness gives condition 2. For sufficiency let $n_{h,b}$ count the row's entries of sign $b$. Give each such tag probability $1/(2n_{h,b})$ in that row and give blanks zero mass. The resulting row is normalized and fair and realizes exactly the prescribed graph. Thus minimizing over alphabets is precisely minimizing the signed column count, not the number of old memory names.

Let $\operatorname{bc}(G)$ denote the minimum number of complete bipartite subgraphs whose edge union equals $E(G)$. These are covers, not partitions; within-side edges in $G$ are irrelevant. Let $\tau(G)$ be the minimum alphabet size in the restricted model. Then

$$
\operatorname{bc}(G)\ \le\ \tau(G)\ \le\ \operatorname{bc}(G)+2 .
$$

Every two-sided column is a biclique, giving the lower bound. Conversely orient each biclique of a minimum cover and put its two sides in one column, blank elsewhere. Append two constant columns, one all zero and one all one. They add no crossings and supply both signs to every row. This also realizes **every** finite simple graph: for example the stars centered at the vertices already form a biclique cover. The nontransitive pair relation is not limited to one special collision pattern.

## Separation and sharpness

- **Two names, $m+2$ labels.** Take $m\ge1$ disjoint edges and one isolated vertex. Each two-sided column can cover at most one edge: endpoints of two distinct matching edges in one column would create a cross-edge between them. No isolated vertex can appear on either side of any such column. The isolate needs both signs and therefore at least two further columns. Hence $\operatorname{bc}=m$ and $\tau=m+2$. The graph is 2-colorable and has an edge, so the agent needs exactly two old names, one bit, in every realization. The growing label count concerns the sensor output, not the retained history.
- **The lower bound can also be attained.** For $K_5$ every pair must differ on a jointly specified bit. Two columns cannot separate five rows even if blanks are completed arbitrarily. The five distinct rows $110,011,100,010,001$ on three tags have both signs and give all crossings. Thus $\operatorname{bc}=\tau=3$, while the encoder needs five names.
- **An intermediate gap.** $K_2$ has $\operatorname{bc}=1$ but needs two tags, attained by rows $01,10$.

The two extra labels are the worst-case cost of ensuring that every old history can produce either target value. The statement is neither an alphabet bound for arbitrary noisy posterior experiments nor a claim that optimizing the physical kernel is free in a deployment.
