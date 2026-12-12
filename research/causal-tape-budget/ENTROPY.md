# The randomness ledger

The old name is deterministic. This page concerns an independent source available to the downstream controller, **not** a randomized encoder, not a tape shared with the old writer, and not the physical private-key tag itself.

## Entropy versus support

Entropy is in bits. Count the entropy of a discrete **controller** seed, conditioning on the public name and price list. If the law is selected per price, take the worst of those entropies. Let $s\ge2$ and $L=\lfloor s/2\rfloor+1$.

At the free private-key schedule every optimal policy has member masses $q_i=1/s$ by [the equality argument](TAPE.md#1-free-private-keys). A seed atom of weight $w$ contributes $w/2$ to each of two cells, hence $w\le2/s$. Entropy is therefore at least $\log_2(s/2)$. Equivalently: on that schedule the optimal key label is uniform after averaging over both controller and gate. A deterministic function of a discrete seed and one independent fair bit has entropy at most seed entropy plus one. This gives the same lower bound without counting the atoms. If different seeds are sampled after the gate, the analogous inequality is $H(\mathrm{key})\le1+H(\mathrm{seed}\mid R)$.

The price-dependent paired lottery uses at most $L$ atoms and entropy at most $\log_2 L$. Thus the least achievable worst-case entropy for fresh exact lotteries is sandwiched between $\log_2(s/2)$ and $\log_2 L$, a width of order $1/s$. These inequalities do not say a fair tape of $\lceil\log_2 L\rceil$ bits suffices. Nor do they imply exact entropy optimality at each individual price.

## A fixed countable source suffices

No fixed **finite** seed law can attain the all-price optimum. A countably supported seed can do so with finite entropy. For $L\ge2$ use nonnegative integers $j$ with probabilities
$$
w_j=\frac1L(1-1/L)^j .
$$
To implement any required target vector on $L$ whole plans, pad it with zero masses. Assign atom $j$ to a plan of greatest remaining demand. Before the assignment the total remaining demand is $(1-1/L)^j$, hence the largest individual demand is at least $w_j$. It never becomes negative. The residual tends to zero, so every plan receives exactly its prescribed mass. The remapping can depend on the public prices. The **source law** never does.

Its entropy is
$$
H=\log_2 L+(L-1)\log_2(L/(L-1))
\le\log_2 L+\log_2 e,
$$
by summing the geometric series and using $\ln(1+x)\le x$. This comparison charges the seed distribution, not the memory required to hold an unbounded integer or the work of deciding its destination.

## Fair bits and actual paths

For a fixed price list, an exact $L$-atom lottery can instead be sampled by partitioning $[0,1)$ into intervals of its required lengths. Read independent fair bits until the identified dyadic interval lies in a single target interval. Apart from probability-zero boundary paths this terminates, and the outcome has the exact probabilities. At depth $k$ at most $L-1$ dyadic cells can straddle an internal boundary, so
$$
\Pr(T>k)\le\min(1,(L-1)2^{-k}),\qquad
\mathbb E T\le\lceil\log_2(L-1)\rceil+2.
$$
The expectation follows by summing the tails; a single target needs no bits. Exact comparisons with the tariff-dependent interval boundaries are assumed. For a lower bound, a terminating fair-bit transcript has entropy equal to its expected length, since a leaf of depth $k$ has probability $2^{-k}$. At the free schedule the output key is uniform. Even crediting the gate as one additional random bit, expected private bits must be at least $\log_2(s/2)$. Thus the worst-price expected cost is $\log_2 s+O(1)$, whereas a **hard** bit ceiling of any finite size fails at some price.

For the strict threshold, paired exact lottery and branch-cell rounding upper bounds, the root choice can be deterministic for the given public prices. On entrance all two-branch assignments were already made in matched pairs, with one plan per atom. The controller may sample the index before the gate and retain it, or sample the same law only after seeing the realized bit and execute that branch's rule. There is no second charge for an unreachable branch. In the latter implementation no random state crosses the gate, although a realized index may be retained internally to select the sensor and forecast. A fair uniform $2^r$-seed needs at most $r$ bits to store the raw index, if it is kept, in addition to the old name. Such temporary storage is not old memory. The countable and variable-length examples have no analogous finite bound on their raw indices or sampling depth.

These comparisons concern the all-price thresholds and rates above, not equality of every fixed-price minimax value between controllers allowed or forbidden to randomize the root. The lower bounds even permit pre-gate randomization and retention of all its outcomes; the upper bounds do not rely on histories unseen by the controller.
