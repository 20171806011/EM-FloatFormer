# A right continuation can restore a forgotten probability

## 1. General restoration result

Take the [finite decision tree](SIGNATURE.md) with nonempty action menus at internal nodes and $0<p_h(v)<1$ at every old node. Replace every old leaf with a subtree that

1. keeps the old entry forecast and verifier;
2. has zero individual optimal cost at free prices;
3. has the same economic signature for histories with the same entry forecast.

Then **two histories have the same economic signature in the extended tree iff all their original conditional forecasts and labelled action/receipt probabilities agreed**. Hard witness intersections are still a separate obligation wherever tested.

Indeed, free optimal cost is zero throughout the extended tree at old nodes, by always continuing towards a resolved leaf. Every original purchase therefore has $B_a=R_v>0$, and each original child has $U_{ao}=R_{vao}>0$. Every original probability is now exposed. Conversely, equal old forecasts give equal replacement signatures by condition 3; induction back up the old tree gives equal signatures. Interior forecasts are sufficient, not asserted necessary in every special case.

For an immutable bit take an optional priced perfect reference at each leaf. It reveals the same bit, without changing the earlier law. With a finite common menu one can duplicate this read under every action label at the new stage. For an exact nine-tag implementation, the distinguished tag signals 1; eight redundant tags split state 0 uniformly. All nine tags have positive probability at an interior forecast. To define the operator even for already certain inputs, use a dummy full-support draw at such an input and keep its known forecast. This convention preserves the three properties. The formal construction keeps the old witness predicate at every new stop.

## 2. Two fields with identical separate calibrations

A legitimately observed old record tells the writer a parameter $\lambda\in[-1,1]$ from a prescribed finite family. The new target $Y$ is a fair independent bit. A first paid read returns **one packet** with two labelled fields $U,V\in\{0,1,2\}$. Let $d=(1,-2,1)$, and define

$$
q_\lambda(i,j)=\frac{5+\lambda d_i d_j}{45},
\qquad p_{ij}=\frac{3i+j+1}{10}.
$$

The true channel can draw $Y$ first: conditional on $Y=1$ use probabilities $2q_\lambda(i,j)p_{ij}$; conditional on $Y=0$ use $2q_\lambda(i,j)(1-p_{ij})$. All entries are strictly positive. Row and column sums of $q$ are $1/3$. Because $\sum_i d_i=\sum_i i d_i=0$, the corresponding row and column sums of $q p$ do not depend on $\lambda$ either. At $\lambda=0$ the mean of the nine equally weighted forecasts is $1/2$, proving normalization. Therefore:

- Both labelled laws $(U,Y)$ and $(V,Y)$ are independent of $\lambda$.
- At **every** joint receipt the posterior is exactly $p_{ij}$, and the nine posterior values are pairwise distinct.
- The tagged joint law of $(U,V)$ does depend on $\lambda$; its centre probability is $(5+4\lambda)/45$. There is no claim that a complete labelled receipt law plus the corresponding posterior is insufficient.

The unconditional expected terminal Brier loss after the first read is

$$
\sum_{ij}q_\lambda(i,j)p_{ij}(1-p_{ij})=\frac{11}{60}.
$$

The perturbation cancels because the factor multiplying $d_i d_j$ is quadratic in $3i+j+1$: constant, linear, square and cross terms all have at least one vanishing factor. Thus the sole first purchase has free break-even price $1/4-11/60=1/15$. Without the later reference, its children have no further opportunity. All $\lambda$ have exactly the same signature. This is not a redundant-field trick: the posterior itself identifies the entire joint receipt.

**Minimal alphabet for this obstruction.** If one field has two values, take a fixed value of the other field. Its total probability and its joint mass with $Y=1$ give equations $a+b=m$ and $a p+b q=s$ for the two cell masses. Distinct cell forecasts give $p\ne q$, hence determine $a,b$ uniquely. Repeat for all columns, or transpose. A one-value field is even simpler. Thus with full support, distinct forecasts, matching labelled posterior maps and matching two separate field/target laws, both fields need at least three values to leave any ambiguity in the packet law. This is not a claim of minimality without the distinctness condition.

## 3. A fixed, strict price test

Append the optional reference. Every pair of distinct $\lambda$ now differs economically by the restoration result and the centre probability. For $\lambda=+1,-1$, charge $17/72$ for the first packet; the reference costs $1/8$ at the centre and 0 elsewhere. Both histories have the same individually optimal continuation after buying: always take the reference, since its price is below the conditional Brier risk. The effective comparison is

$$
\mathrm{stop}=\frac14,\qquad
\mathrm{buy}=\frac{17}{72}+\frac18\,q_\lambda(1,1)
=\frac14+\frac{\lambda}{90}.
$$

Hence the individual optima are $1/4$ and $43/180$. For these two histories take a common valid witness or trivial verification. One old name cannot signal $\lambda$ before the purchase. A deterministic rule incurs worst excess at least $1/90$, attained by always stopping (or always buying then using the optimal continuation). For any deterministic rule the **sum** of the two excesses is at least $1/90$. Averaging over an independent tape gives worst excess at least $1/180$ for randomization. Choosing those two fixed rules by a fair coin attains this bound. These are worst **individual regrets**, not differences between two minimax absolute costs.

All pre-purchase quotes and menus are identical across histories. The price difference across later branches is public and depends only on the real packet. Revealing the packet can give evidence about $\lambda$, but cannot retroactively change the first purchase decision.
