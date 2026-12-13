# What the support test rules out

## Three histories, no canonical partition

A known history and a single receipt determine a fair unchanged bit. Each nonblank entry in a row occurs with probability $1/2$ and gives the indicated bit; a dot has zero probability. Proofs are automatic.

| History | Tag $x$ | Tag $y$ | Tag $z$ |
|---|---:|---:|---:|
| $A$ | 0 | · | 1 |
| $B$ | · | 0 | 1 |
| $C$ | 1 | 0 | · |

For any quote, $A,B$ can share a name, as can $B,C$. But $A,C$ disagree at $x$, which matters at every fee below $1/4$. Thus the two minimum partitions $\{A,B\}\mid\{C\}$ and $\{A\}\mid\{B,C\}$ are incomparable. This is a minimal nontransitive example in number of histories. Two receipt labels could not suffice for this fair perfect-read separation, since both would be required in each row, forcing compatibility to be row equality. Three do suffice.

## An impossible receipt may be economically observable

The target is fair and fixed. A first purchase at $x$ returns 0 with probability $q$ and 1 otherwise, independent of the bit. On either receipt, a second purchase perfectly reveals the bit, at fees $y_0,y_1$ respectively. Compare $q=0$ with $q=1/2$.

All informed root forecasts, free savings and reached conditional forecasts at common words agree. But set $x=3/16,y_0=1,y_1=0$. The first history strictly buys at the root, paying $3/16$ in expectation. The second would pay $3/16+(1/2)(1/4)=5/16$ if it bought, so it strictly stops for $1/4$. The first history need not make any report on receipt 0, but the **possibility of charging a continuation there** separates the histories at the root. Equalizing the two later prices would remove this particular test.

A deeper version in [the oracle](oracle.py) reaches a final experiment with probability $s r$ through two successive intermediate gates. Three calibrations use $(s,r)=(1/2,1/2),(1/4,1),(1,1/4)$. The product is always $1/4$. Paying the second fee with different probabilities still matters. For example at a free final perfect read and second fee $1/16$, the first two calibrations give net savings before the root fee $1/32$ and $3/64$ respectively. A root fee between them separates the two. Terminal path mass alone is not the price response.

## Where a third history really matters

Keep the same fair bit and use one perfect read. Give the three tags terminal meanings $(0,0,1)$ in every history, with row probabilities $(q,1/2-q,1/2)$. For histories $A,B,C$, take $q_A=q_B=1/2$, $q_C=e$ with $0\le e\le1/2$. The first tag alone has a verification constraint. Its respective proof menus are

$$
\{0,1\},\quad\{0,2\},\quad\{1,2\}.
$$

For $e=0$, just $A,B$ can see that tag, so proof 0 works. For **every** $e>0$, all three need the first-tag report under a fee below $1/4$. Every pair has a common proof and the triple has none. Two names suffice and one fails. This needs at least three histories for pairwise but not joint compatibility, and at least three proof symbols: with at most two, an empty total intersection of nonempty menus already gives two conflicting singletons. The oracle uses $e=0,1/128$. This jump concerns hard validity; it is not a lower bound on approximate risk as $e$ tends to zero.

## Why all independent prices matter

A separate negative control uses **only a single fixed quote**. Take three histories and three purchases. In history $i$, purchase $i$ returns a fair receipt independent of a fixed fair target. Each other purchase reveals that bit with the same binary label convention. Each purchase costs $1/8$. Stop costs $1/4$. Each pair can buy the single purchase good for both and achieve $1/8$, but there is no first move optimal for all three. This higher-order failure needs no proof constraint and no support hole. It is outside the theorem: independent repricing could isolate a purchase good for one member and unhelpful for another, violating pairwise compatibility across **all** prices already.
