# When the location of randomness changes the memory law

**A finite binary experiment with a sharp private-write threshold and a shared-seed reliability law.** Even after fixing the sensor, read count, some allowed error and the number of late states, it matters whether randomness is available when the old record is written, and whether the update and final reader have access to the *same* random choice. We price these as different contracts.

### Contract

The old record is $(i,x)$ with row $i\in[r]$, $r\ge3$, and arbitrary word $x\in\{0,1\}^d$, $d\ge1$. After locking the old record into at most $K$ states, the agent must announce $i$ **exactly**. A challenge $u\in[d]$ is then shown once. Only the old state and $u$ are available for the update into **two** late states. The last reader sees just this one-bit state. It selects **one** physical address. Of the $r+2$ addresses, only $A_i$ and $B_{x_u}$ return the fresh target bit $b$; all others give the same erasure. Either bit is possible at every $(i,x,u)$. Risk is the maximum over $(i,x,u,b)$ of the probability of a wrong final bit; task inputs are fixed independently of the random tapes. A challenge can depend on the exact public row, not on the tapes. There is no prior reply, register residue, event label, or timer channel at readout.

Use fresh independent private coins at each allowed stage. **Fixed write** prohibits randomization of the old encoding; it does not prohibit random update, address selection, or final guessing. **Private write** also allows randomized old encoding, with no access to its random tape after the cut. **Shared seed** adds an independent seed that can be consulted again for free. This is a strictly different interface. A system which physically stores that seed must account for it. Width is the alphabet size; fixed bits are the ceiling of its base-two logarithm. Local computation, probability precision and fixed tables are not priced.

For a given context the success-address probability $H$ is independent of $b$. The sum of the errors on the two bit values is at least $1-H$ because the miss transcript does not depend on $b$. Exact decoding on a hit and an independent fair guess on a miss equalize the two errors to $(1-H)/2$. Thus attaining risk below $1/4$ is exactly the problem of hitting with probability **strictly above** $1/2$ at every context.

## 1. Sharp thresholds

For $r\ge3$ the **fewest early states** admitting worst error strictly below $1/4$ are

| Information contract | Early states needed |
|---|---:|
| Fixed write, later private coins | $1+(r-1)2^d$ |
| Private write and private coins thereafter | $1+(r-1)(d+1)$ |
| Uncharged shared random source, $r=3$ | $3$ |

Fewer than $r$ early states cannot support the mandatory row. At any width from $r$ up to but excluding the first two thresholds, the corresponding optimal error is exactly $1/4$: use a uniformly random column. The private-write threshold is about a **strict** improvement, not a fixed positive margin at logarithmic memory. For instance, $r=3,d=32$ gives 67 early states (7 bits) with a guaranteed error $63/254$, only about 0.002 below $1/4$.

### Converse

The two terminal labels induce two distributions over addresses. If the update sends the second label with probability $p$, let $H_{ic}(p)$ be the hit probability when the correct ports are $A_i,B_c$. Each function is affine in $p\in[0,1]$. For different rows and opposite columns the two successful sets are disjoint:
$$
H_{ic}(p)+H_{j,1-c}(p)\le1\qquad(i\ne j).
$$
Call a row easy if at some common $p$ both columns have hit probability greater than one half. There can be **at most one** easy row in a successful system. If two such rows $i,j$ have witnesses $p_i,p_j$, choose a third row $k$ with a successful column-0 witness $p_k$. Consider the three affine functions $H_{i1},H_{j1},H_{k0}$. At its own witness each is strictly above half and at the other two it is below half, by disjointness and both-column success at $i,j$. The middle witness lies between the others, so its function cannot do this. Equal witnesses also give an immediate contradiction.

Since the early answer is exact, used early modes for distinct rows are disjoint. In a non-easy row a deterministic write must be injective in $x$: if two words share a mode, a differing coordinate forces a common $p$ to serve both columns. This costs $2^d$ modes per such row.

For a private randomized write, each early mode $e$ gives a vector $v_e$ of $d$ probabilities of transmitting terminal label 1, one per challenge. Associate the vector
$$
z_e(u)=H_{i1}(v_e(u))-H_{i0}(v_e(u)).
$$
Because the encoder's private selection is made **before** the challenge, the same mixture weights over $e$ apply at every coordinate. By affinity the resulting mixture of $z_e$ must have the signs of the requested word (positive for 1, negative for 0): the correct column is above half, the other cannot be. The convex hull meets every open orthant. Any proper affine hyperplane misses at least one such orthant: evaluating its nonzero normal on matching and opposite signs gives opposite strict signs. Therefore there must be at least $d+1$ modes. Add the one possible exceptional row's mandatory mode to obtain the claimed lower bounds.

### Constructions

Choose one special row $k$. In terminal mode $c$, request $A_k$ with probability $a$ and otherwise $B_c$.

* With a fixed write keep only the row on $k$, transmit a fair label there, and keep the full word and transmit $x_u$ on other rows. Taking $a=1/3$ gives hit probability $2/3$ for every context.
* With a private write use $a=1/(4d-1)$. Again use one early mode and a fair label on $k$. For each other row draw a uniform coordinate $v$ when encoding. If $x_v=1$, keep $v$; otherwise keep a blank. These are $d+1$ symbols per row. When challenged at $u$, send 1 if the old symbol is $u$, and otherwise send 1 with probability $(d-1)/(2d-1)$ using a *fresh* coin. For either $x_u$, the correct column is selected conditional on using a column with probability $d/(2d-1)$. All rows have hit probability $2d/(4d-1)$, so the guaranteed error is $(2d-1)/(2(4d-1))$.

**Stronger fixed-write boundary.** If desired error is strictly below $1/6$, a fixed write requires **all $r2^d$ states**. For a row $i$ choose two other rows $j,k$. The obligations $(j,0)$ and $(k,1)$ each require a hit above $2/3$. Each affine function must be above $2/3$ at some endpoint $p=0$ or $1$, necessarily opposite endpoints by disjointness. At either endpoint one of the two $i$-hits is then below $1/3$; the other is at most one. Their sum is at most $4/3$ throughout the segment by affinity. Two distinct words in row $i$ therefore cannot be merged. Encoding everything and sending the correct column gives zero error. This proves the full fixed-write width profile, including the jump at $1/6$.

## 2. Only three early states: what is the shared seed worth?

Take $r=K=3$. Let $p_*$ be the largest atom of any finite seed independent of the inputs, available at least to the update and final reader. Independent private coins remain free. Then the exact minimax error is
$$
\boxed{\max\{1/6,\ p_*/4\}.}
$$

**Lower bounds.** Condition on the largest atom. The private threshold leaves some input with hit at most $1/2$; on this *same* input, even perfect success under all other atoms leaves miss probability at least $p_*/2$. Separately fix all coins. With exactly three early states an exact row answer rules out dependence on $x$. At each fixed challenge, each of the three rows chooses one of two addresses. Among the six row/column pairs at most four are hit: two row ports cover four; a row and a column cover four; two column ports hit at most one column for each row because the choice cannot depend on $x$. Uniform $(i,x,b)$ therefore incurs at least $1/6$ average error. Averaging over all tapes preserves this lower bound on the worst input.

**Upper bounds.** If $p_*\ge2/3$, on that atom serve one designated row with certainty and the other two via a fair random column. Otherwise serve those other two rows with certainty. The three hit probabilities are $p_*,1-p_*/2,1-p_*/2$. If no atom exceeds $2/3$, group atoms into an event of mass $p\in[1/3,2/3]$ and its complement. A single intermediate atom suffices, or accumulate smaller atoms until first crossing $1/3$. On the event realize row hit rates $(1,a,1-a)$; off it realize $(b,1-b,1)$, where
$$
a=\frac{1}{3p},\qquad b=\frac{2/3-p}{1-p}.
$$
Each vector uses one label for the certain row and the other for a lottery between the other rows. All rates average to $2/3$. One shared *fair bit* suffices to reach $1/6$; no initial encoder access to it is needed. Counting this bit against the late register would change the comparison.

## 3. Free shared randomness: exact finite distortion formula

Keep $r=3$ and let $K\ge3$ vary. Here the independent shared seed is unrestricted and available at **all** stages. Write
$$
D_d(k)=\min_{1\le |C|\le k}\sum_{x\in\{0,1\}^d}
             \min_{z\in C}d_H(x,z).
$$
The exact worst error equals
$$
\frac12\min\left\{\frac13,\
    \frac{\min_{k_i\ge1,\ \sum_{i=1}^3 k_i\le K}\sum_{i=1}^3 D_d(k_i)}
         {3d\,2^d}\right\}.
$$

**Lower bound.** Use uniform independent row, word, challenge and bit, then fix all random choices, including contingent private ones. For almost every fixing all row announcements are exact over the finite input set. If the terminal dictionary does **not** contain both columns, even an omniscient choice between its two addresses can cover at most four of six uniform row/column pairs. The conditional mean error is at least $1/6$. If it contains both columns, each early mode specifies a binary response vector, and each row has its own set of $k_i$ such vectors. The number of address misses summed over all words and challenges in that row is at least $D_d(k_i)$. Each miss contributes mean error $1/2$ under the independent bit. These are lower bounds on the **whole** conditional mean for each type of fixing, so the smaller bound applies to every mixture. In particular there is no loss of a factor of three from selecting one row per seed.

**Achievability.** Randomize the served pair of rows uniformly for the first term. For the second use optimal codebooks and nearest words, a uniform cyclic permutation of the rows, a uniform cyclic shift of coordinates, and an independent uniform XOR mask. The transformed row, word and challenge are jointly uniform for each fixed input. The public answer is the original row (invert the permutation). At update, recover the predicted transformed coordinate and undo the corresponding mask bit **before** discarding the challenge. Transmit only the predicted actual column. Guess fairly on misses. The resulting pointwise error equals the mean formula. The independence of the seed from task inputs and the lack of an adversary who sees the seed before selecting its challenge are essential.

## 4. Fixed tolerated error: how many early bits per challenge?

For $r=3$ and fixed $0<\varepsilon<1/4$, let $B_d$ be the minimum early bits to achieve worst error at most $\varepsilon$. Write $h_2$ for binary entropy, $R=1-h_2(2\varepsilon)$.

| Contract | Early bits as $d$ grows |
|---|---|
| Deterministic old write, later private randomness | $d+O(1)$ |
| Independent private randomness including the write | $dR+O_\varepsilon(\log d)$ |
| Free shared seed, $\varepsilon<1/6$ | $dR+O_\varepsilon(\log d)$ |
| Free shared seed, $\varepsilon\ge1/6$ | exactly 2 |

**Converse for private coins.** In a *fixed terminal mode*, at most one row has the sum of its two hit probabilities above 1, by adding the two crossed disjointness inequalities. Of three rows at least one has sum at most 1 in **both** modes. For that row, given a mode, guess column 0 with probability equal to its column-0 hit rate, and 1 otherwise. This binary guess dominates both hit rates. The old register thus gives a random access code with bit error at most $2\varepsilon$ on every challenge. With uniform independent word $X$ and early message $M$, the coordinate Bayes errors $e_u$ have mean at most $2\varepsilon$. Consequently
$$
\log_2 K\ge I(X;M)\ge d-\sum_u h_2(e_u)\ge d(1-h_2(2\varepsilon)).
$$
The middle step follows by bounding conditional entropy by the sum of its coordinate conditional entropies and applying the binary error bound to each. This argument uses fresh stage coins, not a hidden shared tape.

**Converse for free shared coins below $1/6$.** The exact formula of §3 requires the three-row average normalized distortion to be at most $2\varepsilon$, so *some* row's normalized distortion is at most $2\varepsilon$ (not $6\varepsilon$). Equivalently fix a deterministic tape with total uniform mean error at most $\varepsilon$; it must have both column ports and thus quantizes *all three* rows. Apply the same entropy bound to that row's codebook of size at most $K$. At $1/6$ the pure row strategy becomes available and this implication fails.

**Private-coin upper bound, including the seed index.** For large $d$ let $t=\lfloor2\varepsilon d\rfloor-1$, and let $V$ be the volume of a binary Hamming ball of radius $t$. A cover by at most $\lceil(1+d\ln 2)2^d/V\rceil$ centers exists: draw centers uniformly, then the expected uncovered count is below one. The binomial volume estimate (or Stirling's formula on the $t$-th shell) gives log size at most $dR+O_\varepsilon(\log d)$. Use a nearest-center code. A uniform random shift and XOR mask as above yield per-coordinate mean miss probability at most $t/d$ for each input. Draw a table of $2d^3$ independent such transforms offline. Hoeffding's inequality and a union bound over the $d2^d$ word/challenge pairs put the probability that any table mean exceeds $t/d+1/d$ at most $d2^d e^{-4d}<1$. Fix one good table as part of the design. At write time use a **private** uniform random transform index and store that index **inside the early message** with the row and center. At update, invert the challenged bit and send only its predicted physical column. The terminal stage needs no shared seed. This accounts for $O(\log d)$ extra early bits, and the error is at most $\varepsilon$ pointwise. No practical table-construction time bound is asserted.

These arguments use classical communication and source coding ideas; compare [Paturi–Simon](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/PaturiSimon_1986_jcss.pdf), [Ambainis et al., classical random access codes with shared randomness](https://arxiv.org/abs/0810.2937), and [Shannon on source coding with a fidelity criterion](https://gwern.net/doc/cs/algorithm/information/1959-shannon.pdf). We make no priority claim for the geometry, entropy bound, random access reductions or symmetrization.

## Checks

**36 Lean statements.** The file formalizes the two-mode affine hit abstraction under disjoint crossed obligations, the one-exception argument, the full-dimensional orthant bound and both finite width converses for strict improvement over $1/4$. It verifies the witness probabilities, valid write lottery, affine mixing, equalized conditional hits, the stricter fixed-write collision obstruction, the ordinary-row domination step, the six-pair bound for fixed three-state encoders, and the heavy-atom and seed-clustering identities. The translation from physical randomized protocols to these hypotheses, assembly of the probability mixtures, complete shared-distortion minimax identity, and entropy/covering asymptotics are **written arguments**, not end-to-end Lean theorems.

Python uses integers and exact fractions: 4,900 reader-law pairs on a small probability grid; 110,604 input/challenge/bit checks of the private construction; 4,844 seed distributions; and all 65,808 nonempty binary codebooks through $d=4$. It verifies the equalization at all 82 budgets through saturation, with 1,815,696 seed/input pairs. These are synthetic checks, not measurements or numerical optimization of a deployed system.

Reproduce with Python 3.10+, Lean 4.36.0 (611c117), mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and its matching library path:

```bash
python3 -B replay.py | cmp - EXACT.json
lean --trust=0 -DwarningAsError=true -o Private.olean Private.lean > actual-axioms.txt
cmp actual-axioms.txt LEAN.txt
LEAN_PATH=".${LEAN_PATH:+:$LEAN_PATH}" leanchecker Private
sha256sum -c SHA256SUMS
```
