# An exponential width bound with a lossless query tap

The frozen terminal text representation may preserve every query bit and still be expensive to use. This family separates distinct ReLU units in an untied bounded-depth terminal head from the new parameters required to use an existing recurrent host.

## Signed noncommutative transport

A prefix carries a phase bit $x\in\{-1,1\}$, followed by $n$ binary calibration commands $b_1,\ldots,b_n$. The answer is $x(-1)^{\sum b_i}$. One rank-one prefix injection writes $x$ to a value coordinate at a step with $k=e_1,\alpha=\beta=1$, giving physical row $xe_1^\top$. Without injection the physical row stays zero. The terminal frozen text tap contains

$$
c=\sum_{j=1}^n b_j 2^{-(n+1-j)}
$$

and constants only. A preceding frozen text register can compute $c_j=(c_{j-1}+b_j)/2$ with $c_0=0$. This is a lossless encoding of the word on a $2^n$-point grid. It is shared by the compared hosts.

For each $n\ge1$, set $a=2^{-1/(2n)}$, $\alpha=1$, $\beta=1+a<2$, and $R_k=I-(1+a)kk^\top$. Take $k=e_1$, $j=(\cos\theta,\sin\theta)$ with $\cos^2\theta=2a/(1+a)^2$ and $0<\theta<\pi/2$. Write $k^\perp,j^\perp$ for unit perpendiculars. Use four ordered frozen question microsteps with zero writes per bit:

| Bit | Ordered right-action word | Product |
|---|---|---|
| 0 | $R_k R_{k^\perp} R_j R_{j^\perp}$ | $+a^2 I$ |
| 1 | $R_k R_j R_k R_j$ | $-a^2 I$ |

Indeed $R_k R_{k^\perp}=-aI$. For $G=R_kR_j$, the determinant is $a^2$ and the trace is $-2a+(1+a)^2\cos^2\theta=0$. Cayley–Hamilton gives $G^2=-a^2I$. The commutator norm of $R_k,R_j$ equals $(1+a)^2|\cos\theta\sin\theta|>0$. Grouping the same factors of the second word as $R_k^2 R_j^2$ gives positive eigenvalues because a product of two positive definite matrices is similar to a symmetric positive definite matrix. This reordering cannot implement $-a^2I$.

Reading coordinate one gives exactly $x(-1)^{\sum b_j}/2$, a uniform classification margin. The physical state has dimension two. The new adapter parameter count is $O(1)$ and the frozen host executes $4n$ question microsteps. Each length uses a frozen gate and a constant-size dictionary depending on $n$. The finite orientation lookup admits a smooth realization by interpolating the key angles between distinct command tokens. A uniform logit approximation error below $1/2$ also implies correct signs.

## Theorem for untied ReLU heads

Give architecture III its **entire prefix bit** and its lossless scalar text tap $c$. Its logit difference is an affine-output feedforward ReLU function of $(x,c)$, with $D$ hidden layers of widths $w_1,\ldots,w_D$ and arbitrary real weights/biases. Under independent uniform prefix and query bits, classification error at most $\varepsilon<1/2$ implies

$$
2\prod_{h=1}^{D}(w_h+1)\ \ge\ (1/2-\varepsilon)2^n.
$$

At fixed error and fixed positive $D$, the largest width is $\Omega(2^{n/D})$. Even at arbitrary depth at least $n-O_\varepsilon(1)$ units are needed. Extra functions of the prefix alone can be supplied for free.

**Proof.** Fix the prefix sign with conditional error at most $\varepsilon$. All its derived features are now constants. On a scalar input line, each layer cuts each previous affine interval at most $w_h$ times, since each affine preactivation has at most one isolated zero; identically zero preactivations need no cut. The logit difference thus has at most $P=\prod_h(w_h+1)$ affine intervals. Its threshold label with a fixed tie rule changes at most $2P$ times along the sorted grid: inside each interval there is at most one change, with at most one additional change per boundary. Assign boundary points to either incident interval by continuity.

Pair consecutive grid indices $2i,2i+1$. They differ in just one bit and have opposite labels, including under bit-reversed temporal order. At most $\varepsilon2^n$ pairs contain a mistake. Every remaining pair forces its own label change. This proves the inequality. The total-unit bound follows from $1+w_h\le 2^{w_h}$.

## Resource accounting

The scalar query code uses $n$ fractional bits. If III receives the unpacked $n$ bits instead, parity can be computed from their sum with $O(n)$ ReLUs by interpolation on the integers. The lower bound concerns computation with the stipulated scalar representation. A terminal processor with the complete ordered query and $4n$ shared recurrent microsteps can replay the frozen computation. Tied parameters, arbitrary periodic primitives and unconstrained decoders are different cost models. The unit bound implies a distinct-parameter bound for ordinary untied heads charging at least one weight or bias per active unit.

For physical microsteps with both ideal and realized operator norms at most one, per-step spectral error $\delta$ changes the product by at most $4n\delta$ by telescoping. Thus $\delta<1/(8n)$ retains the physical decision sign with a unit prefix and exact final readout. The theorem gives a synthetic mechanism, with no fitted claim about the depth or precision of the Stage 8B host.
