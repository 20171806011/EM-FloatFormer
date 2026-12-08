# Reduction for the three moving queries

Take $T_t=z-tF(s)$, $F(s)=s+e^s$ and queries $0,\sigma,1$. The state has bounded joint density on $[0,L]^2\times[0,1]$, $L=\log 2$. Put $r=\sigma^2$, $\varepsilon=r^2$ and $n=1/\sigma$. Integers rounding $n$ upward give the same scale. The single observation at query $t$ has mean $w_t=v-a_ts$ and variance $\sigma^2$ with $0\le a_t\le1$. The encoder sends its message before $t$ is revealed.

Each query's mean squared error is at most $r^2$. In the joint law of independent protocol seeds and source, retain the states whose conditional MSE over fresh noise is at most $24r^2$ at all three queries. Markov and the union bound retain at least $7/8$ mass. Fix a seed and message to describe the geometry. Clip the readers to the bounded target interval. For a retained state and $|y-w_t|\le b\sigma$, the mean readout $g_t(y)$ under $N(y,\sigma^2)$ satisfies
$$
 |g_t(y)-T_t|\le \sqrt{24}\,e^{b^2/2} r .
$$
The likelihood ratio of $N(y,\sigma^2)$ to $N(w_t,\sigma^2)$ has second moment $e^{(y-w_t)^2/\sigma^2}$. Integrate the error and use Cauchy–Schwarz. The same midpoint can compare two states at one query when their means differ by $O(\sigma)$. Independent readout randomness may be included in the seeds or averaged conditional on the observation.

**Sensor bins and their mass.** Use half-open bins of width $\sigma$ for the three means, with integer indices $i,j,k$ at $0,\sigma,1$. The support intersects $O(n)$ bins per query. Two retained states of a given near-bin pair $(i,j)$ have $O(r)$ differences in both $z$ and $z-\sigma F(s)$, by comparison at the respective midpoints. Thus their $F(s)$ separation is $O(r/\sigma)=O(\sigma)$, and so is their $s$ separation since $F'\ge2$ on the source interval. Their far means $w_1=w_0+(a_0-a_1)s$ then differ by $O(\sigma)$, so their $z-F(s)$ separation is $O(r)$. Together with the $z$ bound this improves the $s$ diameter to $O(r)$. Now the $z$ diameter is $O(r)$ and the $w_0$ diameter is at most $\sigma$. The shear from $(s,v,z)$ to $(s,w_0,z)$ has determinant one. The mass of one bin pair is at most $C\sigma r^2$.

Write $d_0=a_\sigma-a_0$ and $d=|d_0|$. If $d\le\sigma$, fixing just $i$ already gives an $O(\sigma)$ diameter at $w_\sigma=w_0-d_0s$, using the bounded $s$ interval. The same two-stage comparison and shear give $C\sigma r^2$ mass per primary bin. Such a message has total retained mass at most $C r^2$.

**Graphs when $d>\sigma$.** Partition the retained states by the auxiliary height $q=\lfloor z/\sigma\rfloor$. Put a single edge $(i,j)$ in a bipartite graph $G_q$ when a state in band $q$ realizes these two bins. Use the physical integer labels, translated by a fixed common lower bound if natural indices are needed. The sum $A_q$ of the numbers of participating rows and columns satisfies $\sum_q A_q\le Cn$. Indeed an $i$-midpoint determines $z$ within $O(r)$. A $j$-midpoint determines $z$ up to the range of $\sigma F(s)$ plus $O(r)$. Either label can occur in only $O(1)$ bands.

For fixed $(q,k)$, the $z$ span is at most $\sigma$ and the $z-F(s)$ span is $O(r)$ by the far midpoint. Hence $s$ varies by $O(\sigma)$. Because $w_1$ spans only $\sigma$, both near means also span $O(\sigma)$, leaving $O(1)$ possible near pairs. It follows that $E_q=|G_q|\le Cn$. Within a square of side $B\ge1$ in integer near indices, the witness means $w_0,w_\sigma$ have spans $O(B\sigma)$. Their difference $d_0s$ bounds the $s$ span by $O(B\sigma/d)$ and $w_1=w_0+(a_0-a_1)s$ gives the same bound for the far mean. Only $O(B/d)$ far bins occur. The fixed-$(q,k)$ bound yields at most $CB/d$ edges of $G_q$ in the square. A single-bin tile has at most one edge by simplicity.

**Rectangle product.** At each edge let $s_{ij}=(y_i-y_j)/d_0$ for the near-bin midpoints. It differs from the witness $s$ by at most $\sigma/d<1$. Subtract the two near target estimates and use bounded $F'$ on $[-1,L+1]$ to get
$$
 \left| F(s_{ij}) - \frac{g_0(y_i)-g_\sigma(y_j)}{\sigma} \right|
 \le C(r/\sigma+\sigma/d)\le C'\sigma/d .
$$
Over four edges of a rectangle the alternating sum of the readout labels vanishes. Orient the independent increments from the smallest nominal argument $s_*$; the four arguments become $s_*,s_*+X,s_*+Y,s_*+X+Y$ with $X=|i-i'|\sigma/d$ and $Y=|j-j'|\sigma/d$. Up to an overall sign the alternating sum of $F$ is $e^{s_*}(e^X-1)(e^Y-1)\ge e^{-1}XY$. The four error bounds give $|i-i'||j-j'|\le Cnd$, including zero-length sides. The rectangle bound, the window bound and $E_q\le Cn$ persist under edge deletion.

Summing the bin-pair mass bound over bands can only overcount. All constants above are independent of the message, the independent seeds and the legal action schedule; the single-message bound can therefore be summed over the alphabet and integrated over the seeds to cover the retained mass.
