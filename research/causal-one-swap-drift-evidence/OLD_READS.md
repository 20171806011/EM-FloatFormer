# Acquisition appendix: $d$ old local reads, not a $d$-bit arbitrary sketch

Use the [same physical timing and menus](README.md), with a bank containing some exact pair inside every triple. Before the change and the task, $0\le d\le m$ noiseless old local reads are allowed, even adaptively. No other input about $x$ is available. All old outcomes may be retained. There are still only two late calibration reads. The adversary can choose any $(x,e,T)$ but does not see the random seed or its realized old addresses. These conditions matter.

Write $b=\max\{3/4,1-\epsilon\}$ and
$$
 p_j=\frac{\binom{m-d}{j}\binom d{3-j}}{\binom m3},\qquad
 z=p_0,\quad v=p_1+p_2,\quad u=p_3.
$$
An invalid binomial index gives zero. The exact minimax setting success is
$$
 \boxed{
 \frac u2+\frac{2v}{3}+z-(1-b)\max\{0,z-v/3\}.
 } \tag{A}
$$
The upper bound allows arbitrary retention of the old transcript; the matching construction needs only the $d$ port bits and a data-independent shared seed. The result does not bound the power of a $d$-bit encoder that first inspects **all** $m$ old bits. Nor does it allow a change chosen in response to hidden sample locations.

**Two upper certificates.** Use independent uniform $x$ and uniform triple $T$. Conditional on $T$, put mass $c$ on no change and $a=(1-c)/3$ on each in-task swap, with no off-task swaps for these priors. Take $c=1-b$ or $c=0$. Fix a controller tape. Give the controller any omitted old transcript, skip repeated old reads and pad with new sites to $d$ distinct ones. Each resulting leaf fixes those $d$ old bits and leaves every unqueried bit independent fair: the same specified answers force the same path. Thus conditional on the old leaf, the number $j$ of missing old bits in the task has law $p_j$.

* $j=0$. At $c=1-b$ the Bayesian upper bound is $b$. Each label has mass at least $c$, so a missing class costs at least $c$. A local first read can correctly cover at most three of these four states; a group first read with all four labels present gives at most $1-\epsilon$ by the unique-leaf argument. At $c=0$ use the trivial upper bound 1.
* $j=1$. The current setting law has three disjoint pairs of equally weighted atoms within each pair. The pair masses are $c+a,a,a$: no change and a change of the unobserved old bit produce the same uniform pair. At most four settings can be named by a taped two-read decoder, so the four largest atom masses total $c+2a$.
* $j=2$. There are two disjoint uniform quartets of masses $c+2a$ and $a$. Again the best four atoms total $c+2a$.
* $j=3$. All eight settings are uniform. Success is at most $1/2$.

The support bounds hold before any adaptive choices, irrespective of what each read can reveal. Summing and taking the smaller of the two prior bounds gives
$$
 \min\{bz+(1-b/3)v+u/2,\ z+2v/3+u/2\},
$$
which equals (A). No prior is required of the physical process.

**Matching randomized strategy.** Sample $d$ distinct old sites uniformly, storing their old values in a seed-defined order. Now the same $p_j$ applies to **each fixed task**; conditional on $j$ the missing positions in that task are uniform.

* At $j=3$ read two current bits and guess the third fairly.
* At $j=1,2$ read all missing positions and, if needed, one uniformly chosen known position to reach two reads. Use these current values directly. Default the remaining known site to its old value. Each in-task swap succeeds with probability $2/3$ after averaging the missing positions and probe choice. Every background state succeeds with probability 1.
* At $j=0$ the full-information strategy guarantees $b$ on every state using an exact pair and one local test, or the balanced local mixture. The active-only strategy queries two distinct task sites locally and defaults to a swap at the third, giving success 1 on active states and 0 on background. Assign the active-only strategy unconditional mass $r=\min\{z,v/3\}$ from the $j=0$ cases (conditional probability $r/z$ when $z>0$); use full information on the rest.

The active guarantee is $r+(z-r)b+2v/3+u/2$, and the background guarantee is $(z-r)b+v+u/2$. Their minimum is (A).

For $m\ge4,d=m-1$, (A) simplifies to $b-(4b-3)/m$. For $m=7,\epsilon=1/8$, increasing $d$ from 0 through 7 gives
$$
 1/2,\quad 4/7,\quad 13/21,\quad 23/35,\quad 7/10,\quad
 127/168,\quad45/56,\quad7/8.
$$

**Verification level.** This appendix is a written proof with [exact CPU checks](oracle.py), not a separate Lean theorem. The oracle independently optimizes the two-read physical Bayesian tree on the canonical task with $0,1,2,3$ hidden old positions, both priors and six noise rates (48 checks). It tests the mixture against both dual bounds for $m=3,\ldots,10$ and all $d$ (360 checks). Its Bayesian runs use all subsets of the three sites; the priors never change an external site, so a larger group has no extra effect, and unrelated old bits are independent of these inputs.
