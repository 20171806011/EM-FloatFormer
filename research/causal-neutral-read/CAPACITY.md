# All-price bounds and the memory ledger

Keep the [model](MODEL.md), so $\Delta=1-D/U$ is the uniform improvement over the trivial regret $U$, in units of $U$. For $1\le d\le M$ and $\rho>0$, let $P_d(a)$ and $A_d=M(M-d+d/(\rho(1-\rho)))$ be as in the [allocation frontier](FRONTIER.md). The special schedule is legal, so
$$
0\le\Delta\le P_d(a),\qquad
\Delta>0\ \Longrightarrow\ a<a_d=\frac{M}{d A_d}.
$$
The next two statements concern the full supremum, not just that schedule.

## First extra member: quantitative comparison

If $s=M+1$, then
$$
\boxed{\quad \tfrac{3}{64}P_1(a)\ \le\ \Delta\ \le\ P_1(a).\quad}
$$
Only the lower bound when $P=P_1(a)>0$ remains to prove. By Cauchy, for each positive-mass assignment $\sum_i1/q_i\ge s^2$, so $P\le1/(M+1)^2$. Fix $\gamma=P/4$. In particular $2\gamma<1/M^2$. The following deterministic choices depend only on prices, with the seed and physical outcomes used according to the chosen pattern.

* If $e_{\min}\ge\gamma/2$, stop for improvement at least $\gamma/2$.
* If all $e_i<2\gamma$, use the atoms and amplitudes attaining $P$ at the test schedule, now with the cheapest hitting sensors and cheaper orientation of [equation (1)](MODEL.md). The guaranteed gross credit minus neutral fees is still at least $P$ before entrance and sensor fees; those fees sum in expectation to at most $2\gamma$. Thus improvement is at least $P/2$.
* In the remaining case $e_{\min}<\gamma/2$ and $e_{\max}\ge2\gamma$. If at most $M/2$ members have deficit $<\gamma$, cover them by bypassing with cutoff $\lambda=\gamma$ and fill the spare cells with a minimum-deficit label. At least half the cell mass has gap $\lambda-e_i>\gamma/2$. By [equation (3)](THRESHOLD.md) improvement is at least $3\gamma/16$.
* Otherwise bypass with cutoff $\lambda=2\gamma$. There are at most $M$ active labels because of $e_{\max}$. More than half the cell mass must go to labels with $e_i<\gamma$, hence with gap $>\gamma$. Equation (3) gives at least $3\gamma/8$.

The minimum of these guarantees is $3P/64$. This stronger size comparison need not use only a single activated cell, unlike the [strict threshold construction](THRESHOLD.md). It does not prove the two optimizations identical.

## Several extra members: the correct scale

For $s=M+d$ and $1\le d\le M$,
$$
a<a_d/16\quad\Longrightarrow\quad\Delta>0
 \quad\Longrightarrow\quad a<a_d.
$$
This brackets the critical fee to within a universal factor; for $d=1$ the second condition is itself sufficient by the [exact proof](THRESHOLD.md). No assertion about the lower-bound endpoint for general $d$ is needed.

Put $\gamma=1/(4A_d)$, so $2\gamma\le1/M^2$. If $e_{\min}\ge\gamma/2$, decline. If not and at most $M$ labels have $e_i<\gamma$, the bypass construction at $\lambda=\gamma$ gives improvement at least $\gamma/(4M)$.

Otherwise activate all labels with $e_i<2\gamma$, of which there are $M+t$, $1\le t\le d$. Split exactly $t$ cells. Assign the $M$ unsplit or heavy atoms to the $M$ smallest-deficit members, all with $e_i<\gamma$, and the $t$ light atoms to the remaining active members, one each. The first group has total probability at least $1/2$. Here
$$
\sum_{\rm active}1/q_i=M(M-t+t/(\rho(1-\rho)))\le A_d .
$$
Use the report rule and orientation of [equation (2)](MODEL.md) with $\lambda=2\gamma$. The weighted gap is at least $\gamma/2$; the forecast penalty is at most $\gamma^2 A_d=\gamma/4$. The expected neutral fee is at most $ad/M$. Across all cases,
$$
\Delta\ge\min\big\{\gamma/(4M),\ \gamma/4-ad/M\big\},
$$
strictly positive under the claimed sufficient condition. Since $1/\rho\le1/(\rho(1-\rho))\le2/\rho$ and $\rho\le1/2$, the threshold scale is $1/(dM+d^2/\rho)$ uniformly, including rare fresh outcomes.

## How many old names?

In a fixed ambient menu let $C$ be the largest block size feasible with **some** common regret strictly below $U$, capped by $n$. Relabelling ambient histories preserves the price family. Restricting a working block to a subset preserves its controller and the informed benchmark (the ambient menu does not shrink). Therefore feasibility depends only on size and is downward closed. With a deterministic write the minimum number of old names for that strict goal is
$$
\lceil n/C\rceil .
$$
Necessity follows by the largest block; for sufficiency use a partition into such blocks and take the worst of their finitely many below-$U$ tolerances. If names use fixed-length binary storage take the ceiling of the base-two logarithm of their count. These figures do not include private index bits or temporary readout storage.

The following capacities are quoted before truncating by $n$:

* Bypassing always gives at least $M$. If $\rho=0$, the receipt contributes no new positive-mass atom and capacity is exactly $M$. Likewise if only two purchases fit per path. With the extra slot, no capacity exceeds $2M$, by the test schedule's coverage requirement.
* For $\rho>0$, $a_d$ decreases strictly in $d$. Thus $a\ge a_1$ gives exactly $M$ and $a_2\le a<a_1$ gives exactly $M+1$. At $0\le a<a_M/16$ capacity equals $2M$, including the zero-fee case. Intermediate capacities are bounded by the two implications above; the exact fee frontier for every $d>1$ over all price lists remains open here.
* At zero neutral fee even a very small positive $\rho$ doubles strict capacity, exactly as doubling the private seed size would without the probe. This is **not** a claim of equal margins or equal resource cost: the strict margin can vanish with $\rho$, and the probe consumes a separate measurement slot.

### Full-support example

Take $K=1$, $M=2$, $a=1/6$, $n=6$. At $\rho=1/2$, $a_1=1/5$ and $a_2=1/16$, giving capacity three and two names. At $\rho=1/4$, $a_1=3/19<1/6$, giving capacity two and three names. Both joint receipt laws are strictly positive and have identical fair one-read marginals; even **jointly** the pair carries no history or target information.

For the independent case $P_1(1/6)=1/60$ at $t=1$, so $\varepsilon=(1-1/1280)U$ is an explicit common tolerance for the two names. The correlated case needs three names even if one asks only for some $\varepsilon<U$; three names also suffice at this same tolerance by the bypass bound with $\lambda=1/M^2$. Forcing probe purchase on every entered gate in the independent case defeats the three-member improvement: with one index there is no random root entry, and on entry the test schedule gives at most $1/10-1/6<0$ at $t=2$. Optional activation avoids this loss.
