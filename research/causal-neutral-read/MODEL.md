# The observable interface

## Rules, chronology, and charges

A finite ambient set of $n\ge1$ old histories is written to immutable **deterministic** names. Fix one nonempty block $S$ with $s$ members. The common controller knows the menu, $S$, the physical law and the published prices, not the member $i\in S$. The informed controller additionally knows $i$. Both predict a fixed bit $Y$, fair for every $i$, with squared loss plus all incurred fees.

* Fix $0<u<1/2$, $U=u^2$. In the written proofs prices and savings relative to unconditioned squared loss $1/4$ are in units of $U$. All entrance fees $c_0$ and separate sensor fees $c_{r,j,b}$ may be arbitrary nonnegative real numbers and are posted together **after** the write. The neutral fee $a\ge0$ is a fixed resource parameter, not in that supremum. If it too were adversarially unbounded, the worst case would simply disable the extra resource.
* A private index uniform on $K\ge1$ values, independent of everything physical and the history, is available after the write. For $K=2^p$ this is exactly a budget of at most $p$ private fair bits, since unused bits can be padded. For other $K$ this is an abstract uniform source, not an assertion of exact simulation from $\lceil\log_2 K\rceil$ fair bits. No further randomizer, shared public seed, clocks carrying side information or old records. The index and intermediate observations may be retained until the forecast; this is **not** a bound on peak registers or the cost of a decision table.
* Stop immediately or pay $c_0$ to read a gate $R$. Given $R=r$, stop, directly take a final sensor, or **first** pay $a$ once to observe $B$, then stop or take a final sensor. A final sensor consumes its posted fee and ends sensing. Controller choices are deterministic functions of prices and the visible transcript, including the index. Immediate and intermediate stops can forecast $1/2$.
* One more available measurement and time slot are assumed when the neutral resource is enabled: at most three paid-or-free reads on a path, including the gate and final sensor. This is distinct from its price and activation probability. Under a two-read cap the extra receipt cannot precede a useful terminal measurement, and buying it only to stop is dominated. No delay-induced dynamics, wall-plug claim or unlimited retries.

For each $i,Y$ the potential receipt pair has the **same** law
$$
\Pr(R=r,B=b\mid i,Y)=\tfrac12\left[(1-\rho)\mathbf1_{b=r}+\rho\mathbf1_{b\ne r}\right],
\qquad 0\le\rho\le\tfrac12.
$$
Only $R$ is delivered at the first read. If purchased, $B$ is delivered by a new measurement with the stated coupling. Each bit marginally has one bit of entropy under forced access. Conditional on $R$ the second has entropy $H_2(\rho)$; it is independent at $\rho=1/2$, a duplicate at $\rho=0$. The purchased subsample need not have a fair marginal when purchases depend on $R$. What matters is the known conditional law at each available decision. In particular, the pair reveals **neither** truth **nor** old history, including conditional on the name. Target independence alone would not guarantee this: a read returning $i$ could be target-independent and yet undo the write.

At either branch the full ambient sensor menu consists of $(j,b)$ for every ambient history $j$ and bit $b$. A sensor hits member $i$ if
$$
L_i(r,j,b)=\mathbf1_{\{r=b,\ i=j\}\,\cup\,\{r\ne b,\ i\ne j\}}=1.
$$
Its sign $Z\in\{-1,1\}$ has kernel
$$
\Pr(Z=z\mid i,Y,r,(j,b),B)=\tfrac12+z(2Y-1)uL_i(r,j,b).
$$
The same kernel applies when $B$ is not bought. All sign probabilities are positive. There is no extra predictive dependence of sensor noise on $B$ at fixed $i,Y,r$ and action. Labels, not just unlabelled experiment capabilities, matter: $(i,r)$ hits exactly $i$ at branch $r$.

## Objective and elementary reduction

Write $J_i(P;c)$ for the expected **unnormalized** squared loss plus fees of a common policy. Integrate over index, truth and physical outcomes **before** maximizing over $i$. For fixed $K,\rho,a$, define
$$
D(S)=\sup_{c\ge0}\ \min_P\ \max_{i\in S}
  \left[J_i(P;c)-\min_{P_i} J_i(P_i;c)\right].
$$
The response may change with the entire posted list. The write may not. Reports can be clipped to $[0,1]$ and the finite set of discrete decision patterns then gives an attained minimum for each list. A tolerance $\varepsilon$ is inclusive: the requirement is $D(S)\le\varepsilon$. The strict-capacity question asks for **some common** $\varepsilon<U$, not a price-dependent improvement with infimum zero.

For a given member, the conditional sign is fair and the posterior mean given that sign is $1/2+ZuL_i$. Reporting $1/2+Zu x$ yields normalized gain $2xL_i-x^2$ before charges. The upper bounds also allow arbitrary two sign reports: for any prior over members, the prior-mean posterior forecast minimizes the mixture's squared loss, saving the square of its centered displacement divided by $U$. In particular the informed optimum never needs the neutral purchase: it merely mixes decisions already possible given $i,r$, at nonnegative additional cost.

Let $d_{ir}$ be the cheapest fee among sensors hitting $i$ on branch $r$. The normalized informed saving and its deficit are
$$
W_i=\left[\tfrac12\big([1-d_{i0}]_++[1-d_{i1}]_+\big)-c_0\right]_+,\qquad e_i=1-W_i.
$$
In particular $0\le e_i\le1$. If $G_i(P)=(1/4-J_i(P;c))/U$ denotes the common normalized saving, the quantity to make uniformly positive is
$$
\Delta=1-D(S)/U=\inf_{c\ge0}\ \max_P\ \min_{i\in S}\big(e_i+G_i(P)\big).
$$
Declining immediately proves $\Delta\ge0$. The Lean development instead uses unnormalized $W$ and net rewards and sums over equiprobable cells rather than averaging.

## Cells, conditional atoms, and a feasible orientation trick

When entering on every seed there are $M=2K$ equiprobable cells $(k,r)$ before the neutral decision. A chosen subset $T$ of size $t$ pays for $B$. Its expected neutral fee is $at/M$. An unactivated cell contributes a single atom of raw mass 1. An activated cell contributes atoms of masses $h=1-\rho$ and $\rho$ according as $B=R$ or not. Divide all raw masses by $M$ for probabilities. The selection of cells is made **without** knowing $B$. This accounting is not a license to toss any other coins.

An assignment labels each atom by a member whose sensor to take. Let $q_i$ be the probability assigned to $i$, and use amplitude $x_i\ge0$ on those atoms. Assume every assigned member satisfies $e_i<1/2$, so both informed branches are profitable and $e_i=c_0+(d_{i0}+d_{i1})/2$. Use the cheapest hitting sensor for the assigned label on the observed branch. Compare this pattern with the one obtained by interchanging both gate branches in each seed, including the paid-cell pattern and the assignments to match/mismatch outcomes of $B$. The atom masses are unchanged. The **average** entrance-plus-sensor fee of the two patterns is $\sum_i q_i e_i$. Choose the cheaper whole pattern deterministically after seeing prices. No fair draw between orientations is needed.

On each label's own assignments it receives the positive term $2x_i$; extra hits can only help. Hence
$$
\min_i(e_i+G_i)\ \ge\
 \min_i(e_i+2q_i x_i)-\sum_j q_j(e_j+x_j^2)-at/M. \tag{1}
$$
In particular, assigning exactly the active members $e_i<\lambda<1/2$ and choosing $x_i=(\lambda-e_i)/(2q_i)$ on them guarantees
$$
\sum_{\rm active} q_i(\lambda-e_i)
-\sum_{\rm active}\frac{(\lambda-e_i)^2}{4q_i}-at/M. \tag{2}
$$
If necessary, clip an amplitude above one to one **after** this lower estimate: the actual saving for either hit status cannot decrease. Both formulas are sufficient constructions, not restrictions on how an arbitrary controller can act.
