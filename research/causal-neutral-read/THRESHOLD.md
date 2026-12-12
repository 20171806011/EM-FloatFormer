# The exact first-extra-history threshold

Use the [model](MODEL.md). Suppose $s=M+1$ and put $h=1-\rho$. Define
$$
\tau=\begin{cases}
1/(M-1+1/\rho+1/h),&\rho>0,\\
0,&\rho=0.
\end{cases}
$$
Then $\Delta>0$ if and only if $a<\tau$. The following direct argument avoids assuming that the most restrictive price list for **positive** improvement also minimizes its **magnitude**. The proof up through the strict threshold is mirrored at the policy level by `Gate.switched_probe`.

## A single test schedule

Set the gate price to zero. At branch $r$ make just the exclusive keys $(i,r)$ for $i\in S$ free, and price every other sensor at one. Thus $W_i=1$ for all $i$. A priced action can never save more than its fee, and a stop saves at most zero. Replace either by a free exclusive key with forecast $1/2$, preserving any prior probe fee. Fill a skipped entrance by two bypass cells with zero saving. This dominates the old policy member by member, with unchanged activation count. The converse is executable: assign a free exclusive key to each available atom. It follows that allowing arbitrary root and later stops cannot evade this test.

For an assignment with probabilities $q_i>0$ for every $i$ let
$$
A=\sum_i1/q_i,\qquad \pi_i=1/(A q_i).
$$
Under the analysis prior $\pi$ on histories, the sensor on an atom labelled $i$ has centered posterior $Zu\pi_i$: the selected atom has no history information and the sign is marginally fair for every member. The prior-average normalized gross saving is at most $\sum_i q_i\pi_i^2=1/A$, hence so is the worst member's. Using amplitudes $x_i=\pi_i$ attains exactly $2q_i\pi_i-\sum_jq_j\pi_j^2=1/A$ for **each** member. If a label has no mass then the optimal common gross saving is zero, by focusing on the missing member and forecasting $1/2$. Subtract $at/M$ in both cases. This is a dual argument for a given assignment; it never allows the controller to see a prior draw or re-randomize.

## Necessity, including the fee tie

If $\rho=0$ or $t=0$, at most $M$ labels have positive mass. For $\rho>0$:

1. With $t=1$, all $M+1$ atoms must be assigned bijectively to give positive gross saving. Their raw masses are $M-1$ ones, $h$ and $\rho$, so $1/A=\tau/M$. The net improvement at this activation count is precisely $(\tau-a)/M$.
2. With $t\ge2$, choose a label missed by the $M$ bypass or heavy atoms, and put prior weight $\beta=1/(1+2\rho M)$ on it and weight $\xi=2\rho\beta$ on each other member. These sum to one and $\xi\le\beta$. In raw cell units (multiply savings by $M$) the prior upper bound on gross saving is at most
   $$
   M\xi^2+t\rho\beta^2
   \ \le\ \frac{t\rho}{1+2\rho M}\ \le\ t\tau.
   $$
   The first inequality uses $t\ge2$ and the second $1/h\le2\le M+1$. We have only **overestimated** the heavy mass by counting each heavy atom as a full unit.

Thus if $a\ge\tau$, at that one schedule no policy improves on regret $U$, including at equality. Immediate stopping always gives regret at most $U$.

## Uniform sufficiency across all posted prices

We will also use a bypass lemma. For $0<\lambda\le1/M^2$, suppose $1\le |\{i:e_i<\lambda\}|\le M$. Assign every such member at least one unsplit cell, fill any spare cells with a minimum-deficit member, and use amplitude $x_i=M(\lambda-e_i)/2$ on assigned members. Then $2q_i x_i\ge\lambda-e_i$ there, and $x_i^2\le(\lambda-e_i)/4$. With the deterministic orientation of [equation (1)](MODEL.md), this gives
$$
\min_i(e_i+G_i)\ge \tfrac34\sum_{\rm active}q_i(\lambda-e_i).\tag{3}
$$
In particular if $e_{\min}<\lambda/2$ the right side exceeds $3\lambda/(8M)$. Otherwise stopping immediately gives at least $\lambda/2$. This also proves strict feasibility for **any** $s\le M$, without probing.

Now $a<\tau$ implies $\rho>0$. Fix $z>0$ so that
$$
Mz\le1,\qquad 2Mz^2+z^2/4\le\tau-a.
$$
For instance take $z=\min(1/M,(\tau-a)/(4M))$.

* If **all** $e_i<z^2$, both informed branches of every member are profitable. On each branch $c_0+d_{ir}\le2z^2$. Activate just one cell, assign the resulting $M+1$ atoms bijectively and use $x_i=\tau/m_i$ where $m_i$ is the label's raw mass. The same gross equalization as at the test schedule now gives a lower bound, since a cheapest hitting key might additionally hit others. Even without optimizing the orientation the net improvement is at least $(\tau-a)/M-2z^2\ge z^2/(4M)$.
* Otherwise at most $M$ members have $e_i<z^2$. Apply the bypass lemma at $\lambda=z^2$ when $e_{\min}<\lambda/2$, or decline immediately otherwise.

The resulting positive margin $z^2/(4M)$ is independent of the quotes, as required by the supremum. The Lean bypass variant uses $x_i=(\lambda-e_i)/(2z)$, valid since $Mz\le1$ and $x_i^2\le(\lambda-e_i)/4$, and can choose the cheaper orientation separately for each seed. The neutral receipt is used on at most one cell in this strict-feasibility proof.

For the actual **size** of the gain, see the [allocation frontier](FRONTIER.md) and [all-price guarantee](CAPACITY.md).
