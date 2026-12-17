# One extra calibration contrast can certify an untouched band

A slowly curved frequency-dependent phase mismatch is harder to calibrate than an affine ramp. With bounded curvature and noisy pilots, **how close three pilot readings come to saturating the curvature bound** can certify an entire bracket. Pilot spacing alone cannot say whether this tighter guarantee is available. Even perfect certification inside the bracket says less about frequencies outside it.

This is a deterministic, unwrapped phase model for indexed civilian calibration tones, not a new RF measurement. Let $f_i$ be the true calibration phase at uniform frequency slot $i$, with $|f_{i-1}-2f_i+f_{i+1}|\le K$. An observed pilot $y_i$ differs from $f_i$ by an error of magnitude at most $\eta$, with no distribution or independence assumed. Independently verify the unwrap and the curvature/noise budgets before use. If several phase lifts remain possible, this certificate alone cannot select one.

## Baseline: two pilots

At pilots 0 and $d$, use the chord through $y_0,y_d$. Its exact conditional minimax error inside is $\eta+(K/2)k(d-k)$. The maximum over integer slots on a bracket of length $d$ is $\eta+(K/2)\lfloor d^2/4\rfloor$. Outside, at $d+t$, the exact conditional radius with those two pilots only is

$$\eta(1+2t/d)+(K/2)t(d+t).$$

For the inside bound, the nonnegative Green kernel below has sum $k(d-k)/2$, and endpoint errors enter as a convex combination. Outside, let $s_j=f_j-f_{j-1}$ be the slopes, whose consecutive increments have magnitude at most $K$. The difference between each slope $s_{d+u}$ and the mean of $s_1,\ldots,s_d$ is at most $K(u+(d-1)/2)$. Sum from $u=1$ to $t$ and add the endpoint error coefficients. Both bounds are attained in both directions for any two observations by taking constant second difference $\pm K$ and the corresponding endpoint errors $\pm\eta$.

## Exact certificate from a third pilot

Observe 0, $d$, $2d$. Retain one additional scalar beyond the chord endpoints:

$$E_0=Kd^2-(y_0-2y_d+y_{2d}).$$

This is the observed deficit from maximum positive coarse curvature. For near-negative saturation apply the argument to $-f$ and store the sign. At a left-bracket interior slot $0<k<d$, set $u=k/d$ and $q_y=(1-u)y_0+u y_d-(K/2)k(d-k)$, the curve through the measured endpoints with curvature $+K$. A valid interval, also usable with an upper-rounded stored $E_0$, is

$$q_y-\eta\ \le f_k\ \le q_y+(1-u)E_0+(3-2u)\eta.$$

It is **the exact conditional feasible interval** if $E_0\ge 0$ and $E_0+2\eta\le Kk(k+1)$. Its midpoint is the minimax point predictor. Reflect indices to get the right bracket. In particular, $E_0\ge0$ and $E_0+2\eta\le2K$ give the exact formula at every interior integer slot, so one certificate suffices to check the bracket at once. If only a fixed tolerance matters, a validated pass/unknown bit can be retained for that tolerance; there is no general one-bit reconstruction claim.

**Proof and sharpness.** Define nonnegative curvature deficits $c_i=K-(f_{i-1}-2f_i+f_{i+1})$, at $1\le i<2d$, each at most $2K$. The true deficit is $E=\sum_i w_i c_i$, with $w_i=\min(i,2d-i)$, by telescoping against this tent. The tent's center second difference is −2 and its weights sum to $d^2$. With $e_0=f_0-y_0,e_1=f_d-y_d,e_2=f_{2d}-y_{2d}$, we have $E=E_0-e_0+2e_1-e_2$. The target is

$$f_k=q_y+(1-u)e_0+u e_1+\sum_i G(k,i)c_i,$$

where $G(k,i)=\min(k,i)(d-\max(k,i))/d$ for $i<d$ and zero otherwise. This kernel has zero boundary and second difference −1 at $i$ and 0 elsewhere, so it inverts the deficit exactly. The ratio $G(k,i)/w_i$ is at most $1-u$, attained at $1\le i\le k$. Nonnegativity gives the lower bound. For the upper, $\sum_i G(k,i)c_i\le(1-u)E$; substitution cancels the $e_0$ term and leaves $(2-u)e_1-(1-u)e_2\le(3-2u)\eta$. Simply adding $4\eta$ to the deficit and treating chord error separately gives a looser bound.

For lower equality, take all $e_i=-\eta$ and place all $E=E_0$ at indices $i\ge d$, where $G$ is zero and the total weighted capacity is $Kd(d+1)$. For upper equality, take $e_0=e_1=\eta,e_2=-\eta$ so $E=E_0+2\eta$, and place all deficit at $i\le k$, where the maximum ratio is attained and total weighted capacity is $Kk(k+1)$. These allocations fit under the stated conditions. Fixing the first two true pilots and a curvature vector gives a unique sequence; the tent identity yields the third pilot. Feasibility is convex, so every point between the two witnesses is attainable.

**General case.** If the near-saturation condition fails, an exact conditional interval still follows by a finite computation. At fixed noise errors, allocate $E$ among items with capacities $2Kw_i$ and objective ratios $G(k,i)/w_i$, filling largest ratios first for the upper bound and smallest first for the lower. The fractional-knapsack rule follows by exchanging budget from worse to better ratios. The optimized values are piecewise affine in $E$. Optimize over the noise cube in each region between consecutive breakpoints; its vertices are cube corners or intersections of a fixed-$E$ plane with a cube edge, since the planes are parallel. `score.py` implements this construction with exact rational arithmetic, rejecting infeasible triples.

## Falsifying example: same two pilots, different decision

Take $K=1,\eta=1/8,d=4,y_0=y_4=0$. Is the untouched midpoint $f_2<-1$? Both cases have identical local readings, calibration bounds, and geometry.

| Third readout | Exact feasible midpoint | Defensible answer |
|---|---|---|
| $y_8=16$ | $[-17/8,-7/4]$ | Yes, certified |
| $y_8=0$ | $[-17/8,17/8]$ | Insufficient evidence |

The first radius is $3/16$, instead of $17/8$ with the two local pilots only. The second case permits both the zero curve and a curve whose midpoint is −2. A third pilot does not give a fixed bonus; its actual reading matters.

Even if $E_0=0,\eta=0$ and the entire interval $0,\ldots,2d$ is exactly determined, the unseen continuation can have constant curvature $+K$ or $-K$ from slot $2d$ onward. These agree throughout the bracket but the exact extrapolation radius at $2d+t$ about the last-slope prediction is $Kt(t+1)/2$. With no other assumptions, tolerate that cost or obtain another pilot.

## Reproduce and scope

    python -B score.py | cmp - exact-check.txt
    lean --version
    lean Certificate.lean | cmp - lean-axioms.txt

`score.py` checked 1,008 exact cases of the noisy closed form against the general finite construction, including the decision case and explicit endpoint witnesses. Lean 4.19 checked seven declarations: the tent identity and midpoint inequalities for the nine-point example, both witnessed endpoints, the same-anchor ambiguity, and the extrapolation counterexample. The arbitrary-$d$ real proof and fractional-knapsack reduction above are written arguments, not formalized end to end. No `sorryAx`. No measurements were made.
