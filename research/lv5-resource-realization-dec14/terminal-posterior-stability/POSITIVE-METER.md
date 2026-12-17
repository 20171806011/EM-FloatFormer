# Sharp separation with the same positive noisy settlement device

For finite binary-mode experiments at a common prior, let P be the posterior
of mode 1. Binary decision losses see the call curve C(t)=E[(P-t)_+].
Let G be the difference of the two call curves, delta its supremum norm,
and W the Wasserstein-1 distance between the posterior laws.

**Decision scope.** For finite losses in [0,1], the optimal expected loss
conditional on p is the minimum of affine lines with slopes in [-1,1].
Write this concave polygon as an affine term minus a nonnegative mixture
of calls, of total weight at most 2. Equal prior cancels the affine term.
Thus every such loss has Bayes-risk gap at most 2 delta. Conversely every
call difference is realized up to sign as a bounded two-action Bayes-risk
gap: use the constant loss 1-t and the loss 1 in mode 0 and 0 in mode 1.
This compares optimal per-experiment decisions across all terminal losses;
it is not a fixed shared decision policy or controller guarantee.

**Realizable sharp finite sequence.** Fix a closed interval of length L
centered at 1/2 and contained strictly within (0,1). Divide it into n+1
consecutive intervals, the first and last of length w/2, the other n-1
of length w=L/n. Define a difference of CDFs equal to (-1)^j a on
interval j, j=0,...,n, and zero outside, with a=1/(n+1). The signed point
masses given by its jumps are +a at the left endpoint, alternating
-2a,+2a at consecutive interior boundaries, then (-1)^(n+1)a at the
right endpoint. These are exactly the differences of two probabilities:
the total variation is 2, positive and negative masses each 1. Each mass
is an integer multiple of a. The integrated difference is zero by the
two half intervals, so the means agree. Reflection about the midpoint
either preserves both laws (n odd) or exchanges them (n even); therefore
both means are 1/2. Direct integration gives W=aL and delta=aw/2.
For n>=2 the call extrema are both +delta and -delta.

Realize both laws on the *same* capped physical accounting model.
Make old spend S uniform on {0,...,n}, with the same support and cap n.
For each law list the n+1 atoms with repetitions, and set the conditional
probability of mode 1 given spend s to its list's element p_s. Each
mode-spend mass is strictly positive; both models have the same fair
prior, same marginal spend, same per-mode maximum n, same hard cap, and
no new charge. Supply only the terminal receipt Y via the same positive
noisy channel K_e(y|s)=(1-e)1[y=s]+e/(n+1), with fixed 0<e<1.
All entries of the channel are strictly positive. The receipt Y is uniform;
its posterior is exactly 1/2+(1-e)(p_y-1/2). Thus the arithmetic sequence
above applies without change except that the support length is now
L'=(1-e)L. It yields W²/(2 L' delta)=n/(n+1), tending to 1. The sharp
constant on the full support bound is also asymptotically approached
by letting L tend to 1 and e to 0 while keeping strictly positive kernels
each time. This is multi-valued settlement and does not prove the same
worst-case for a one-bit receipt or a fixed uniformly bounded alphabet.
No adaptive probes, measured RF, or exact physical device are used.

Run python3 -B replay.py in this directory. It uses independent rational
CDF/call integration and reconstructs both posterior laws through the
actual positive channel. Assertions verify 384 finite instances including
distinct noise/range values; continuous reasoning is written above.

## Arbitrary real atom weights, with the same underlying receipt model

Uniform spend is convenient for the rational replay but is not necessary.
For any two finite equal-fair-mean posterior laws supported strictly
inside (0,1), take a coupling of them, enumerate its finitely many
positive cells as spend values s, and write q_s for each cell weight.
The two worlds use the first and second cell coordinates respectively as
p_s. The two worlds have exactly the same spend distribution q and,
because 0<p_s<1, the same maximum spend in either mode. The common noisy
receipt kernel may be K_e(y|s)=(1-e)1[y=s]+e q_y. All its entries are
positive, its marginal is q, and its posterior contracts linearly about
1/2 by factor 1-e. This realizes the continuous-weight finite extremizers
of the main note as well as rational approximations. It does not keep
the number of meter outcomes fixed as the number of oscillations grows.
