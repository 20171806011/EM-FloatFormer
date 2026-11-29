# Next falsifiable question: can the remaining advantage exceed every logarithmic power?

Continue from this branch's final verified commit. Do not redo the complete
Gaussian comparison, explicit Taylor rank loop, or finite-smoothness boundary.
They now exclude a fixed positive power-exponent advantage under uniform
C-infinity and polynomial noise, but do not bound the residual advantage by
polylogarithms.

## Bold conjecture, NOT a result of the present stage

Even when every fixed power advantage disappears, one fixed smooth geometric
sensor could still make a few adaptive glimpses outperform every fixed
logarithmic power of preselected measurements. Small-scale structures would
be audible only rarely, with their source probability matched to their faintness.
This is a claim about ideal point sampling and a fixed prior, not actual LLMs,
finite precision, or an assertion about a uniform source density.

Minimal target: fixed compact positive-volume source, all actions in [0,1],
one fixed jointly C-infinity scalar point sensor, bounded sign-patch loss,
noise nu(eta)>=eta^c for one fixed c. Prove two adaptive calls suffice while
preselected K must grow at least exp(c0 sqrt(log(1/eta))). This is subpolynomial
and therefore consistent with the theorem, but larger than every fixed power
of log(1/eta). Both protocols must use exactly the same source/noise/dictionary.

## One concrete candidate to independently test

Use H0=1/16, the same x and continuous b ranges and same plateau profile g.
For 0<h<=H0 set a(h)=exp(-(ln(1/h))^2), extended by zero at h<=0, and

    F(t,x,b,h)=x+b a(h) g((t-x)/h).

Unlike the uniform-h boundary example, choose ONE FIXED width prior

    Pr[h<=u]=a(u)/a(H0),  0<u<=H0.

Its density a'(u)/a(H0) is positive on the interior and tends to zero at the
boundary. This is a different prior, declared before accuracy varies. Do not
say it has a uniform positive density lower near h=0. All states are still
continuous; no precision-dependent discrete source is allowed.

Try a_eta=a(H0) eta/8, choose h_eta by a(h_eta)=a_eta, and set
nu=a_eta/(16 sqrt(ln(32/eta))). The old two-read guard suggests a constant-call
upper, while nu should exceed eta^2 for sufficiently small eta. Check all
constants and the full Gaussian risk; no guarded or conditioned-only risk.
For any fixed K-point design, h<=1/(8K) leaves at least half the x positions
uncovered. The width CDF would turn that miss mass into an exp(-(ln(8K))^2)
quantity. Confirm conditioning on randomized seeds and free post-read x,h,|b|
does not weaken the lower. Normalize squared loss to [0,1].

The critical analytic check is genuinely JOINT smooth gluing at h=0:
a(h) h^(-j) times every fixed logarithmic polynomial must vanish for every j.
Do not substitute pointwise smoothness at h>0. Also check the width density
is integrable/normalized and fixed, and actions between sample points cannot
observe hidden bumps. There is no hidden tree dictionary here.

## Stop conditions and next fork

Archive once either (i) this fixed-prior full-risk superpolylogarithmic
separation is proved and its core run in Lean, or (ii) a specific obstruction
invalidates it and an honest corrected bound is proved. Numerical sweeps alone
are not success. No need to optimize constants or prove a matched upper.
If it works, ask whether a uniform source density bounded below changes the
answer; do not silently transfer the nonuniform-prior result. If it fails,
record the failed condition and test analytic/Gevrey approximation with
explicit rank and noise budgets instead of repeating fixed-query examples.

Maintain independent branch/worktree, exact version/axiom output, complete
reproduction commands, and separate written probability/smoothness connections
from end-to-end Lean claims. Do not change main or old research branches.

The subsequent CHEBYSHEV.md appendix proves a written polylogarithmic upper under
a UNIFORM analytic strip and gives actual true-node sampling costs. Thus the
suggested superpolylogarithmic counterexample must exploit C-infinity beyond
that analytic class. The exact universal-pool proposal is a separate alternative
follow-up, still requiring its conditional Gaussian information restriction.
