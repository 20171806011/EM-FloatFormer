# Next falsifiable question: joint noise and confidence, without wasted validation

Continue from this stage's final verified commit. Do not repeat the fixed-
positive-noise Theta(log N+log(1/delta)) result or the 54-call certificate.
Keep the same legal dictionary, deterministic raw-call budget, m-bit global
patch index, state cache and continuous task/linear-patch class.

## Bold conjecture, not a result of this stage

When the environment is almost noiseless, a navigator should need roughly
one traversal, not many redundant validation steps simply because the
requested confidence is high. Perhaps, uniformly over KNOWN tau>0,

    K_star(m,delta;tau) = Theta(m+tau^2[m+ln(1/delta)])

for m>=1 and 0<delta<=1/4, with universal constants. Our present upper is
max(1,tau^2)[m+ln(1/delta)], whose extra confidence factor can be wasteful
when tau is small. Our current fixed-tau theorem does not settle this
uniform joint law. The 54-call tuned fixture cannot establish it.

## Concrete route and stopping condition

Use the same one-batch controller but retain the actual conditional error
bound eta<=2 exp(-q/(8tau^2)), instead of replacing it by 1/8. Optimize
the exponential tilt lambda in p exp(-lambda)+(1-p)exp(lambda). Pay for
root stays, wrong subtrees and physical chain validation exactly as before.
For small tau, q=1 and lambda of order 1/tau^2 may make the confidence
cost tau^2 ln(1/delta), while the m term remains unavoidable.

On the lower side, combine ternary transcript counting with a conditional
Gaussian information bound per raw call and the existing two-mechanism
confidence bound. State deterministic-budget versus expected-budget
quantifiers; retain the same unknown theta and legal dictionary.

First milestone: a single uniform all-history inequality and explicit
q,T choice valid over BOTH tau<<1 and tau>>1, or a counterexample that
forces a different joint law. Run actual Lean and counted feedback
regressions only after that inequality is sound. Stop/revise if the
claimed confidence saving assumes knowing which subtree is wrong,
uses an uncounted validation call, or works only along a favorable
precision/noise subsequence. Do not turn this particular controller's
failure into a universal lower bound.
