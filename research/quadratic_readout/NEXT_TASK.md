# Next task: how expensive is Gaussian-safe alias selection?

Start from this branch's final commit. Do not repeat the quadratic theorem,
root counting or another fixed finite query arithmetic example. We now have
an original-source restricted-reader theorem: every fixed-degree raw
polynomial needs coefficient 1, and N d epsilon >= c for arbitrary degree.
Unrestricted continuous-query cost is STILL only bounded between 7/8 and 1.

## Concrete experiment that can be disproved

Use the already solved finite query set {0,1/2,1}, the SAME original source,
exact-state pre-query encoder, sigma=epsilon^(1/4), one read, arbitrary
message/query action, and the inherited rational address cache with
b <= (7/8)log2(1/epsilon)+O(log log(1/epsilon)). Replace its nonlinear
alias decoder by RAW polynomial readouts. Coefficients are chosen before
Y, determined by the complete counted message and query. Do not clip the
polynomial or choose coefficients after observing Y.

First try to construct, for EVERY sufficiently small epsilon, polynomial
readouts with an explicit degree bound and actual sup-query source MSE
<=epsilon. A useful first target is degree
O(epsilon^(-1/4) polylog(1/epsilon)), motivated by approximating an alias
selector with spacing sigma times a logarithmic guard. This exponent is
an unverified target, NOT a known upper bound. Approximate in a norm that
controls the entire Gaussian tail. Uniform approximation only on a compact
Y interval followed by ignoring the tail does NOT suffice: an unclipped
polynomial can grow rapidly there. Hermite or weighted polynomial
approximation is a possible entry point; track all constants that depend
on the compact sensor-mean range and on sigma.

Alternative: improve the necessary exponent 1/8 using higher Hermite
energies, not merely the number of small-slope intervals. A valid lower
bound must concern all polynomial readers at the declared memory/degree
budget, not one numerical polynomial fit or one fixed action.

## Bold conjecture, explicitly open

The optimal degree exponent at the 7/8 memory budget is strictly greater
than 1/8: Gaussian smoothing makes sharp address selection more expensive
than the interval-count lower bound sees. An explicit original-model
construction with d=epsilon^(-1/8+o(1)) refutes this conjecture. Even a
larger-degree quantitative upper bound would establish a real memory–degree
exchange instead of only a necessary condition.

## Storage, operations and probe accounting

Keep three budgets distinct: message bits, observations, and reader degree.
Every sample-dependent coefficient/weight choice must be a function of the
counted finite message; do not give it a separate free real channel. A
shared floor or nearest-address operation is an operator with a fixed
program, not a hidden sample store. Polynomial degree is not the number
of machine arithmetic operations, network neurons or SiLU layers. Compare
those models only after defining precision and the cost of branching.
Known-mechanism reader mismatch is the issue here. No new feedback probe
is required by the present theorem. If switching to unknown mechanisms,
state the probe law and test whether two mechanisms with identical probe
feedback demand different operator patches; do not conflate that
identification failure with this proved reader-class obstruction.

## Stop and archive

Publish one of: (a) an explicit all-scale raw-polynomial realization with
an actual Gaussian tail-risk proof and degree bound; (b) a stronger degree
lower bound with original-source positive-mass assembly; (c) an exact
counterexample to a proposed approximation step that explains a new viable
route. A fitted polynomial on finitely many states/noise values is not a
milestone. Do not relabel failure of the inherited decoder approximation
as failure of every cache. If no quantitative handle emerges after those
tests, record the exact weighted-approximation gap and return to a defined
shared-operation/probe comparison rather than enumerating more constants.

Run Lean on new core claims, preserve full commands/versions/axioms, list
written boundaries, and publish a new independent branch without changing
main or any previous research branch. Archive a first useful milestone
before trying to settle the degree exponent completely.
