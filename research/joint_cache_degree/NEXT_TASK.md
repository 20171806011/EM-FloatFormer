# Next falsifiable task: finite precision at the optimal degree

Continue from this branch's final verified commit. Do not repeat the
joint-redesign degree search: the new written arbitrary-encoder bound
N epsilon (1+log(1/epsilon)+sqrt(d))>=c matches the 1/4 upper exponent
at the required 7/8 leading cache. End-to-end Fourier formalization is
still a separate explicit verification task, as listed in FORMAL_COVERAGE.md.

## What changed, what was excluded, what should be reconsidered

We now know, by a full written proof with kernel-checked components, that
redistributing states between arbitrary finite messages cannot lower the
raw-polynomial degree exponent below 1/4. This excludes the former 1/8
joint-design conjecture. We should now ask whether this degree can be
represented with finite coefficient precision, rather than equating
polynomial degree with every kind of computational resource.

## Bold conjecture — not a result of this stage

The memory can remain a short address while a shared computation expands
it into a finely shaped reader. Perhaps the optimal degree requires no
hidden exponential coefficient precision: a deterministic public algorithm
can generate a Chebyshev-basis raw polynomial of degree
O(epsilon^(-1/4) sqrt(log(1/epsilon))) with only O(log(1/epsilon)) bits per
coefficient, preserving the SAME (7/8+o(1)) cache, one read, and full
Gaussian MSE <=epsilon. This is about finite REPRESENTATION under exact
real polynomial evaluation. A fixed-width hardware guarantee is a
stronger, different conjecture and is not silently included.

## First test and explicit ledgers

Start from the already established bounded smooth trigonometric reader.
Use Chebyshev root interpolation on a fixed interval such as [-8,8].
Track the coefficient map and quantize in a polynomial basis of the
physical observation Y, or explicitly quantize every affine parameter
if using the coarse estimate B=A+cY. It is not enough to quantize only
one array while leaving sample-selected real weights unaccounted for.

Keep four budgets: persistent source bits; number/bit lengths of generated
coefficients; temporary workspace/operations; COMPLETE Gaussian risk.
All coefficient selection occurs before Y, from M, t and the public
algorithm alone. If coefficients are retained between tasks, charge their
actual persistent storage rather than calling them free shared weights.
No query-time state access, output clipping, conditional branch after Y,
extra read or interval-only error certificate is allowed.

Candidate analytic route (UNVERIFIED here): bounded interpolation samples
control Chebyshev coefficients by discrete cosine averages. Rounding each
to O(r/d) may control error inside the interval. Outside it, use the growth
of T_j together with complete Gaussian moments and the small probability
of leaving the fixed interval; prove a uniform L2 bound for ALL source
means in the original compact set. Interpolation error, rounding error,
the smooth reader's tail and any affine-parameter error must fit one total
risk budget. Treat derivative/cancellation growth honestly if moving from
exact evaluation to a finite-precision recurrence.

An actual regression should generate the complete message, reveal each
of {0,1/2,1}, generate and round the coefficients BEFORE the single
World.observe call, evaluate a raw polynomial, and compute its FULL
Gaussian Hermite-energy risk. Compare with unrounded coefficients at
the same N and degree. Finite tests seek counterexamples; a delivered
coefficient-bit theorem needs a uniform proof, actual Lean runs for new
lemmas and all axiom outputs.

## Milestone and stopping conditions

Success is either a uniform finite-coefficient upper at the same leading
budgets with full Gaussian risk, or a precise obstruction for a clearly
specified basis/representation class. One ill-conditioned monomial array
is not a lower bound for every basis. If repeated finite tests are the
only progress, archive the failure condition and move to the inherited
mechanism/probe problem: specify two indistinguishable mechanisms and a
new probe that separates the task-relevant update, rather than relabeling
an existing binary example as new research.

Stop the first precision milestone once representation and error budgets
are proved/refuted and independently reproduced. Do not claim bounded
word-length execution, neural-host transfer, or cross-task feedback
identification without an additional model and evidence.
