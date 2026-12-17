# Next falsifiable task: does bounded polynomial computation save memory?

Start from the final sensor-bin branch. Do not repeat the C0-diffuse
proposition, bin-boundary example, or standard posterior identities as
new results. The unrestricted continuum interval is STILL [7/8,1].

## Bold conjecture, not a certified result

The cache can act as an address only if the reader can resolve a growing
number of alternatives. Every readout that is a polynomial of fixed
degree in its ONE Gaussian reading may still require coefficient 1,
even though its coefficients and the action can depend freely on the
whole message, query, accuracy and independent pre-read seed. Thus merely
adding a fixed number of polynomial operations might not replace the
missing memory. A valid fixed-degree code below 1 would refute this claim.
This is a restricted reader conjecture, not a claim about fixed-size
SiLU networks, all algorithms, or unrestricted measurable readers.

## First milestone and precise class

Use the SAME original compact source, exact-state pre-query encoder,
query interval [0,1], one action a(M,t,seed) in [0,1], one fresh Gaussian
read, and sup_t expected squared risk <=r^2. Sigma=sqrt(r). First take

    g(Y)=alpha+beta Y+gamma Y^2,

where all three real coefficients are fixed BEFORE Y is seen. They may
depend arbitrarily on M,t,seed,r. No bounded-coefficient or positive
action-gap assumption is allowed. A data-dependent coefficient would
escape this class and must not be smuggled in. Prove coefficient 1 for
this quadratic class, or construct a full-source counterexample below 1.
A fixed-point/discrete-source illustration does not settle it.

## Unverified candidate route to check, NOT an archived theorem

For a fixed scalar mean mu, exact Gaussian algebra suggests

    p(mu)=E[g(mu+sigma Z)]
         =alpha+beta mu+gamma(mu^2+sigma^2),
    E[(g(mu+sigma Z)-T)^2]
         =(p(mu)-T)^2+sigma^2 p'(mu)^2+2gamma^2 sigma^4.

Check the ACTUAL Gaussian moments in Lean, not only a formal expansion
assuming them. For endpoints 0 and 1, Markov should give a common
source/seed event of probability at least 3/4 with both mean errors <=4r
and both |p_i'(mu_i)|<=1/4 once sigma>=16r. Fix one message, seed and v.
For a quadratic p_i, each slope constraint is an interval in s (including
empty/all/constant degeneracies). On their intersection, the derivative
of

    p_0(v-a_0 s)-p_1(v-a_1 s)-F(s)

is <=-1/2, since F'>=1. The two mean errors force this expression into
[-8r,8r]. If this reasoning survives all boundary/null-set checks, the
allowed s length is <=32r and z length <=8r, giving O(r^2) good source
mass per message without any grid or prescribed action. This would
extend the inherited affine-reader obstruction. It has NOT been run in
Lean in this checkpoint and is not counted among the proved outcomes.

After a quadratic result, inspect degree d>=1. The Gaussian smoothing
p=E g(mu+sigma Z) is polynomial of degree <=d. A Stein/Cauchy--Schwarz
argument may give Var(g)>=sigma^2 p'(mu)^2. Four level polynomials for
p_i'(v-a_i s)=+/-1/4 have at most 4(d-1) roots unless identically zero.
Partitioning at those roots suggests a per-message good mass
O((4d-3)r^2), hence a candidate

    b >= log2(1/epsilon)-log2(4d-3)-O(1).

Track d-dependent constants. If valid, a 7/8 family represented by
polynomial readers would need degree at least order epsilon^(-1/8),
up to subleading factors. This is NOT a theorem about circuit size, and
arbitrary nonlinear address readers need not be polynomials.

## Stop conditions

Archive the first complete quadratic proof or original-model counterexample,
with actual Lean execution, full axioms and written boundaries. Do not wait
for arbitrary d. If the interval/slope method fails, give the precise
failure (for example a posterior slope set with additional components)
and a counterexample to that step; do not infer failure of the conjecture.
If no valid new step remains, switch to a quantitatively specified probe
experiment using (T1), with every sample-dependent weight counted. Do not
loop over new grid patterns or relabel old two-world examples as progress.

The final parent follow-up has also been handled in AVERAGE_QUERIES.md:
a non-grid near-neighbour concentration assumption yields a common-query
integrated lower bound after an action net. Its naive full-source density
conversion loses enough to give only 3/8, below the known bound. Do not
repeat the action-net proof or mistake that structural extension for a
rate improvement. This supports switching the next milestone to the
quadratic-reader test above rather than adding further grid variants.
