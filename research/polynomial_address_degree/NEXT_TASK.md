# Next falsifiable task: redesign the address and its reader together

Continue from the final verified commit of research/phase2-polynomial-address-degree.
Do not re-prove its fixed-cache upper/lower exponent. The baseline remains
original exact-state encoding, three fixed queries {0,1/2,1}, one Gaussian
read, sigma=epsilon^(1/4), compact continuous source and original source
MSE. Message/query/independent seeds determine one action and all raw
polynomial coefficients before Y. Source-dependent weights count as bits.

## What changed, what was excluded, what should be reconsidered

We now know the old three-query cache's optimal raw-polynomial degree
exponent is exactly 1/4. Its repeated aliases impose this cost for EVERY
message-dependent action. That excludes realizing this very cache at the
previous arbitrary-encoder lower exponent 1/8. It does not exclude another
cache with the same leading bit count attaining a smaller degree exponent.
The next problem should optimize representation and reader jointly.

## Bold, deliberately unproved conjecture

Memory may serve as an address whose geometry is shaped to the operation
that will read it. The old code saves bits but makes the reader cross too
many repeated answer steps. Perhaps a different 7/8 code can distribute
those steps between messages and questions, reaching the general lower
exponent 1/8 for raw polynomial degree. In symbols, try

    log2 N <= (7/8+o(1)) log2(1/epsilon),
    d <= epsilon^(-1/8+o(1)),
    max_t E[(p_(M,t)(Y)-T_t)^2] <= epsilon.

This is a conjecture, not an extrapolation from the present bounds. A
strictly intermediate exponent 1/8<gamma<1/4 would already be a milestone.
The lower 1/8 follows from the INHERITED arbitrary-encoder Nd epsilon
bound; the current new 1/4 lower is restricted to the preserved code.

## Smallest useful test and explicit accounting

Start with one genuinely new family: replace periodic scalar residues by
message cells built as unions of positive-volume local boxes, then choose
message/query-dependent polynomial readers by their COMPLETE Gaussian
moment quadratic forms. A cell may interleave different target levels;
there is no obligation to preserve any old anchor/dual-residue orbit.
For a fixed action and degree the best polynomial's finite moment-system
risk is exactly computable. Use this only to discover a candidate partition;
the delivered statement must extend it to actual positive-volume source
mass, all cells and all sufficiently small precisions.

Keep three explicit ledgers: total messages, uniform polynomial degree,
and the complete Gaussian source-averaged risk. At a trial precision,
merge boxes only if their jointly optimized risk and each of the three
queries fit the allocation. Compare with the old cache at the SAME N;
do not quietly give each state its own action or uncounted coefficient
array. Observed clustering is evidence for a new formula, not an exponent.
An analytic construction may bypass this computational test entirely.

A particularly useful diagnostic is whether the proposed encoding splits
long fixed-(s,W) z-orbits without an equal loss of message sharing in
another query. If it retains long exact orbits, apply ORBIT_LOWER.md before
spending time on a decoder. If it does not, a new lower bound must analyze
its actual cells; one failed orbit proof is not evidence of success.

## Milestone and stopping conditions

A successful milestone is either:

1. An explicit, measurable original-source encoding and raw polynomial
   reader at the stated 7/8 leading bits with a strict exponent gamma<1/4,
   including full Gaussian risk and arbitrary source average; or
2. A new degree obstruction for a precisely specified family that REALLY
   includes new encoders, with its actual cell mass quantified. State that
   family restriction prominently. A universal 1/4 lower would refute the
   conjecture, but do not claim it from the current orbit argument.

Run Lean on new core claims, keep complete axiom/version/build records,
separate written steps and finite numerical evidence, and push a new
independent branch. Stop this attempt and record the unresolved condition
if box optimization yields only finite pictures, if all savings are eaten
by newly counted labels, or if the lower proof needs old-cache invariance
that the new family lacks. Do not fill a turn with more constant-query
examples or reruns of the same cache. In that event, the useful alternative
is coefficient precision/stability of the present proven polynomial reader,
with an explicit extra storage/operation budget; do not call that a degree
improvement or a universal neural-network claim.
