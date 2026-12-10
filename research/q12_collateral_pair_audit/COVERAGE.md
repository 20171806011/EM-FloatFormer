# Verification coverage

- 14 declarations with Lean 4.36.0, trust 0, warnings-as-errors, and independently replayed by leanchecker. The printed axioms are standard.
- `factorialChord, factorialCeiling, factorialAttain`: discrete lower chord, upper line and feasible group-moment endpoints.
- `reciprocalFloor, reciprocalCeiling, reciprocalAttain, reciprocalEndAttain`: exact two extremizing lines and attained values of the size-biased reciprocal.
- `sizeBiasMean, sizeBiasPositiveMass, upperDirect, lowerDirect, clippedConvex`: finite summed probability identities, closed-form substitution and interpolation to the p cap.
- `boundedTwo, nonuniformBlind`: cap identity and scalar cancellation for the unequal pair audit.
- Written, not end-to-end formalized: permutation-invariant lifting, support/pair semantics, the nonnegative perturbation completion, theorem assembly and the richer signed histogram LP.
- Independent standard-library Python tests enumerate exact rational feasible bases, construct full signed per-fact templates and check every full pair table, then validate unequal pair weights on finite laws. These are synthetic protocol fixtures, not sampled measurements or statistical validation of the cap.
