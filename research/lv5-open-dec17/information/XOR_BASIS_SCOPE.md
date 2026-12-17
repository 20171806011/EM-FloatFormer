# Machine-checked XOR basis and actual finite quotient code

Replay with Lean 4.19.0 core: lean -t 0 XorBasis.lean. The included log prints the version and kernel axioms for the main theorems. No Mathlib, external solver or new package was installed.

Inputs: explicit ordered lists of BitVec generators. Independence is the tail-span property: each next generator is absent from the XOR span of those after it. This condition can be checked by evaluating the finite generator lists (not claimed time-efficient), and is not assumed to be coefficient-map injectivity or a premise about how many quotient labels exist.

Machine-checked:
- The span list is XOR-closed and has length 2^r; it is duplicate-free if and only if the list is independent in the tail-span sense.
- Every spanned vector has a Boolean coefficient list of the prescribed length, and under independence that list is unique.
- For an actual independent concatenation low ++ ext, singleton decompositions into one low-span vector and one extension-span vector exist and are unique. Consequently the extension span has exactly 2^(length ext) distinct representatives, covers each quotient coset, and has no two distinct representatives in one coset.
- The executable quotient_code has type Fin (2^(length ext)); the bound is derived from the representative search, not added as an input quota. phase_code_sep proves that an equal code implies the difference is in the low span. This is the precise local interface needed by the previous relative-tree proof after shifting a class by a common reference.
- span_safe propagates an XOR-closed safety predicate from a specified list of kernel generators to the whole kernel. This is a connection to safety for a given kernel, not proof that every optimal kernel has been constructed.

Controls: low [001] plus ext [010,100] yields four different valid quotient representatives; different nonzero generators [011,101,110] instead collide (machine-rejected). These are small checked examples accompanying the universal theorems, not their proof.

Still on paper: extracting these independent low/extension bases from arbitrary experiment matrices and intersections; proving the numeric dimension formula from arbitrary supplied ranks; automatic kernel optimisation and general chain-level assembly into a physical observation design. Both the present local code theorem and the previous tree theorem are reusable and machine-checked, but not jointly instantiated on every mathematical chain. No physical observation, training or real payload data was used.
