# What has been run in the Lean kernel and on CPU

Lean 4.36.0, mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The checked log prints the axioms used by 25 declarations; some are axiom free, and the others use only standard propext, Classical.choice and Quot.sound. Every module compiles with warnings as errors, then is replayed through leanchecker. No sorry, native decision axiom or assumed combinatorial oracle.

| Module | Kernel-checked claims |
|---|---|
| TwoChoice.lean (6) | A real permutation from the other branch pins another row; recursive removal of two variable rows proves cardinality cap; arbitrary binary replies imply the two-choice property. |
| Counting.lean (6) | No-read injectivity, exact one-bit finite lower-count inequality with independently possible profiles, basic membership decoding, linked/forked future impossibility. |
| PairCode.lean (13) | Exact pair-fiber equivalence to independent Boolean orientations, quotient catalogue cardinality including an optional singleton, physically available left-match receipt semantics and exact one-bit address decoding. |

**Written connections:** reading all old profile projections in distinct fresh clones implies the profile itself is determined by the message; relabel arbitrary occupied supports to canonical pairs plus singleton; derive integer bit counts from the fixed-length alphabet; grounding the two pilot coefficients, authenticated frame/truth timing and exact one-bit delivery in the stated signal protocol; uniform-profile-only average success and worst-case repeated membership count. The complete range of physical/noise models is not formalized. In particular the fork's future reference is outside the one-bit old membership path.

The exact dependency-free Python replay directly enumerates 50,069 labeled row-support patterns of degree at most two for n=1…6 (normalize one matching to the identity), checks the paired catalogue over all 46,234 layouts n=0…8, and reconstructs 459 controlled integer Walsh recordings and 1,776 logical membership queries in the main fixture, plus the explicit equal-sign/equal-energy swap example. Forked candidate continuations are synthetic; no genuine future read or trained model entered the checker. To run, put Lean 4.36.0 and leanchecker on PATH, put compiled mathlib with dependencies on LEAN_PATH, then invoke **bash replay.sh**. The archived log is LEAN_CHECK.txt.
