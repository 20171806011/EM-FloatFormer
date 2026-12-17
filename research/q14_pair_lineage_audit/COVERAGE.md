# Verification coverage

The included three Lean modules build with Lean 4.36.0 against mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The replay tracks each module's kernel run and the exact axiom output of 38 theorems. Only the standard propext, Classical.choice and Quot.sound are used; no admitted declaration or native decision procedure is used.

| Module | What the kernel checked |
| --- | --- |
| [Mixing.lean](Mixing.lean), 14 | Equivalence of the pre-reply cell interval and a true mixture, least cellwise charge for a specified population probability, distinct cap/pooled lower bounds even with uneven allocation across both variants, same-rate construction and explicit sharp pooled threshold, reply-dependent lower bound and midpoint witness, and all relevant fair held marginals. |
| [OneBit.lean](OneBit.lean), 18 | Conditional-mean loss algebra, cancellation of the sign-variant cross term, the Hadamard inequality for arbitrary hidden stochastic encoders, attained dominant-axis score, equality forcing the actual axis bit or its complement, incompatible clean optima, strict logged tilt, and exact transferred Brier regret. |
| [Audit.lean](Audit.lean), 6 | Agreement and disagreement signed means for all Bool signs and variants, exact majority likelihood ordering for any pair of observed counts, strict positivity of all finite report strings, and the explicit strict wrong-objective construction at any separately charged rate above the numerical threshold. |

**Written rather than end-to-end formal probability:** physical modulator and linkage implementation, independent population sampling, translation from signed report means to Bernoulli/Brier variables, selection-after-reply coupling and its uniform across-variant averaging, finite archive realizability via a bijection, and the adaptive audit emulation and binomial-error assembly. The populations are declared controlled fixtures, not a model validated on returned analog samples. The continuous hidden-code optimization itself is kernel-checked rather than assumed from the grid.

The Python replay uses exact rationals. It checks 8,649 overlap interval pairs, each of five objectives on 625 hidden stochastic channels, and 12 complete one-to-one finite target permutations, each with no target duplication and exactly the declared number of wrong links. It independently reconstructs all listed audit risks by likelihood summation. Displayed audit decimals are rounded only after the exact rational computation. There is no natural-recording accuracy result or trained-model claim.
