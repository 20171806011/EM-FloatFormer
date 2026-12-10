# What was actually verified

Lean 4.36.0 against mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The four modules are replayed in the kernel and the frozen log reports axioms of 25 declarations. Only the standard propext, Classical.choice and Quot.sound appear; no admitted theorem or native decision procedure is used.

| Module | Kernel-checked claims |
| --- | --- |
| [Score.lean](Score.lean), 7 | The four conditional unbiasedness constraints, general common-intercept scores, exact all-four conditional variance formula, two-tie Bayes floor and sharp tie attainment. |
| [Design.lean](Design.lean), 7 | Positive-semidefinite orthogonal projection inequality for an arbitrary pooled statistic and combination with the row risk; reciprocal-sum design bound and exact uniform/fair assignment attainability. |
| [Quota.lean](Quota.lean), 7 | Neyman fixed-quota moment algebra given the sampling-indicator covariance, exact finite binary variance bound and balanced attainment, and ratio calculation. |
| [Coupling.lean](Coupling.lean), 4 | Sharp binary feasible coupling and unique-success interval, explicit same-marginal different-joint worlds, and gain invariance. |

**Written connections:** selection and assay provenance; probabilistic construction of the hard tie prior and justification of the row-level conditional means/orthogonality (the inequality that consumes those identities is checked); the fixed-size inclusion covariance, permutation symmetrization and two-variable Bernstein uniqueness; realization of independent transmitted truth and selected replies, and the interpretation of non-paired receipt indistinguishability. Finite framed variance is not an anytime guarantee, a test gate, or a conclusion under arbitrary clustered/adaptive assignments. A timeout or absent adjudication is not assigned unearned score zero.

The exact Python fixture separately enumerates 320 heterogeneous Bernoulli potential tables and 25,488 hard-quota table/design pairs. It also checks full rank of the rational constraints determining each symmetric unbiased count estimator for the small quotas, verifies the same-marginal truth-plus-selected-reply worlds, and reproduces the illustrative no-comparator probability. The fixture does not use real receiver data or scored host responses.
