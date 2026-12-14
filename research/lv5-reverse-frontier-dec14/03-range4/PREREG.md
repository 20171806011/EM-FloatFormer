# RANGE-4 / late bits: pre-outcome protocol

Synthetic rational experiment only. A single scalar X is uniform in {0,1,2,3}
for the whole episode. Each read chooses threshold a in {1,2,3}, receiving
1[X>=a] via an independent bit flip of probability 1/8. Thresholds may repeat.
After the last irreversible label write, a fair independent query asks for
the MSB or the LSB of X. Primary score = prior-averaged probability of an
incorrect answer to this single late query. Lower is better.

Finite controllers have a singleton initial state. Time t is public, a
preassigned function of the slot index, not a communication channel. Before
the read the action is a function of the current label (active), or constant
across labels at this time (precommitted). Next label is a function only of
current label and receipt. The last label decodes into a fixed pair of bit
answers; the query selects which. No preserved action register, earlier
receipt, variable stopping, time signalling, or query-before-write. Include
all deterministic controllers. Independent external randomizations fixed
to a whole table, including mixtures, cannot improve one scalar Bayes
objective, provided they convey no side information about X, subsequent
noise or query. Control-dependent sensor noise must retain the stated law.

Enumerate every profile with R=1,2,3, intermediate label counts
1..2^t at each cut t, terminal counts 1..4. Surplus labels allowed. Also
record R=0 chance. Compare active to open-loop at equal budgets; use
the unrestricted active full-history risk at equal horizon as common
benchmark; separately record open-loop full-history. Give a witness
controller per profile and test it against the observation process. Test
the target of at most 1/64 excess above the common full-history risk.
Report exact rational minima, not rounded comparisons. No requirement
that a conjectured gap occur. Predeclare independent reverse/forward
integer solvers, direct full-information checks, and negative controls:
replace the comparator by fair noise; intentionally grant an illicit
extra history register or reveal the query before the terminal write.
No outcomes from any earlier study are used as validation labels.

This protocol is an internal scope lock, not external preregistration.
