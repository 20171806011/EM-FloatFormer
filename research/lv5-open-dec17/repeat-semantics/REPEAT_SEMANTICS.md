# Repeating a comparison buys information only under the right reset contract

## A finite target with exactly the same calibrated one-call error

The true phase or delay is one of two ordered values x0<x1. A paid threshold at t has ideal bit b_t(x)=1{x≥t}. Call a level **informative** if x0<t≤x1, otherwise a **guard**: its ideal reply is then known and identical under both candidates. The task is to identify the candidate exactly or with a specified worst-case error. The comparator returns
```
Y_(g,t) = b_t(x) XOR E_g,
```
where g is a declared repeat root, and the set of levels allowed at g is specified by the menu. E_g are independent Ber(p) over roots, 0<p<1/2, and constant for all allowed calls *within* a root. Every call returns just this bit and costs one; opening genuinely independent roots is also counted in an admission test. Roots and levels may be chosen adaptively from the declared menu. The task input is committed before experiment coins; no truth label or error seed is secretly supplied. For each single call at a predeclared level in a new root, both a fresh flip model and a latched model have exact calibrated raw error p. That calibration does not imply the same conditional error after a previous call.

Baselines: a noiseless comparator needs one informative comparison (its raw p is zero). To get an **invertible** response with the same raw marginal p, one can instead provide the raw flipped bit together with a reliable correcting mark E_g. One informative comparison then suffices, **plus the delivered correcting tag**, which is a separate side resource. Discarding it restores the raw overlap. Sign inversion being known is not inferred from marginal error.

## Exact reset and adjustable-threshold frontier

1. **A feasible root includes both an informative and a guard level.** Read that guard, compare its answer with its known ideal bit to learn E_g, then read an informative level in the same root and correct it. Two paid comparisons identify exactly. One cannot identify exactly under p>0 with one untagged comparison; either the informative bit is flipped with full support or it is a guard. A guard in a different independent root cannot correct this root.
2. **No feasible root contains both.** Every accessible informative root supplies exactly one BSC(p) bit about the candidate; all its informative levels have the same ideal bit for a fixed candidate, so switching or repeating them reveals no extra sample. Guard roots are independent of the candidate and all informative roots. If G is the number of available independent informative roots and the hard call cap is A, the exact minimax error is that of L=min(A,G) BSC bits:
```
ε_L = Pr[Bin(L,p)>L/2] + (1/2) Pr[Bin(L,p)=L/2].
```
For L=0 this is 1/2. To prove the lower even for adaptive strategies, pre-sample an iid list of L informative replies given the candidate and fresh independent randomness for guard roots. On first use of an informative root consume the next list entry, and thereafter return the same reply on that root's informative levels. This simulates every admissible policy from the list and side randomness; it cannot improve the equal-prior Bayes error of that full list. Read L distinct roots and majority-vote with a fair tie to attain the symmetric minimax risk. This proof covers adjustable thresholds within the stated arbitrary root menu, not just repeats at one level.

Examples: fresh BSC means a new independent root **each** call, so a fixed informative level can be repeated with L=A. A session-wide latch with no guard has L=1 and error p whatever the total repeats. One latch per threshold level can still obtain more evidence by rethresholding within (x0,x1]; each new informative level is a new root under that declared model. If there are only G such calibrated levels it saturates; a dense legal menu need not saturate. A guard in the same session unlocks the global latch by changing the **conditional** error, not by improving its marginal p. The actual boundary is which changes share the flip and which independently resample it.

For K independent such binary blocks, if only the requested block may be probed and there is no mixed guard there, exact zero-error answers under any finite cap require K archive bits. Two source words sharing a label and differing in a requested bit have overlapping complete transcripts: compensate the flip for that block in all informative roots while keeping guard roots unchanged, and follow the same adaptive branch. Full support makes both worlds admissible. Thus the archive must distinguish all 2^K words; storing them attains this. With a mixed guard available for each block, zero archive suffices with two comparisons on the requested block. This statement is about zero error; positive-error fresh voting above is not in conflict with it.

## What repeated measurements can admit

Fix one calibrated threshold with the **same ideal bit throughout a root**, and count actual raw repeated readings. If the ideal bit could change, observed disagreements are not a valid assay of flip persistence. Under the two pure models (entirely fresh replies versus one perfectly latched reply per root), r reads in one root give
```
d_r = 1 − (1−p)^r − p^r
```
chance of at least one disagreement in the fresh model and zero in the latch model. This statistic does not need to know the ideal bit, only that it is fixed within the root. Under the pure latch, every root-consistent answer pattern has positive probability. Thus a test with zero chance of false admission of freshness can declare fresh only on a within-root disagreement, and doing so is most powerful under the pure comparison. Over independent roots of fixed dwell r_i its power is 1−∏(1−d_(r_i)). At fixed total raw count, concentrating all reads into one root maximizes this pure-model zero-false power: the event all the fresh flip draws across the total budget agree, of probability q^A+p^A, forbids disagreement for **any** partition (even adaptive splitting). One long controlled dwell can therefore reject a perfect latch; do not claim all long traces are useless.

**But one fresh-looking root does not establish repeat semantics across roots.** In a plausible narrower block-correlated alternative, each new independently reset root is latched with probability ζ>0 and genuinely fresh otherwise, with the type unlogged. Both types have exactly the same calibrated marginal p. For a hard cap R on independent root acquisitions, any adaptive dwell strategy and classifier with acceptance probability ≥1−β under all-fresh has false admission at least
```
(1−ζ)^R (1−β)
```
under this mixture. Pre-sample the first R root types. On the event all are fresh, the entire observed transcript law including adaptive choices agrees with the all-fresh regime, however many rows are emitted in each. This is a scope limit, not a claim that the two models are identical for many genuinely independent resets.

For fixed p, 0<ζ<1 and 0<α<1−β<1, the **exact minimum independent-root cap**, with freely chosen but finite paid dwell budgets and independent randomized terminal decision, is
```
ceil( ln[(1−β)/α] / [−ln(1−ζ)] ).
```
The lower is the above inequality. For this R, choose a fixed r large enough that d_r^R≥1−β (it is sufficient that r≥ln(2R/β)/[−ln(1−p)]). Every root is read at one fixed, stable comparison level. Admit fresh only if all R roots show a disagreement, and on that event admit with probability (1−β)/d_r^R from an independent decoder coin. All-fresh power is exactly 1−β, and false admission is exactly (1−ζ)^R(1−β), also worst-case over mixtures with latch fraction at least ζ. This is an exact **root** minimum, not an optimized total read or random-bit budget; rR actual reads and a randomized decision are separately charged/reported. The first root is included in R (R−1 resets after it). A no-disagreement fresh trace is possible. Report unanimity/no certification and give the achieved design's power, rather than announcing a proof of a latch or of iid flips. The test only certifies against the two named reset models; a different correlated process may disagree often without being fresh iid.

Run `python audit.py` for exact rational binary laws, supports, optimal errors, partitions of short pure-model dwell budgets, and the exact mixed-root example. At p=1/4, ζ=1/4, false admission α=1/10 and missed pure fresh β=1/5, eight independently resampled roots are necessary and sufficient; thirteen reads per root and the computed independent random terminal rule attain the prescribed power. Before any analogous physical test one would need independently fixed comparator truth within each dwell, a logged legal threshold/menu, and evidence that a reset really draws a new root rather than merely renaming a stale trace. No actual instrument, physical I/Q, native host, training or outside action was used.
