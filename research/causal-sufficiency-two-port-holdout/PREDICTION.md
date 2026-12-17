# Pre-replay specification: a two-coordinate late question

Frozen before running the independent enumeration, 11 December 2026 UTC.
There are two independent real inputs x then y. Each is in
[0,1/16] ∪ [1/2,9/16] ∪ [1,17/16]. The two loads occur once, before
the identity of the question is known. Time and the port labels are public.
An adversary may then ask for x or y. For x, the only available new read
reports y; for y, it reports x. Both reports are exact and the read is optional.
The absolute tolerance is 1/16. Use one deterministic causal controller.
No external memory, latent random seed or extra intermediate clock is available.

With unrestricted writes, predict peak 3 labels (2 bits). With a two-bit
physical register initially 00 and at most one bit changed per port load,
predict peak 4 labels (still 2 bits); a cap of 3 actually used labels at the
late cut is infeasible. Without a late read, 9 unrestricted terminal labels
are necessary and sufficient. These predictions are for worst-case real
inputs, and should also hold on the 3×3 grid of band centers.
Solve a separate finite oracle on that grid by grouping reachable worlds
of a final cache state by actual legal receipts and checking whether a common
answer exists (intersection of acceptable-output intervals). Do not enforce
a Latin table in the oracle. Retain any failed prediction rather than tuning
the test. This designed holdout is independent of A/B/C proof development,
not an empirical dataset or a test of novelty.
