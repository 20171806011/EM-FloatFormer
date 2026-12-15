# Shared independent seed changes the optimum for two stored labels

World: a binary-state posterior is uniform on a centered interval of
length L. The writer encodes before the late loss arrives, with two
retained labels. When a common independent seed is visible to both
writer and reader, but not to the adversary choosing the single late
loss, the exact normalized hinge error is

    H*/L = (½ log 2 + 2√2 − 3)/8 ≈ 0.021875089378270344,
    D* = 2H* for worst excess under all normalized bounded losses.

Without this free seed the answers are L/32 and L/16 respectively.
The continuous randomized threshold law and a matching dual are
given in PROOF.md. A finite K revealed policies approach the optimum
with excess of order K^-2; even countably atomic mixtures cannot
attain the continuous optimum. This is not a statement about the
cost of representing or communicating the seed. No gain is claimed
if the seed is hidden, sampled only after the write, or available to
an adversary that may choose a different loss for each realization.

The [previous retained-label result](../late-loss-retained-labels/README.md)
defines the task and no-seed resource. Common randomization in
quantization has broader prior literature, e.g.
[Linder–Yüksel, On Optimal Zero-Delay Coding of Vector Markov Sources](https://arxiv.org/abs/1307.0396);
the criterion here is a single late adversarial Bayes loss, not that
paper's sequential distortion criterion. No priority claim.

Use Lean 4.36.0 and Python 3, then `sh verify.sh`. The ten Lean
statements are a finite arithmetic spine. The continuous integral
identities, minimax/optimality theorem and threshold law are written
proofs. EXACT.json includes the companion finite rational primal/dual
checks and an exact enclosure of the constant. No RF, host or physical
measurement is involved.
