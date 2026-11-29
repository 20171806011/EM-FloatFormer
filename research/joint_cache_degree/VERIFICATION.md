# Executed evidence and exact verification boundary

Baseline 26ad918a6271e9748bd0c623c00ce19a00f9e77a; isolated worktree
/workspace/scratch/942faac06ec6/em-floatformer-joint-degree. Same cloud
environment, new branch research/phase2-joint-cache-degree. No prior branch
or source was changed.

## First milestone: redesigned scale/block family

Actual build:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/joint_cache_degree/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4
```

Lean 4.24.0, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b. Mathlib
f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The checker pins Mathlib, copies
unchanged inherited sources to a fresh temporary directory, prints the
complete dependency manifest and all axiom outputs, rejects errors/sorryAx.
The accepted attempt2.log exited 0. lean-tradeoff.log is a byte copy;
AXIOMS-tradeoff.txt has 105 lines: 13 new declarations and 92 inherited.
Only propext, Classical.choice and Quot.sound appear. attempt1.log is a
rejected compile attempt, retained without treating its generated sorryAx
as a proof. Harmless warnings remain visible in the accepted log.

JointDegree.lean checks the actual cache tuple's same-block invariance,
centered-mean geometry, changed uncut-tail coefficient/risk arithmetic,
shifted Taylor sufficient-degree inequality, block-dependent mass/degree
arithmetic and exact frontier/slack statements. MVT/IVT, root injection,
actual Gaussian Stein, signed floors and positive box volume are inherited
from the pinned compiled sources, not recounted as new proofs.

Still written: the NONEMPTY source-message count; complete source encoder
assembly; blockwise half-open phase disintegration and seed averaging;
full Gaussian smoothing/Taylor/moment assembly; the uniform asymptotic
count and limit arguments. In particular block_degree_lower takes its
operational mass upper bound as an explicit hypothesis. There is no
end-to-end Lean theorem for the operational frontier.

## Full Gaussian numerical entry point

Actual commands:

```bash
python3 research/joint_cache_degree/check_joint_reader.py --cert-only
python3 research/joint_cache_degree/check_joint_reader.py --dps 500
python3 research/joint_cache_degree/check_joint_reader.py --dps 700 --case 0
```

The entry point is new encode -> complete Message -> reveal t -> construct
Reader -> ONE World.observe -> raw centered polynomial. The code imports
the previously checked finite Hermite-energy implementation; it changes
both the encoding precision and the message-dependent polynomial center.
Reader never receives the true state or alias number. Its shifted argument
Y-yc is still a polynomial in Y; yc is computed before Y from M and t.

At r=2^-16, the three configurations (tau_bits,block_bits)=(8,0),(4,0),(4,2)
have exact integer sufficient degrees 2095,1471,847. All 27 source/query
cases passed, including 81 separate one-read runs. Maximum complete
Gaussian conditional MSE/r^2 was about 0.05175937889. All Hermite energies
of each polynomial were included; no Gaussian cutoff or Monte Carlo.
The largest centered-mean case was rerun at 700 decimal digits. Exact
integer degree-certificate operands are recorded by bit length and hash;
they are Python integer certificates, not Lean giant-numeral proofs.

For reproducibility, if M0 is the rational centered-mean bound and sigma
is rational, write M0=A/D and sigma=S/D. Then m_j=E(A+SZ)^j obeys
m_0=1,m_1=A,m_(j+1)=A m_j+j S^2 m_(j-1). The code checks exactly
256 A0^2 rden^2 Omega^(2n) m_(2n) <= D^(2n)(n!)^2.
The global Taylor bound and |mu-yc|<=M0 turn this into the required L2
certificate. MP arithmetic only evaluates the finite-case risk afterward.

These finite coarse-precision cases test the valid H<=1 risk construction;
they are not samples of the eventual tau<=2^-12 UNIFORM counting regime.
They neither establish an asymptotic exponent nor a source average. The
written continuous-source proof supplies those claims. Coefficient bit
precision, finite-word hardware, practical runtime, neural host transfer
and real RF recordings have not been newly verified.
