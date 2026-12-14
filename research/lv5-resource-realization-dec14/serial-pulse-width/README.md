# Serial pulse width (LV5 theory lane)

**Answer.** The one-window directed cut does not compose by minimum
widths, or by resetting credit in each window. In the same positive
binary affine filter, the exact finite-horizon interface is the
charged label's common suffix and maximum branch-spend, with both
successor images joining through one actual action/receipt table.
For two optional windows this reduces to a colored de Bruijn
incidence cover accounting for three widths and a shared credit;
it admits synthesis and a matching lower necessity, not just a
test of a given policy.

- Width-only re-encoding falsely accepts $(1,3,3)$ at two
  credits for $m=2$; a compatible controller with one initial
  label needs all four terminal suffixes. Stage A in this witness
  certifies only the new receipt; Stage B needs the full current
  suffix as input. Truly identical complete interfaces are not
  being claimed to fail.
- Same valid label wiring, wrongly independent cost: for $m=3$,
  common width 5 suffices at two total credits (explicit
  $(4,4,5)$ controller), but exactly 6 are needed with one shared
  credit. One middle action label genuinely combines branches that
  have spent zero and one; its legal budget uses the maximum.
- With two credits and any $H\ge2$, exact common caps at depths
  $m=1,2,3,4$ are $2,3,5,9$. The final lower follows from disjoint
  cycles, and extra unused windows can be skipped. This includes
  a shared two-credit cap over more than two windows.

The terminal forecast is for the actual latent state **after**
the chosen pulses; the full-history comparator gets the same
actions/receipts. Guarantees are per reachable history and every
positive-probability outcome. Public phase but no free receipt,
counter, old-history scan, or hidden action flag. Exact within
this strictly noisy class and an open interval of tolerances;
no physical test or general POMDP claim.

## Read and replay

- [PROOF.md](PROOF.md): complete model, sufficiency/necessity,
  two-window normal forms, two distinct failure witnesses, cycle
  lower bounds, primary context, scope and excluded costs.
- [CHECKS.md](CHECKS.md): who verified which mathematical step.
- [exact.json](exact.json): exact finite checks and witness tables.
- [lean-replay.txt](lean-replay.txt): kernel and checker logs.

From this directory, put the pinned x86_64 Linux Lean 4.36.0
toolchain binaries on PATH (verify.py checks their bytes), then:

    sha256sum -c SHA256SUMS
    python3 -B serial.py | cmp - exact.json
    python3 -B verify.py

No remote access, packages, GPU, secret, engineering input or
historical experiment is needed. The Lean checker uses one
thread and temporary build paths; "--fresh" can take longer
than the finite rational replay. Neither script writes to its
source directory except where the invoker redirects logs.
