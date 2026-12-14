# Transfer test CST-90, frozen design

Prospective internal design, December 14, 2026. This fixes hypotheses and
acceptance before executing the synthetic challenge; not an external
time-stamp, blinded discovery or hardware authorization. The exact
probability law and predictions were developed together. Calibration on
evaluation outcomes, retuning, retries with different constants and
selecting favorable sensors are disallowed.

Reference: 20171806011/EM-FloatFormer, research/causal-finite-read-gluing,
7a4d0c2e887582ec761d1db3f169c47ba837d19f. New question: does an instrument
setting revealed **after** the first storage event itself impose an extra
bit, although old observations and all single-cut tests match?

- Same three reads, no variable stopping or private metadata. Two signed
  calibration receipts X=(s,θ), Y=(t,φ) with a strictly ancillary uniform
  amplitude available locally; sign crossover 1/8, independent phase noise
  density with respect to uniform angle 1/9 + (16/45)(1+cos δ)^3. Independent
  fair signs S,T and uniform phases u,v before noise, fair target signs U,V.
- Freeze X to M names before revealing Y or the instrument mode E/H. That
  mode is public at the second receipt, not part of the blind X interface.
  Each mode must pass separately. One of two names chooses a=±1 after Y.
  The same action costs one terminal read in both modes. Four terminal names
  for all possible late answers. Query U or V only after terminal compression.
- E gain G=ST·8/(9π)·[1+cos(u−v)/2]; H gain G=ST cos(u−v). Combined
  terminal r,w in [−1,1] have conditionally independent densities
  (1+Ur[1/2+3aG/8])/2, (1+Vw[1/2+3/(16π)])/2. Noiseless truth held by
  the scorer only. No averaging of test-time repeated readings by a policy.
- Two synthetic instruments: real quadrature pilot reception with an
  interferometric bridge; optical linear polarization via double-angle
  Stokes contrasts and parallel/crossed analyzers. No real data. The two
  bridges implement the same stipulated noisy law. Neither establishes it
  experimentally for a real receiver.
- Score posterior-optimal sign reports on the two questions separately.
  Blind action baseline 5/8 on U. Full-history reference 5/8+3/(64π) on
  both queries; no latent truth or extra reads. Require V's full reference
  and at least 9/10 of U's improvement over the blind baseline **in each
  mode**. Do not substitute 90 percent absolute accuracy.
- Predicted minimal old-name counts: 2 for E, 4 for H, 8 shared when the
  mode comes late. At 2 names E's optimal old statistic, the polarity,
  loses the entire H improvement; a folded phase bit reclaims 2/π of it.
  Predict η_H(M)=M sin(π/M)/π for H alone. Any 7-name shared controller
  with η_E≥9/10 has η_H<0.896. A shared 8-name code keeps polarity and
  quadrant. Losing the calibration phase must matter for H but not E.
- Prospective common-suffix probes: same observed s=t=+1, old phase θ in
  I=[7π/24,9π/24] or −I, same next phase φ in I. Difference in U success
  of forcing action + versus − exceeds +1/100 in both E cells, exceeds
  +1/100 for H in I and is below −1/100 for H in −I. Mirrored central
  phases ±π/3 disagree on exactly 2/3 of random uniform suffixes for H,
  on zero for E. Compare to blind constant, polarity-only, angular-only
  (no polarity), and deliberately swapped alignment. No-logs, no-future-
  input and terminal-replay controls mandatory. Failure is not to be erased.
- CPU checks: exact rational Fourier moments, rational interval enclosures
  for π, sin, cos and costs, symbolic integration of terminal emissions,
  both raw bridges tested on a rational unit-circle grid, crossed signs and
  common suffixes; verify action-table versus truth, neither with sample
  IDs, filenames, calibration labels, other branch readouts or previous
  action logs as features. Raw-grid matches are implementation tests, not
  a replacement of continuous laws by a finite prior. Independent bound
  check and Lean 4 kernel replay; enumerate written-only steps explicitly.
- If a matched future instrument fails the signs or the action advantage
  within independently declared uncertainty, reject this transfer model
  for that instrument; do not infer a universal sensor law. Previously
  fixed E/H gain normalization and matched reference are controls, not
  fitted facts. Real deployment needs an independent gain/noise audit.
