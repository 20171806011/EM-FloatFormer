# Cross-array phase closure replay: fixed design

- Source: public DaRUS 2218 v1.0, DICHASUS 0d5x. Wall array is the source,
  window array the target. Develop on full run labels 51/52/53/54/56; score
  fresh run labels 55/57, same room/setup. Three bounded windows per run, at
  file-size quartiles. Use only the first 60 complete CRC-checked records in each.
- FFT-shift the 1024 CSI subcarriers as in the official tutorial. Fix 4
  256-carrier bands. Within each use center offsets 8 through 247 with
  neighbors at plus/minus 8. Compute unit phase of the three-tone closure
  separately per antenna and per frame. Before using test recordings, build
  an antenna/triple mask on development: median normalized minimum power
  of the 3 tones at least 0.25. Normalize powers by the median within each
  frame, antenna and band. Use this fixed mask for all arms.
- Sort within ranges by observed timestamp and form 15 disjoint 4-frame
  blocks. Mean the masked closure phasors per array/band over antenna,
  centers and two frames each for old and new. Target is window-array new
  aggregate phasor minus old. Predict complex deltas by real/imag linear ridge
  (standardize training inputs; normalized ridge 0.10). The context is old
  phasors from both arrays. Matched adds wall-array new minus old; offset uses
  that same feature vector from the previous block of the same range with
  the *same fitted model*. Score blocks 2--15 for all arms. Fit also a
  context-only readout. Persistence is the untouched old target phasor.
- Primary mean circular loss of direction (1-cos) on four band aggregate
  phasors; use unit 1 for an exact-zero phasor and report zero count.
  Secondary mean squared complex error, target resultant norms, and
  stratified slice/run scores. No test tuning, selection or new field data.
  The prediction sees the wall observation concurrent with withheld window
  target; this is cross-view imputation, not future-only time forecasting.
