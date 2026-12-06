Use exactly the prior 0d5x anchors, position gates, triplet draw, CSI sample
indices (0,16,...,1008), and array normalization. Verify that both retained
endpoints of the similarity ladder reproduce their prior unperturbed scores.
Use no training, threshold tuning, or added triplets. For each array, compare
taking a magnitude after summing all tone cross-products, optimizing one
on-grid linear slope (64 DFT bins), taking magnitudes individually before
summing tones, and taking magnitudes individually before summing antennas
and tones. Average two arrays equally. Score near-versus-far with the
prior tolerance and report descriptive per-source counts.

Run the identical matcher on original CSI and under three scored synthetic
conditions: per-frame, per-array uniform constant phase plus independent
on-grid slope uniformly selected from -2 to +2 integer DFT bins; the same
with continuous rather than integer slopes in [-2,2]; and independent
uniform per-frame/per-array/per-tone phase. All artificial phases are
common across the antennas of their array at a given tone. Draw with a
fixed independent seed. Confirm expected invariance at the raw score
level, and check nesting numerically. The stress tests do not establish
the presence of any one impairment in the original data.
