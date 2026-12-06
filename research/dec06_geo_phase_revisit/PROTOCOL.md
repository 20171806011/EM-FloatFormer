# Cross-traverse location ordering under phase loss

Fixed before scoring. Use the same saved 16 MiB ranges and first 60 CRC-valid
frames per range from public DICHASUS 0d51–0d57. These ranges were used for other
tasks already; this is a new target/metric, not a new field capture. Use LiDAR x/y
only for forming and scoring triplets, never as a metric input. Search different
run IDs only; form one triplet per (anchor, reference run) for every tenth
timestamp-ranked anchor in each range. Choose one reference within 0.25 m and one
at 0.75–2.00 m by a fixed seeded draw, or skip if either set is empty. Do not tune
thresholds or pick winners from the data. Report eligible counts by source run;
- if the sample has little overlap, leave it as a low-support diagnostic.

Read 64 equally spaced subcarrier indices and all receivers. Compare normalized
signed real complex similarity, single global phase magnitude, independently
phase-invariant array similarity, and amplitude-only cosine. Average arrays
equally after array normalization. Correct if the near reference scores higher,
half-credit for numerical ties (1e-6 absolute). No learned parameters. Test on
unmodified CSI and the same CSI with deterministic independent uniformly drawn
phase rotations per frame, per array. Add a shared rotation per frame as an
intermediate check. The perturbation is synthetic and never used to infer actual
hardware phase errors. Do not fit based on perturbed results.
