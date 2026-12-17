# Blind within-window retrieval protocol

This is an analyst freeze, not an externally registered or prospectively collected trial.
Before inspecting CAMS seconds or waveform scores: Balis 1.1 (Zenodo 7686085).
Use all ten WAV folders, one fixed mono stream (BEHUMA SYS001, common to
the source's positive selection). The unit is a trajectory/window, never
a signal sample. First observing night (79,105,188,282) = development /
offset-only controls; whole second night (477,532,536,598,709,773) = holdout.
No score tuning on either night. Do not use precomputed echo solutions.
Inspect only directory, code, headers and data schema before freezing.

- Match each folder by CAMS Number; date and UT floored to five minutes
  must agree with the filename. Use the published GetMeteorTimingCAMS.m
  target, Ref Time + (Tend-Tbeg)/2 relative to the file's nominal
  five-minute stamp, not an RF arrival or a calibrated absolute midpoint.
  Also disclose Tbeg, actual stream endpoints and clock/offset sensitivity.
- Require valid nominal timestamps and PPS coverage on a common interior
  [5,295) s in every file. Fail closed on broken joins, missing coverage or
  unscorable targets; report any such cases before changing the contract.
- Freeze full scan before joining seconds. Real-valued PCM, 688-sample
  symmetric Hann, stride 344 from sample index 0, no padding. Assign
  frame centres by interpolation in BRA2 (PPS), only centres in [5,295).
  Use rFFT bins 113..137 inclusive (about 0.9–1.1 kHz around beacon).
  Divide each bin's power by its across-frame median in that record;
  sum across the band, then take the maximum over frames in each of
  58 disjoint five-second cells. Independent control same rule bins
  233..257, well away from beacon/calibrator. Rank cells descending by
  score, ties to earlier cell. Output predictions *before* extracting
  optical times. Do not peak-search only near the target.
- Primary: sum of ranks of the six held CAMS target cells (one best).
  Report each rank, top-1/top-3 and signed errors of the highest-scoring
  frame from the full scan. Same-band wrong-file control: all 6! assignments
  of held positions to recordings, inclusive count no worse, not an
  unconditional p-value. Also use the off-band control and fixed order by
  distance of cell centre to 150 s or to the median first-night target (ties
  earlier). In addition, quantify best possible single common ranking on the
  held offsets (oracle positions only; not a learned predictor).
- Report sensitivity to shifting all optical references by -2,-1,+1,+2 s;
  compare naive PCM timing (zero at filename timestamp). No claimed clock
  error guarantee, individual RF identity, event-free background, detection
  rate, onset accuracy, station transfer, significance or extra independent
  events. Any further scrutiny is diagnostic and must not replace this test.
