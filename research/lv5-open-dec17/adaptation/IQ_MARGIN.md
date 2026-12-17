# A wider timing-reversal margin without changing the read menu

This is a **new synthetic operating point**, not a modification of [the original locked test](IQ_TIMING_PREREG.md). Preserve its one payload bit, separate authenticated pilot-only latch, independent coordinate metadata, 16 old samples per coordinate, one chosen 16-sample pilot and one fresh queried-coordinate sample. No raw data or hardware used. The only changed physics are the real mean amplitude-to-noise-standard-deviation ratio \(A\), shared by all signal/pilot paths in both arms, and the chosen low reset probability \(d\). A and d are held equal between treatment arms at each comparison. The high point keeps \(d=1/2\). The two arms still differ only in which pilot window is revealed.

## Search and independent point evaluation

Use the [locked 140-point public grid](IQ_MARGIN_LOCK.md). For each point, the original early explicit strategy achieves error at most
\[
U_E(A,d)=\tfrac12[\Phi(-A)+d(1-2\Phi(-A))]+\tfrac32\Phi(-4A).
\]
Use the very same conservative union bound as at the original point. For late, grant a **noiseless old rotated two-bit word before encoding and a perfect post-reset sign after encoding**, without removing the one payload bit cut. The raw old Gaussian samples can be synthesized from those clean rotated bits, so arbitrary analog front ends have not been excluded. The genie still receives a continuous **soft analog** fresh sample, not a hard symbol. To compute its best risk, exhaust all 16 Boolean seals. For a fixed label/query, the two unnormalized target masses \(a,b\) give Gaussian Bayes error \(a\Phi(-A-t)+b\Phi(-A+t)\), \(t=\log(a/b)/(2A)\), or zero if either mass is zero. Sum and normalize by eight. The late read is target-only by the same fixed interface. At the high endpoint, early cannot use its independent-random-phase fresh sample, so its genie lower bound is \(1/4\), whereas late's explicit upper bound is \(\Phi(-A)+\Phi(-4A)\).

| Point | Low early upper | Low late genie lower | Low margin | High late upper | High margin from \(1/4\) |
|---|---:|---:|---:|---:|---:|
| Original \(A=1,\ d=.04\) | .093029 | .096079 | .003050 | .158687 | .091313 |
| Recommended \(A=.8,\ d=.15\) | .150180 | .164470 | **.014290** | .212543 | **.037457** |
| Largest low margin on this grid \(A=.7,\ d=.18\) | .171261 | .194695 | .023434 | .244519 | .005481 |

The recommendation maximizes the **smaller** certified endpoint margin on the preregistered grid, while the low-only grid winner gives up much of the high-end resilience. Per-real-dimension SNR in the recommended point is \(A^2=.64\), compared to 1 in the old point; both arm settings within either test are identical. Scaling down signal amplitude widens the low-end gap for some reset rates but brings the high-end explicit late error closer to \(1/4\), explaining why the largest low margin is not the recommendation. No continuous-domain maximizer or uniqueness is asserted. The separate decimal point certificate evaluates all 16 masks at each listed point using a Gaussian integral Taylor expansion on \(|x|\le4\), bounded tail after 100 terms, and an outward arithmetic guard; reported rounded thresholds below leave substantially more slack than numerical precision.

## Neighborhood and falsifiers

A fixed policy's 0–1 risk, and its infimum, is 1-Lipschitz in the reset probability by coupling. Holding \(A=.8\), throughout \(d\in[.147,.153]\) the early advantage remains **greater than .00828**, and throughout \(d\in[.48,.5]\) the late advantage is **greater than .01745** (the displayed late policy is independent of \(d\)). At the two center points the strict margins exceed .01428 and .03745. With the [whole-interface transport test](IQ_ACCEPTANCE.md), these are lower bounds on the allowable sum of arm-wise TV deviations before a reversal could cease to be certified; e.g. preregister total TV at most .008 across the low neighborhood or .014 at the exact low center. A measurement tolerance on one pilot alone is not an experiment-TV certificate. A conditional noise-law or gain mismatch across arms needs separate justification, not a recalculated normalization after seeing scores.

As before, replace the pilot by an independent random-phase known waveform with identical SNR/windows; no absolute orientation reaches the reader, and complement symmetry forces balanced-target error \(1/2\) in either arm. Also freeze/ignore the stored payload: a terminal-only early rule cannot outperform its late counterpart as reset rate rises, because the early orientation suffers the additional binary reset. These controls discriminate useful memory from a phase leak or ordinary terminal calibration. Keep the analog genie/theoretical bound, same-cost explicit strategies, and any future host model separately reported. The enlarged margin does not qualify a real recorder, does not loosen the original blinded point, and does not authorize tuning on a future holdout.

Run \(\texttt{python3 -B iq\_margin\_check.py}\) for the [grid](iq_margin_check.json) and \(\texttt{python3 -B iq\_margin\_points.py}\) for the [decimal point verification](iq_margin_points.json). Neither uses external files, hardware, prior data, nor a host model.
