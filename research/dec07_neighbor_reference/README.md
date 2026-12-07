# Is the AX210 neighbor response just a normalization artifact?

In the same controlled wired capture used by the
[December 6 replay](https://github.com/20171806011/EM-FloatFormer/tree/093d5f2e60bded9f45edd790b362baf93adf14a8/research/dec06_cross_receiver_portner),
the lower neighbor of the commanded Wi-Fi tone drops even before
normalization. Its negative sign therefore did **not** originate from
dividing by the original far-tone reference. The upper neighbor does
change sign depending on the reference.

| AX210 readout relative to warm-up | −17, lower | −16, command | −15, upper |
|---|---:|---:|---:|
| Raw reported amplitude | −37.02% | +23.09% | −6.20% |
| Divided by original far guard, −26/−25/+24/+25 | −22.82% | +50.84% | +14.95% |
| Divided by disjoint far guard, −28/−27/+26/+27 | −23.16% | +50.18% | +14.44% |
| Original median-of-normalized-amplitudes comparison | −22.52% | +45.18% | +13.67% |

First three rows report geometric mean ratios minus one. The guard
geometric means themselves fell by 18.39% and 18.03%. Normalizing
therefore makes the lower-tone drop smaller, not larger; the raw
lower/upper ratio fell by 32.86%, a contrast requiring no far tones.
On Intel 5300 the lower tone instead rose by 83.04% raw and 75.78%
under the original guard. The signed shape change is large relative
to the difference between the two selected far guards. This comparison
does not identify the receiver algorithm or show where all information
goes.

## Protocol and limits

- Use SHA-pinned `methodology.zip` from the [authors' v4 dataset](https://data.4tu.nl/datasets/48e1331b-91df-4e1a-906b-b0a0e9d16c74/4).
  It contains the February 6 capture commanding a doubling of −16,
  and the matching warm-up. Both receivers are cable-fed on Wi-Fi channel
  11. Read first antenna and stream as in the previous replay.
- Rejoin the same 999 run and 497 warm-up frames by sequence within
  their respective collections and rerun the timing check. The two
  guard sets were chosen by index from the shared tone set, not by
  measured validity or amplitude. Test the decomposition in mean-log
  units on the exact same rows: normalized change equals raw change
  minus the guard change. Independently recompute the original medians.
- Raw means before analyst normalization, not oscillator- or analog-
  calibrated measurements. AGC, schedule-dependent receiver behavior
  and spatial-frequency mixing are not separately identified. The
  two halves of a capture are a descriptive stability check, not
  replication. One command/capture and one specimen per Intel model
  are not evidence of general recovery of neighboring modes. See
  [Portner et al., Section VI](https://arxiv.org/html/2605.26836v1#S6)
  for separate results on receiver smoothing and sensitivity.
- This audit does not invalidate the same-tone calibration mask. It
  shows why interpreting that mask as information lost across the
  receiver would require additional interventions and readout tests.
  No hardware energy measurement and no new Lean theorem.

## Reproduce

Python 3.12, NumPy 2.3.5 and PyArrow 21.0.0. Two output runs were byte-identical.
The archive itself is not redistributed.

```sh
bash fetch_methodology.sh data
OPENBLAS_NUM_THREADS=1 python audit_reference.py data >rerun.json
cmp results.json rerun.json
```
