# Timestamp span is not a certificate for four-view decisions

The successful [four-byte CAEZ readout](https://github.com/20171806011/EM-FloatFormer/blob/93dc65767f6e434c67e2acdf240952a902fc334f/research/dec07_caez_relative_gain/README.md) used each receiver's first available packet in a 50 ms bin. **The four timestamps usually span much more than a millisecond.** Allowing a second candidate per receiver barely helps in Week 2. Moreover, even with exact timestamps, tighter timing span does not always protect a particular ranking better.

## Empirical timing preflight

| Week | Four-present windows | First span p50 / p90 (ms) | Tightest of first two per AP p50 / p90 (ms) | Strictly tighter | ≤2 ms after selection |
|---|---:|---:|---:|---:|---:|
| 1 | 69,582 | 18.008 / 31.984 | 16.202 / 29.620 | 18.41% | 2.808% |
| 2 | 74,318 | 17.981 / 38.133 | 17.344 / 37.444 | 4.45% | 0 |

Relative to the first-only rule, timing search consults 505,119 vs 278,328 entries in Week 1; 553,295 vs 297,272 in Week 2 (logical access budget on this cohort, not file decode work). Taking the last available of the same two time candidates has p50 spans 19.250 ms and 29.208 ms. This is a timestamp-only audit: no CSI values, positions, or payload-based outcomes were read or scored. Time ranges and ETags are verified, SHA/CRC pinned, object arrays decoded as inert numeric data without executing pickle globals. Counts, order and bin membership were checked against the numeric metadata.

These are receiver-reported timestamps. The source uses a common NTP service, not a sub-millisecond error guarantee. The generator exports no packet sequence or frame identifier in the NPZ used here. Neither close times nor far times by themselves establish same/different physical transmissions if clock offsets are unknown. The audit makes no claim that the older localization result is invalid, that radio power actually varied, or that this timestamp selection improves localization.

## Exact conditional decision margin

Let z be a continuous mean-centered query vector and u,v fixed reference vectors, with D=||z−v||²−||z−u||². With P the centering projection and nuisance aᵢ=c(tᵢ), adding Pa to z changes D by 2Σᵢwᵢc(tᵢ), where w=P(u−v) and Σwᵢ=0. Sort timestamps together with the weights. Let Wⱼ=Σᵢ₌₁ʲwᵢ and Δtⱼ=tⱼ₊₁−tⱼ. If the common log-level c is L-Lipschitz, the exact worst-case absolute margin change is

> 2L Σⱼ |Wⱼ| Δtⱼ.

Indeed, summation by parts rewrites the signed sum as −ΣⱼWⱼ(c(tⱼ₊₁)−c(tⱼ)). Each adjacent increment can independently attain either endpoint of [−LΔtⱼ,LΔtⱼ]; the resulting samples extend by linear interpolation, also when ties force zero increments. This is the signed line-transport expression from [Vallender's 1D Wasserstein formula](https://doi.org/10.1137/1118101), applied here to a readout margin, not a new assertion about optimal transport.

**Span reversal.** For w=(1,−1,1,−1), times (0,2,2,2) have smaller span than (0,0,3,3), but the former can move the margin by 4L while the latter cannot move it at all. The large gap in the latter case carries zero cumulative weight. Thus even a correct clock is not enough: the next observation should be evaluated against the particular decision you care about.

For the unclipped byte quantizer with step h on the query and fixed prototypes, rounding adds at most hΣ|wᵢ| to the continuous margin error **when both reference vectors are centered**, or if the quantized query is recentered. With uncentered fixed references and no final recentering, use hΣ|uᵢ−vᵢ| for the rounding part; the drift term still uses projected w. Clipping and receiver-specific offsets need separate bounds. A signed margin larger than the stated bound keeps its sign under the specified nuisance. For an actual physical certificate one must know the clock correspondence and L; neither is measured here. This is not a theorem about arbitrary gain jumps.

Lean checks zero-sum summation by parts, both bounds and attainment of the upper endpoint for integer weights and bounded integer increments. The real interpolation and squared-distance application are written equations. A Python fixture checks both endpoints over 4,096 exact cases, including span reversal.

Sources: ETH Zurich IIP Group [CAEZ-WIFI-OFFICE-2WEEKS](https://iip.ethz.ch/datasets/caez.html#caez-wifi-office-2weeks), [dataset license](https://iip.ethz.ch/datasets/caez/caez-dataset-license.html), and [pinned generation code](https://github.com/IIP-Group/neural-positioning-transformer/blob/a776a042c531ef004ae7f1d558793948844af7f6/make_wifi_dataset_office2weeks.py). Cite Frederik Zumegen and Christoph Studer, *A Software-Defined and Distributed Wi-Fi Channel-State Information Acquisition Testbed*, Asilomar 2024. Only code and aggregate statistics are redistributed.

```bash
# Python 3.12, NumPy 2.3.5, Lean 4.19.0
bash fetch.sh /tmp/caez-times
python audit.py /tmp/caez-times > /tmp/caez-time-results.json
cmp results.json /tmp/caez-time-results.json
python check.py | cmp - checks.json
lean --trust=0 -DwarningAsError=true Timing.lean | cmp - lean.log
```
