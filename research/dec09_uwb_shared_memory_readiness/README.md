# Q6 public UWB alternative: two labels exist, but a controlled shared-memory test is still blocked

**Stop this candidate line before opening held signal.** The most promising
alternative to the CTTC QPSK paired export was a single civilian laboratory UWB
record that can answer two later questions: what was the calibrated geometric
range, and was a physical obstruction in the propagation scene? That requires
an independent reference for each question, compatible geometry, and a
held-point split that does not let geometry/setup identity substitute for
obstruction evidence. None of the locally checked candidates passes that full
contract. No model, waveform classification, cache comparison, new capture or
held signal read was performed.

| Source, ordered by relevance | Verified | Why we stopped |
|---|---|---|
| [Flueratoru et al. 3-platform archive](https://zenodo.org/records/6984698) and [paper §§3–4](https://wi-fi.cs.pub.ro/~dniculescu/cercetare/upb/flueratoru_challenges.pdf) | Physical obstacles were placed/selected independently of the signal classifier. We verified 15 short setup receipts for one fixed radio model. The two locked development members join author-declared true distance and physical condition to each CIR record. | Same room and radio hardware do **not** identify the same surveyed endpoints. Those two physically different setups have disjoint exact declared ranges (table below); the setup receipts lack endpoint coordinate/pair ID, survey method/uncertainty or an obstacle on/off join. Near-equal distances are not proof of the same geometry. Candidate held TD418 signal was not opened. |
| [Moragrega static UWB lab v2](https://zenodo.org/records/5996710) | Total-station geometry and deliberately obstructed links, documented in the [release PDF](https://zenodo.org/records/5996710/files/README.pdf); real distance/position diagnostic rows. | Setup procedure keeps the tag fixed but moves anchors between scenarios. Mixed-LOS scenarios do not specify a same-endpoint paired obstruction transition in the protocol. The reported receiver fields are range, position and position quality, not CIR. No signal was opened; this is not a claim that a coordinate-derived range benchmark is impossible. |
| [Kolakowski furnished-apartment archive](https://zenodo.org/records/4742391) | Separate coordinate and pair metadata for 57 acquisitions, labels and recorded CIR. | [Original paper §V](https://arxiv.org/html/2404.15314v1#S5) assigns its three condition classes from estimated ranging bias: <5 cm LOS, >70 cm NDP-NLOS after a physical plausibility argument. They are not independent obstruction truth. Using those labels for a second physical query can reward recovery of the range statistic itself, even with grouped holdout. No log was opened. |

## Exact development-only provenance check

One radio type, fixed apparatus, room TAU_Hertsi. The preread scope was locked in
dev-scope.txt. We read the official ZIP directory and setup members using
ordinary verified HTTP 206 ranges; then retrieved only these two original
parallel_measurements CSV members (1,988,383 compressed bytes). ZIP CRCs passed
and member hashes are in development-join.json. Only the columns/schema and
presence of the paired CIR value were inventoried; CIR values were not parsed
or published. None of the author's split_train_test_val or model members was
read. Fifteen setup metadata checks comprised four rooms; moving arms and a
human-obstruction condition were excluded, not evaluated.

| Parent | Released scenario | Same-row joined observations | Published true-distance grid, m |
|---|---|---:|---|
| Hertsi LOS1 | no obstruction | 4,197 | 1.0, 1.8, 2.6, 3.4, 4.2, 5.0, 5.8 |
| Hertsi NLOS1 | half-wall | 2,399 | 3.41, 5.845, 6.245, 9.07 |

Exact stored decimal spellings are in development-join.json. Calculated
intersection of the declared grids is empty. The 3.4/3.41 m and 5.8/5.845 m
near pairs are possible coarse-distance comparator candidates, not verified
endpoint matches or proof of survey precision. An uncontrolled predictive
benchmark with distance-bin overlap is a different question and was not
substituted for this one. No independent RF direct-path identity is implied.

The minimum missing piece is an original static endpoint/survey record and
controlled obstruction-off/on join for the **same geometry** across disjoint
setup parents, with independently logged same-frame/window mapping. Until that
is available, there is no equal-budget physical result to score. This finding
does not close the earlier separately blocked CTTC QPSK development need or the
native Stage 10 gate.
