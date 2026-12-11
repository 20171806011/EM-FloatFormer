# Can the first retained inference window stand in for the first response after wake?

**No, not in these selected archives.** The electrical work inside the source-defined inference windows is informative. The ordering of the first *saved* windows agrees with the ordering of the later saved windows for two architectures on the same MCU board. The files do not establish the energy ordering from power-on, or even from the start of a supplied inference window through a common later deadline.

## Original measurement and scope

Sebastian Zimmermann, René Groh and Andreas M. Kist, [NATS-Bench-MCU, Zenodo v2](https://doi.org/10.5281/zenodo.21644470), CC BY 4.0. The source describes 100 kHz Nordic PPK2 measurements of nRF5340 inference, including per-inference energy summaries, meter segments and a separate runtime UART log. The [distribution page](https://zenodo.org/records/21644470) distinguishes unchanged v1 raw archives from the authoritative v2 corrections. This audit does not challenge the stated meter sampling rate or the source's intended active-inference benchmark.

To keep the audit independently replayable, read the first 8 MiB of the first compressed archive (the first three complete successful records, IDs 00000, 00002 and 00003), plus the complete 2,040,590-byte corrections overlay (the two successes 07650 and 07651). Each included source member is hashed; the fixed byte range and entire overlay have SHA-256s in the replay. We do not claim the checksum of the untouched remainder of the 2.3 GB archive. Do not interpret these five convenience samples as a representative architecture study.

| Arch | Board suffix | Successful UART invocations | Meter segments | First stored / mean of later stored (mJ) |
|---|---|---:|---:|---:|
| 00000 | 2 | 12 | 10 | 30.614 / 30.610 |
| 00002 | 3 | 12 | 10 | 75.972 / 76.000 |
| 00003 | 1 | 12 | 10 | 6.368 / 6.373 |
| 07650 | 1 | 9 | 6 | 45.788 / 45.782 |
| 07651 | 1 | 12 | 10 | 48.680 / 48.672 |

No joined, global boot-clock timestamps are present in these per-window CSV/Parquet and UART records. For all three raw Parquets, every one of the 30 segments starts again at index 0 and time 0 ms; successive stored indices are 10 nominal meter ticks apart (0.1 ms, 10 kHz stored grid). For every segment the number of saved samples equals the ceiling of the full CSV tick count divided by ten. There are **965,672 stored rows corresponding to 9,656,581 reported ticks**. One must not sum those rows with 10 µs per row as though they were continuous 100 kHz measurements. Even a last-observation-held reconstruction at 3.3 V, clipping the last block to its correct length, differs from the reported full-segment energy by −0.304% to +0.331% across these records. The full summaries internally match mean current × 3.3 V × reported duration (per row, within 0.000001 µJ); we did not independently meter supply voltage or observe the missing current samples. The two corrected records in the small overlay contain summaries and UART receipts but no Parquet; their saved-clock coverage is not inferred from the other three.

**Receipt matching.** A UART success is not a voltage sample or a synchronized timestamp. As a sensitivity check only, require that each meter duration match one printed integer-ms execution time to within 2 ms, in order with no reused call, allowing unmetered calls. Exhausting all assignments gives 11, 7, 11, 16 and 56 possible full joins in the order of the table. In the first four examples none binds the first saved meter segment to UART call 0. For 07651 that assignment is possible but not unique. The least tolerance allowing first-to-first over a complete assignment is 2.87, 5.46, 4.83, 2.02 and 1.77 ms, respectively. The 2 ms width is illustrative, not a calibrated instrument tolerance, and the runtime and meter can time different operations. This is not an identification of which particular call was first metered. Segment 0 also cannot include the entire preceding boot and model setup simply because the UART log contains those messages.

## A concrete missing-tail test on one board

In separate successful requests on `nrf5340dk_1`, first retained 07650 and 07651 segments measure **45.787564 and 48.680259 mJ**, lasting **3.87402 and 4.13677 s** respectively. Both the first retained and later mean in-window energies favor 07650; this is not an accuracy-matched substitution claim.

Ask an easier question than power-on energy: start the clock at the beginning of one saved inference, ask for one result with no further work, pay until a common deadline of 5 seconds. Preserve exactly the measured in-window values and posit the *same* constant post-completion current for both configurations. At the 3.3 V convention, a 0.5 mA tail gives **47.645431 vs 50.104589 mJ**; a 3.5 mA tail gives **58.792633 vs 58.650566 mJ**. The crossover is 3.336154 mA, found by dividing the observed energy difference by the difference in active time and then by 3.3 V. The hypothesized currents are common to both alternatives within each scenario; no special policy-dependent idle credit is needed. Both fill in the *unobserved rest of a proposed one-response deployment*, not necessarily an idle gap in the original repeat harness. **Neither completion nor the reversal was measured.** The files place no verified post-service current bound on that deployment. Nor do these records match architecture accuracy, cold-start conditions across days or physical device end-to-end system power.

For a decisive run: on the same board with repeatable power state, record continuously from before a synchronized wake/request marker to after the same deadline, keep gated and ungated samples on a common counter, report supply-voltage assumptions, and join each response to its own marked invocation. Repetitions within one energized session are not independent restarts.

## Reproduce

```sh
python3 -m pip install duckdb==1.4.3
python3 replay.py --cache cache --fetch > replay.json
cmp results.json replay.json
```

Remove `--fetch` for offline replay after obtaining the two inputs. The program declines full-file fallback if the range is unavailable, parses only named members in memory, and reports per-member SHA-256s, segment coverage, duration-matching sensitivity and the two explicit counterfactuals. No MCU session, cloud GPU, expense or model training was used.
