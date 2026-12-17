# Frozen replay: can an early paired prefix justify changing which receiver to read?

Primary scope: the complete 13 public POWDER v2 stationary RSS parents
in the fixed archive from Zenodo DOI 10.5281/zenodo.10962857, all
eligible suffix records. Leave the whole April collection date out
when fitting for April, and the whole November date out when fitting
for November. Do not interpret matching a dataset record key as
independent clocks/identical RF waveforms. Both arms predict the same
withheld target receiver's **reported RSS**, not absolute power,
transmitter state or localization. Keep all six complete receiver
channels from the Dec 8 baseline. No date or target-score feature
is available for deciding which candidate to read; date is only
the predeclared campaign split and receiver names are deterministic
tie-break labels.

Common early observation: first 8 records of all six receivers
(48 published RSS values, identical startup cost). Both arms
persist exactly 15 bytes per held parent: six rounded means at
0.01 archive units as little-endian signed int16 (12 bytes), followed
by six route indices in their fixed target order, each 3 bits
(18 bits in three little-endian bytes; remaining six bits zero).
Same static external training slope table for both arms; the
held prefix raw values and temporary validation errors are not
visible after lock. Per scoring query an arm reads one source
receiver at the same logged record key. Keys at indices 0–7 are
prefix and index 8 is skipped so the previous-key control also
uses a post-prefix observation. Evaluate every row from index 9
onward, clone the same state separately for each target query, and
never reveal any target suffix value or alternate offered outcome
to a chooser.

**Fixed-read anchor:** use the earlier cross-day slope construction
(episode-equal, clipped [-1,1], no intercept after prefix centering)
and choose the non-target source with the smallest training loss.
**Prefix-routed alternative:** retain those same trained slopes.
Use only held-prefix records and evaluate every candidate in
two chronological halves (records 0–3 and 4–7); each half is
centered against the rounded per-receiver mean of the other half.
For a target j switch to a different source only if its MSE in
**each** half is at most 90% of the default source loss and is
strictly smaller than default in both; choose lowest mean of its
two half losses, receiver lexical tie-break. If no source qualifies,
keep default. All held candidate commitments are hashed before
their suffix is admitted to the replay scorer; use the exact
same fixed threshold and slope table afterward, no tuning.

Primary outcome: episode-equal MSE in squared archive RSS units
versus the fixed one-read baseline and per-parent paired deltas.
Safety/go bar: strictly lower episode-equal MSE on **both** held
dates and no regression on **any** held parent against fixed
one-read, and no regression on any held parent versus cache-only.
Use absolute tolerance 1e-12 only for float-level ties. The
cache-only comparison is an honest extra-read harm audit, not an
equal-spend route. Also give count of chosen source switches, full
record/target denominators, number of parent/target and individual
answer improvements/regressions, and paired previous-key control at
actual elapsed time with the same chosen source and slope. A
score-side per-parent oracle may report opportunity only; it
is not a policy. With two dates, do not infer population
significance from the number of receiver forecasts.

Prescore protocol, chooser/schema and source SHA are frozen before
any suffix payoff is computed. Data are the known public replay
suite, not a never-seen or live field trial; the temporal blind is
the replay candidate input boundary. Keep full training/held data,
prefix means and target values local. Publish only aggregates,
source/member hashes, ordinal/archival prefix boundary and committed
source IDs (numeric indices into the public receiver list).
