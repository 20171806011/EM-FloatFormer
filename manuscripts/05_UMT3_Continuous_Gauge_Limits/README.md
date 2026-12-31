# UMT-3 · Continuous physical gauges

Start with the [offline MathML reader](UMT3_CONTINUOUS_GAUGE_MONOGRAPH.html), the [monograph](UMT3_CONTINUOUS_GAUGE_MONOGRAPH.md) or the [acceptance matrix](UMT3_ACCEPTANCE_MATRIX.md). [STATUS.json](STATUS.json) is the machine-readable scope ledger. This is a mathematical and synthetic CPU release, not a deployed receiver.

**Main distinction:** joint Gaussian archiving can attain its endpoint with one chart read. In the Gaussian decoder-only side-information experiment the sharp fixed-gap cost is instead quadratic in inverse archive slack. A fractional delay can change the exponent by spreading energy across symbols without changing the full-read endpoint. The device and emitter results likewise depend on the observed views, not a label such as “full overlap.”

## Verify on Windows

From this directory, with an existing Python environment matching [the reference versions](repro/requirements.txt):

```powershell
python -X utf8 -B repro/run_all_umt3.py
```

The command includes `python -X utf8 -B repro/build_umt3_monograph.py --check`. No optimization flags, remote inputs, training, GPU or sibling directories are needed. The full-duration check actually computes 10 million ticks; allow for CPU time and JIT compilation. The verifier checks 27 assertion-enabled scripts, exact book bytes and the [archived input digests and outputs](repro/verification.json). Numerical passes concern the fixtures only; read the proofs for continuum or asymptotic claims.

## Locate the work

* [Source inventory](stages/M0_baseline.md) · [pinned inputs](stages/M0_sources.json)
* [Experiments and joint coding](stages/M1_experiments.md) · [adaptive converse](stages/M1_converse.md) · [attainment and fixed-depth limit](stages/M1_construction.md) · [critical band and alternative encoder](stages/M1_edge.md) · [ADC boundary](stages/M1_quantization.md) · [uniform clearance theorem](stages/M1_clearance.md) · [fixed-depth edge](stages/M1_edge_fixed.md) · [list code](stages/M1_edge_list.md) · [adaptive packets](stages/M1_packets.md) · [noisy physical gauges](stages/M1_gauge.md) · [no pilot port](stages/M1_blind.md) · [global orbit loss](stages/M1_orbit.md) · [pinning](stages/M1_pinning.md) · [unbounded gain](stages/M1_noncompact.md) · [raw mixing](stages/M1_mixing.md) · [fractional-delay transition](stages/M1_alias_packets.md) · [arbitrary unitary ADC](stages/M1_raw_rotation.md) · [blind mixed ADC](stages/M1_alias_adc.md) · [ideal Nyquist pulses](stages/M1_nyquist.md) · [delay range converse](stages/M1_delay_range.md) · [sublinear delay acquisition](stages/M1_delay_growth.md)
* [Eight layers](stages/M2_streaming.md) · [precision and text bypass](stages/M2_precision.md) · [blind triplet](stages/M2_blind.md) · [gapped streams](stages/M2_gaps.md) · [Gaussian fades](stages/M2_rms.md) · [integer reference](stages/M2_integer.md)
* [Hardware](stages/M3_hardware.md) · [identification](stages/M3_identifiability.md) · [local separator](stages/M3_separator.md) · [all-cycle scan](stages/M3_scan.md) · [growing-band solver](stages/M3_sparse.md) · [measured error test](stages/M3_certificate.md) · [dyadic postcheck](stages/M3_dyadic.md) · [complete moment quotient](stages/M3_signature.md) · [angular registration](stages/M3_band.md) · [one linear record](stages/M3_trajectory.md) · [continuous spectra](stages/M3_continuum.md)
* [Exact compatibility](stages/M3_compatibility.md) · [design and rejection](stages/M3_design.md) · [physical one-port model](stages/M3_one_port.md) · [sharp one-port test](stages/M3_physical_test.md) · [double root](stages/M3_physical_stability.md) · [sparse regular inverse](stages/M3_physical_chart.md) · [device group](stages/M3_device_group.md) · [unseparated metric](stages/M3_device_metric.md)
* [Positive-distance mismatch](stages/M3_closure.md) · [sharp demixing gain law](stages/M3_gain_law.md) · [near-linear removal test](stages/M3_peeling.md)
* [Review 1](stages/M4_audit_pass1.md) · [Review 2](stages/M4_audit_pass2.md) · [Review 3](stages/M4_audit_pass3.md) · [reproduction and code map](stages/M5_reproduction.md)

The optional `python -X utf8 -B repro/snapshot_baseline.py --check` needs the original read-only local source layout. It is separate from the portable suite. To update a maintained copy after code or prose changes, review the differences, build the Markdown book and offline reader without `--check`, then run `repro/run_all_umt3.py --record` to reissue the reference receipt. Do not use receipt refresh to bypass a failed mathematical test.
