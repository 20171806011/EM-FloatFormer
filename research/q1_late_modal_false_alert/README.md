# Q1: A late-disclosed reference mode has a measurable false-alert cost

**When the right old reference mode is not known until after the recording is compressed, a fixed cache can require M times as many bits at the same hourly false-alert budget.** One addressed rewind after the mode is known can replace those duplicated bits, but merely delaying the answer cannot. For noisy hard-limited symbols the memory lower bound also grows as the inverse square of the surviving correlation.

This is a finite-candidate model of matched continuation discovery in an uncut civilian stream, not a natural-event benchmark. The late mode identifier never labels the true time or even the presence of an event. The full suffix has the same distribution in both worlds unless joined to its old physical reference. The clock, phase frame, allowed modes and equal-sized candidate collars are given; arbitrary unsynchronized onset, novel waveforms outside the admitted alphabet and continuously variable delays are not covered.

See [the model and proof](THEOREM.md), [Lean scope](COVERAGE.md), and [exact CPU fixtures](CHECK.json).

## Distinction from earlier experiments and bounds

- [Stage 9A](https://github.com/20171806011/EM-FloatFormer/blob/ec55c0e41d31148d236a37461aff4e0a0fe74fe9/research/stage9a/SYNC.md) and [uncut asynchronous acquisition](https://github.com/20171806011/EM-FloatFormer/tree/3b43e7d46a92cad49659cb1dd7f275ad02b5db10/research/uncut_iq_discovery) use known template families and study raw timing/CFO or two-stage search. The present limitation is upstream: the physical old reference itself is unpublished at encoding time, so a stronger suffix-only search cannot replace its bits.
- [Unknown event shape](https://github.com/20171806011/EM-FloatFormer/tree/6edf24b390c2c2e4f3c9ff78af93deec95a5b491/research/dec09_q1_unknown_event_detection) and [unknown noise-reference budget](https://github.com/20171806011/EM-FloatFormer/tree/dde110d1ae1e2ea5c136cb28872df37d919de824/research/dec09_q1_reference_budget) have local block distribution changes and different size/calibration frontiers. [Centered versus blind](https://github.com/20171806011/EM-FloatFormer/tree/d0f6398c316f96e8d31118b39b8c880c2a44bd01/research/dec09_blind_envelope_discovery) changes the number of time candidates; here time candidates stay identical when the mode receipt timing changes.
- [Old-support relation](https://github.com/20171806011/EM-FloatFormer/tree/13d2e7d3bb643b9a537096fde36a2eb0a72c4543/research/dec09_q1_q5_onset_relation), [late duration](https://github.com/20171806011/EM-FloatFormer/tree/761fea5d0cfc6a5a01951d8f8f361d9cdbd30224/research/dec09_q1_unknown_duration) and [late recurrence identity](https://github.com/20171806011/EM-FloatFormer/tree/3a486fb816f58946cdfed1d1d262f1e1d271f837/research/dec09_q5_late_identity) need old data after detection or under a recurrence promise. Here the *alert itself* depends on the old-to-new association, and the all-null process retains every nuisance arrival.
- [BRAMS archive full search](https://github.com/20171806011/EM-FloatFormer/tree/e9c3749152f18dce7e87f056072eaf0574ad96ba/research/dec08_brams_full_search) reports off-reference triggers rather than certified natural-event false alarms. This work makes no new BRAMS acquisition, measurement, or reinterpretation of off-reference counts.

Random-access encoding and strong data-processing machinery are classical; see [Nayak](https://www.math.uwaterloo.ca/~anayak/papers/Nayak99b.pdf), [Raginsky](https://arxiv.org/abs/1411.3575) and [Polyanskiy & Wu](https://arxiv.org/abs/1508.06025). The model-specific contribution is the same-null evidence contract, the exact matched cache/archival frontier for a declared number of true read symbols, and the separable timing, mode and correlation costs at a false-alert rate.

## Replay

Use Lean 4.36.0 with built mathlib at commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842, putting the binaries on PATH and built dependencies on LEAN_PATH. From this directory run:

    set -o pipefail
    ./replay.sh | diff -u LEAN_CHECK.txt -

Python 3 uses only the standard library. No waveform or model download is needed.
