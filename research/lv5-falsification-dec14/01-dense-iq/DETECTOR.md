# #48: late reference search without quiet-majority segmentation

**Status: PASS_DEVELOPMENT_PROXY. Not a G2, physical receiver, or 4B result.**
Work key EMF-6ba57aef-ec138e98-FALSIFY-20261214. This is the public
development portion; the independent custodian's confirmation and source
screen are separate. All releases contain code, synthetic development hashes
and anonymized metrics, not production packets, private assets or prior holdouts.

## What changed

[The legacy arithmetic reader](https://github.com/20171806011/EM-FloatFormer/blob/ec138e98508d26c5a6af527bda5f928e606af83f/research/stage14_open_signal/v2j_c_same_rho_audit/content_decoder.py)
requires a >32-of-64 byte-identical quiet row and exactly two long runs.
`content_decoder.py` is that file unchanged. On all six public development
pages the largest multiplicity was **1**, and it rejected every query with
NO_STRICT_QUIET_MAJORITY. This exposes a segmentation prerequisite, not
information loss in the actual deployed packet.

`dense_reader.py` instead computes signed plus/minus projections, scores all
7424 legal sample starts jointly with their phase, and refuses absent or
ambiguous matches. No caller supplies windows, counts, event IDs or start/end
priors other than the declared **769** length. Its results condition on an
approved matching projection; read [the analysis](DERIVATION.md) before
extrapolating. The finite test does not show generalization to arbitrary
capture phase, timing drift, overlapping pilots, neural users or other hardware.

The synthetic projection emulates the public 307-dimensional companded
feature law in float64, followed by a fixed orthonormal DCT basis, gain
one and round-to-nearest binary32 then BF16. It produces 64 active rows;
52 deliberately inert rows merely preserve framing. This is **not** the
pinned Linux G2 encoder: no private checkpoint, production per-page calibration
or 116-slot integration was used. No power-only attribution is made.

## Public development observations

Three planted twins, six continuous-background synthetic pages. Per reader:

| Measure | Legacy | Dense |
|---|---:|---:|
| Correct positive onset, covering grid, both primary ends and ±64 (each) | 0/18 | 18/18 |
| Above including reverse-order repetitions | 0/36 | 36/36 |
| C absent, abstentions | 6/6 | 6/6 |
| Order invariance, including refusals | 24/24 | 24/24 |
| A/A′ byte-identical reply, including refusals | 6/6 | 6/6 |
| Correct A/B location exchange across twins | 0/3 | 3/3 |

18 positives are 12 distinct page×target cases plus 6 gauge repeats,
not 18 independent recordings. All three cyclic-dot screens and exact raw
gates passed; across pages raw positive peak ≥0.998048, gap ≥0.164497 and
negative peak ≤0.076160. From the first order, maximum dense cost 0.004296
(rounded up), minimum disjoint gap 1.021489 and minimum overlapping gap
0.164428 (both rounded down). No repair or seed retries. The grid metric
compares the entire covering envelope, not just overlap. Primary stops use
s+769; the secondary fitted end was exact only **4/18**, with signed error
−4…+3, bias −0.5 and MAE 23/18 samples including gauge repeats. Do not infer
tail measurement from exact primary localization.

## Reproduction and costs

Linux x86-64, Python 3.12.16, NumPy 2.3.5 and libseccomp.so.2; CPU, one
thread per isolated process. From the package directory:

```sh
sha256sum -c DETECTOR_SHA256SUMS
python3 -I -B development.py > replay.json
python3 -I -B verify_transfer.py | cmp - detector_transfer.json
python3 -I -B test_external.py
```

`detector_lock.json` pins six files before data generation. The development
script checks those hashes, including the independent syscall launcher.
Compare `replay.json` to `detector_dev.json` omitting wall_s, parent_compute_s,
children_cpu_s and RSS; floating-point last bits can vary with the BLAS build,
and text byte counts may vary accordingly. A blinded confirmation is **not**
a public development replay. `verify_transfer.py` checks the original dev
receipt, not the timing-dependent replay. See [EXTERNAL.md](EXTERNAL.md) for
the external entrance and required provenance and production components.

* One transient input 65,536 B/page; retained packet 593,920 B/page. Each
  reference 6,152 B, derived bank 1,310,720 B (≈213×). No caching. The reader
  recomputes 128×64×2560 = 20,971,520 scalar products-of-elements in the
  projection multiply **per dense query**, followed by the 7424×9 scan.
* Six main projections, 96 reference projections (24,576 bank rows),
  24 reader processes and 48 dense queries. Main projection output
  3,563,520 B; repeated input to readers 14,254,080 B. Physical reference
  inputs here are synthetic, 590,592 B total; 125,829,120 B each for
  compiler bank output and reader bank input. READY 144 B, replies 9,586 B,
  isolation locks 9,072 B. With the reader parent relaying, these are
  distinct transport edges. No hidden cache, zero calibration runs, zero
  fitted parameters, no model assets loaded. The deterministic DCT array
  uses 307×2560×8 = 6,287,360 B per projector before temporary allocations.
* 178,176 raw lag inspections, parent process CPU 1.653 s (timed body),
  children CPU 22.573 s, wall 24.488 s, peak child RSS 46,056 KiB, parent
  31,416 KiB. Per-process Linux AS cap 2,999,984,128 B, not aggregate RSS
  or Windows commit. These are recorded execution costs, not model latency;
  RSS is a maximum, not a sum. 0 CU, no training, GPU or network workload.
