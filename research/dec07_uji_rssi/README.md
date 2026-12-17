# Q16: Are extra Wi-Fi fingerprints useful on held-out phones?

On 714 scans by nine phone IDs absent from UJIIndoorLoc's official
training split, a reader using the eight strongest AP IDs alone got
602 building-and-floor labels right. Adding the correct signal strengths
raised that to 654. However, keeping 16 APs instead of eight **lowered**
accuracy for all three primary readers. The same reader family and
published split were used throughout; no re-fit on validation phones.

| Top AP budget | ID mask only | Absolute RSSI | Pair-offset RSSI | RSSI permuted within query |
|---|---:|---:|---:|---:|
| 8 | 602/714 (84.31%) | 654/714 (91.60%) | 652/714 (91.32%) | 624/714 (87.39%) |
| 16 | 562/714 (78.71%) | 621/714 (86.97%) | 615/714 (86.13%) | 555/714 (77.73%) |

The offset reader at eight APs fixed 56 mask errors and introduced six
new ones, so the net gain does not imply each additional magnitude was
useful. At eight APs it beat mask-only on eight unseen phone IDs and
tied on one. The shuffling control still preserves a signal-strength
histogram and a strongest-selected mask: it is not a zero-information
baseline. The absolute reader did not need offset removal to benefit
from the original strengths. An almost saturated building-only result
(713/714 with 8-AP absolute strengths) distinguishes this from a
substantial new ability to recognize novel buildings.

## Physical shift control

With the selected APs frozen, adding +15 or −15 dB to all query
strengths gave 647 and 618 correct with the 8-AP absolute reader.
The pair-offset reader stayed at 652 for all three conditions; one
selected reference changed in each shifted arm, which is possible
because pairs with fewer than three shared APs use the absolute
fallback. The offset reader fits a separate median difference per
candidate on currently shared APs. It sees no phone ID or new
calibration sample. This checks an imposed uniform shift with no new
detection/censoring; it does not establish that actual differences
between phones are just an additive shift.

## Takeaway and limits

Under this fixed Jaccard shortlist and distance rule, more retained weak
observations can worsen answers. An optimized 16-AP reader could always
choose to ignore the extra observations; this is not a lower bound on
16-AP capability or a claimed information loss. The apt next comparison
would hold the 16-AP mask fixed and use a training-only reliability rule
to suppress spurious weak APs, with recordings from a new campaign.

This archive is from one campus and its devices, collection locations,
operators and sessions are not randomized. Phone IDs are dataset labels,
not claims about unique physical units, and no metric treats adjacent
scans as independent trials. Train and validation may share physical
locations. Nothing here measures energy, time to transmit a longer
record, absolute gain calibration, or inference on raw waveforms.
The new result is empirical; no new mathematical theorem or Lean
verification is claimed.

## Reproduce

[Protocol fixed before scoring](PROTOCOL.md) · [All counts](results.json).
The archive is not redistributed. The script computes its SHA-256 before
reading. Python 3.12 and NumPy 2.3.5; two full replays produced identical
aggregate JSON. Only aggregate results and scripts are published.

```bash
curl -fL https://archive.ics.uci.edu/static/public/310/ujiindoorloc.zip -o uji.zip
sha256sum -c prescore.sha256
OPENBLAS_NUM_THREADS=1 python3 replay.py uji.zip | diff -u results.json -
```

Data: [UCI archive](https://archive.ics.uci.edu/dataset/310/ujiindoorloc) and
[Torres-Sospedra et al., 2014](https://doi.org/10.1109/IPIN.2014.7275492).
