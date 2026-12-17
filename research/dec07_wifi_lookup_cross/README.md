# Q16: When do extra Wi-Fi observations help the lookup?

The previous UJI scan result, where eight retained APs outperformed
sixteen, **reverses** on an independent campus. In both archives the
APs used for finding candidate reference records mattered more than
using extra strengths in the final comparison. This is a diagnosis of
one fixed readout rule, not a general optimal memory budget.

Rows below are the same within each archive. The first number in a
column label is the AP budget for Jaccard candidate lookup and its
distance penalty. The second is the budget for the shared-AP RSS
reranking term. AP IDs are archive columns, not new observations;
the cutoff is strongest measured among detected APs.

| Evaluation and number of examples | 8 × 8 | 8 × 16 | 16 × 8 | 16 × 16 |
|---|---:|---:|---:|---:|
| UJI, unseen device labels (714; building and floor) | 654 | 651 | 602 | 621 |
| Tampere, held-out device label (4,648; floor) | 3,950 | 3,926 | 4,045 | 4,086 |
| Tampere, held-out device label and same day excluded (4,648; floor) | 3,859 | 3,833 | 3,975 | 4,007 |

### What was ruled out

- **UJI:** keeping the eight-AP lookup path while expanding the final
  RSS comparison lost just 3 net correct answers. Changing the lookup
  path while keeping final RSS at eight lost 52. Full sixteen-AP memory
  lost 33 net (22 repaired, 55 newly wrong). Both shortlists contained
  a correct building-and-floor label for 714/714 queries. Thus the
  reduction does not require the right class to be completely absent
  from the shortlist. Changes in candidate membership, position, and
  Jaccard penalties within the shortlist are not separated by this test.
- **Tampere:** sixteen APs improved the diagonal from 84.98% to 87.91%
  (392 repaired, 256 newly wrong) and the device-plus-day exclusion
  from 83.02% to 86.21%. In each evaluation, there were improvements
  on 12 of 15 device-label groups with at least 81 scans, with two
  losses and one tie. Mask-only also improved: 3,798 to 3,963. The
  wider lookup path improved shortlist true-floor coverage from
  4,626 to 4,646 in the main evaluation; 8-AP arms abstained on 12
  rows, while the 16-AP arms answered all. Extra strengths by themselves
  did not rescue the narrow lookup path in either archive.
- The warranted design change is to treat the lookup representation and
  the decision representation as separate controls, not to adopt eight
  or sixteen universally. The current experiment did not train a
  selector across sites or discover an advance criterion for which
  path to use.

### Data and limitations

UJI uses the frozen 714-query set from the [earlier split](https://github.com/20171806011/EM-FloatFormer/blob/6d18286f3cf28b4833b7c27eaa179d926a841466/research/dec07_uji_rssi/README.md);
its diagonal values were known, so the crossed arms are a diagnostic.
Tampere is an independent public site. The secondary exclusion removes
the query's calendar day from all eligible references, but allows
references from both earlier and later days. Neither split claims
hardware variation in isolation, modeled device interventions, or
fully held-out physical locations. The phone identifiers are archival
labels and counts are not IID evidence. The control does not identify
raw waveforms, people, or absolute antenna calibrations.

The Tampere published v2 ZIP contains 697 training and 3,951 test
rows aligned across all four files, despite Zenodo's prose giving
687 for training. Only eight official test rows have a device label
absent from the official training partition. We therefore merged both
partitions and removed the entire device label per query. Device and
day are exclusion keys, not readout features. Only aggregate counts,
with anonymous group indices, are included here.

### Reproduce

[Prescore protocol](PROTOCOL.md) · [Counts and paired errors](results.json).
Tested twice with Python 3.12 and NumPy 2.3.5; aggregate output was
byte-identical. Both ZIP hashes and the exact UJI diagonal are checked
by the script. This is an empirical result with no new theorem or Lean claim. It does not
measure device energy or sensor cost.

```bash
curl -fL https://archive.ics.uci.edu/static/public/310/ujiindoorloc.zip -o uji.zip
curl -fL https://zenodo.org/records/1001662/files/DISTRIBUTED_OPENSOURCE_version2.zip -o tampere.zip
sha256sum -c prescore.sha256
OPENBLAS_NUM_THREADS=1 python3 cross.py uji.zip tampere.zip | diff -u results.json -
```

Sources: [UCI UJIIndoorLoc](https://archive.ics.uci.edu/dataset/310/ujiindoorloc);
Lohan et al., [Tampere dataset and benchmark software](https://zenodo.org/records/1001662)
and [collection paper](https://www.mdpi.com/2306-5729/2/4/32). Do not
redistribute any working ZIP from this replay.
