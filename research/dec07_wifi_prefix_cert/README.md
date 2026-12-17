# Q4/Q8: Can a Wi-Fi scan tell us when there is no need to read its tail?

Two candidates see the **same** unread AP IDs. Accounting for that fact
yields an exact pairwise worst-case margin, sharper than assigning
independent best and worst cases to the two candidates. In a replay
of two public Wi-Fi archives, however, the exact worst-case rule rarely
justifies stopping early. A classifier often *happens* to agree with its
own eventual answer well before it can guarantee agreement.

Compare set-Jaccard reference lookup with fixed top-16 reference masks,
stable row order, and abstention at zero overlap. The query receives AP
IDs by decreasing observed strength without reading the magnitudes at
the decoder. It is told its final cardinality (at most 16). This is
cached-ID disclosure on archived scans, not an active RF measurement.

| Strictly incomplete queries at 8 IDs | Actually matches the full class | Sufficient guarantee | Guarantee, independent bound |
|---|---:|---:|---:|
| UJI unseen-device, 654 | 501 | 17 | 15 |
| Tampere leave-device-out, 4,408 | 3,514 | 40 | 38 |

At 12 IDs, among strictly incomplete Tampere queries, actual class
agreement was 3,786/4,233, the joint certificate covered 564, and
the independent certificate covered 509. The exact **reference**
guarantee was rarer: 9 at 12 IDs in Tampere and none at 12 in UJI.
Every issued certificate agreed with the full readout. That readout,
as measured against physical labels, got 562/714 in UJI (building-floor)
and 3,963/4,648 in Tampere (floor); agreement is not physical correctness.

Sequentially testing at 4, 8, and 12 IDs, otherwise using the full read,
reduced the class-policy disclosures from 13.94 to 13.83 IDs (UJI) and
15.12 to 14.67 (Tampere). It required an average 3.58 and 3.70
full-gallery passes versus one without the check. These are replays of
a specified policy and counts of passes, not measured timing,
energy, or an indexed implementation. The broad worst-case completion
set and the gallery work make this a poor default transport optimization
as tested. It remains a useful counterpoint to optimistic claims based
only on observed agreement.

## Exact pairwise margin

Fix references A and B, observed prefix P and disjoint possible unread
IDs U. For completions Q with m of those unread IDs and final size k>0,
write x=|Q intersect A|, y=|Q intersect B|, a=|A|, b=|B|. The sign of
J(Q,A)-J(Q,B) is the sign of (k+b)x-(k+a)y, since the two products of
x and y cancel in the cross-multiplication and both denominators are
positive. The prefix part is fixed. Each unread ID adds one coefficient:

| Membership | Coefficient |
|---|---:|
| B only | -(k+a) |
| Both | b-a |
| Neither | 0 |
| A only | k+b |

Choose the m smallest available coefficients to obtain the exact
minimum. An exchange of a selected higher coefficient with an
unselected lower one never increases cost; the minimum is attained.
Equivalently, split the sorted cost into three adjacent coefficient
gaps and use that greedy selection maximizes every low-cost prefix
count. Only four class sizes are needed. In the written strict
example P={0}, U={2,3,4}, A={0,2}, B={0,1,2}, m=1, the true
worst-case margin is +1; independent overlap extremes give -3
because ID 2 is shared and cannot help only B.

For a positive-overlap incumbent, compare this minimum with zero
against all eligible references. Require a strictly positive margin
if the opponent is earlier in the stable ordering, and a nonnegative
one otherwise. If one comparison fails, its completion is a
counterexample to the fixed incumbent reference. Checking only
different-class candidates is a sufficient class test, not complete:
several different same-class witnesses could jointly protect the
class when no fixed incumbent does. This does **not** certify a
top-512 shortlist, RSS reranking, or an actual device day change.

## Reproduction and proof coverage

- Lean 4.19.0 checked six integer statements: comparison cancellation,
  the tail decomposition, sorted-prefix count bounds, the
  nonnegative gap terms and coefficient formulas, and the numerical
  strict example. The exchange proof, rational ordering-to-class
  connection and implementation correspondence are written.
- The exact independent brute-force audit exercised 113,664 minima
  against all possible completions in five-ID cases with nonempty Q.
- The two replays use pinned public ZIPs and the prior held-out device
  protocols. No row-level output, labels tied to people, or scan data
  are published. Repeated aggregate replay was byte-identical.

```bash
curl -fL https://archive.ics.uci.edu/static/public/310/ujiindoorloc.zip -o uji.zip
curl -fL https://zenodo.org/records/1001662/files/DISTRIBUTED_OPENSOURCE_version2.zip -o tampere.zip
sha256sum -c prescore.sha256
lean --trust=0 -DwarningAsError=true Prefix.lean | diff -u axioms.txt -
python3 check.py | diff -u check.txt -
OPENBLAS_NUM_THREADS=1 python3 certify.py uji.zip tampere.zip | diff -u results.json -
```

[Protocol and summary-only correction](PROTOCOL.md) · [Counts](results.json).
Sources: [UJIIndoorLoc](https://archive.ics.uci.edu/dataset/310/ujiindoorloc),
[Tampere v2](https://zenodo.org/records/1001662), and
[Mann et al., set-similarity filters](https://www.vldb.org/pvldb/vol9/p636-mann.pdf).
That comparison literature supplies context, not a claim of priority
for cross-multiplying Jaccard scores. Earlier
[lookup/reranking split](https://github.com/20171806011/EM-FloatFormer/blob/47677c6bd16b22551316d9f2de67a484bf1568d3/research/dec07_wifi_lookup_cross/README.md).
