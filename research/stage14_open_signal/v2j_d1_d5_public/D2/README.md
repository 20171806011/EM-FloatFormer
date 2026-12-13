# D2 | What identical FP32/BF16 pass counts do and do not imply

**Scope:** V2J-523eae92-D5-20261213, D2 only. One Linux A4 sentinel, TIMING/full116/2241900, same frozen FP32 readout on FP32 and once-rounded BF16 inputs. No training, private arrays, native replay, new arm, physical result or release decision. **PARTIAL / DIAGNOSTIC_HISTORY_ONLY / NO_GO.** All prior gates and nulls (including multi-seed B and L) remain untouched.

## Evidence and question

[Public pin](https://github.com/20171806011/EM-FloatFormer/tree/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal/v2j_a4_linux_sentinel/):
- README.md lines 7–15, 21: 512 logical pairs per slice; W counts both members correct. No public per-member predictions.
- SENTINEL_SUMMARY.json lines 12–40, 49–79: the sole numeric input. Its exact public UTF-8 bytes are embedded and Git blob SHA-1 checked (4d1c55b533a2975ff509e090bb9b0754eb7196d6).
- scoring/README.md lines 32–33, 51: members i and i+n within slice, no pooling across slices; single seed is not five-seed B/L.
- scoring/a4_panel.py lines 194–204, 233–240, 259–266: timing errors are aggregated separately; native pass sets are formed internally, but the partial summary exports lengths only.

P's signed half-width means, −61.906379133462906 and −61.91325268149376 samples, differ by about −0.00687355 (BF minus FP), far beyond the stated moment tolerance. Thus continuous outputs are not identical on the shared targets. The **P pair-pass set** may or may not have changed. ID already illustrates why differing moments need not imply any pass flip.

## Exact margin-only identification

Let x,y be FP/BF pass counts and j the joint count. The ordered table is (both, FP only, BF only, neither) = (j,x−j,y−j,n−x−y+j). Its nonnegativity is necessary and sufficient: divide the n logical pairs into four disjoint blocks of exactly these sizes. Hence every integer j from max(0,x+y−n) to min(x,y) occurs. Total flips d=x+y−2j range from |x−y| to min(x+y,2n−x−y), step 2.

| Slice | x=y | j | FP only = BF only | d (even) | max d/n |
|---|---:|---:|---:|---:|---:|
| P | 432 | 352–432 | 0–80 | 0–160 | 31.25% |
| ID | 512 | 512 | 0 | 0 | 0% |
| H | 424 | 336–424 | 0–88 | 0–176 | 34.375% |

P permits (432,0,0,80) and (352,80,80,0). These are not observed tables. The bounds are sharp given the margins, not claims about what this particular trained network can generate.

## Synthetic moment-preserving witnesses

For each precision, let c, a, s denote the public absolute center, absolute half-width and signed half-width error means. Use k=W for P/H and 256 for ID. Assign h=(a+s)n/(2k) on k pairs and h=(s−a)n/[2(n−k)] on the rest. Set endpoint errors to (c−h,c+h) on both members. Exact rational arithmetic reproduces all 18 published decimal means. Under the **abstract** rule that both endpoint errors of both members have magnitude ≤128, all successful synthetic members have maximum absolute endpoint error <21, all failures >409. Compare a fixed FP layout with cyclic shifts of whole BF pairs; all feasible overlaps occur without any moment changing.

This is not a native evaluator replay. Synthetic errors are freely assigned rational numbers, not outputs of the frozen readout on paired inputs, and an arbitrary permutation need not respect the same signal, target or precision-rounding relationship. No claim of FP32 representability, valid receipts, input provenance, model reachability or observed discordances follows. The true joint table would require separately authorized aggregate extraction from validated aligned pass sets.

## Minimal disclosure and hypotheses

Only if separately authorized, verify same arm, readout, slice, seed, order, both-member rule and complete logical domain before any local counting. With n,x,y already public, release just the integer j per ambiguous slice (P,H), not indices, arrays, scores, examples or per-member predictions. ID requires no extra count. For P alone, one bit d>0 suffices if the only question is whether any pass changed. Under the margin-only model the P,H tables have 81×89=7,209 possibilities: a joint fixed-length code needs 13 bits, or 7+7 separately. This is data minimization, not a differential privacy guarantee.

- Fixed-panel identity is exactly d=0, not a hypothesis test.
- Directional imbalance concerns Pr(FP only)=Pr(BF only). Under independent, fair discordant directions conditional on d, the two-sided exact McNemar p is min(1, 2×sum_{i=0}^{min(x−j,y−j)} C(d,i)/2^d). Here every d>0 gives p=1 because loss=gain. At d=0 there is no directional information (code convention p=1). This cannot show stability or equivalence.
- Population mismatch Pr(discordance) requires an appropriate sampling model and a predeclared tolerance. Only for independent identically distributed logical pairs, d=0 would give a one-sided 95% exact binomial upper limit 1−0.05^(1/512) ≈ 0.5834%. These historical slices do not establish independent parent sampling. No inference across seeds, clusters or platforms is claimed.

## Reproduce

Run `python3 -I -S -B d2_pairs.py` from this directory with Python 3.10+ and no optimization. No packages, filesystem inputs or network required. Checks: 87,380 ordered mask pairs (n=1..8), nine invalid cases, exact test edge values, 81+1+89 synthetic tables across the three slices, all 18 moments. The script tests arithmetic and synthetic constructions only.
