# The minimum useful feedback dimension is nonmonotone in the shared-zero bound

This is the **resetting** shared-zero model of the [previous six-channel theorem](https://github.com/20171806011/EM-FloatFormer/commit/9179c0e3cc79fad33d9f02840a95f319039b8c3d), not the [temporal-persistence model](https://github.com/20171806011/EM-FloatFormer/commit/27287a2c9751ed36c3d220135670e6f5877bdce5). Each shot reads one fixed registered scalar per channel, with independent admissible errors of radius η>0, a fresh common bias of certified radius B, and equal gains κ. All sign assignments are independently possible. Energy is the sum of absolute pilot amplitudes divided by κ, with a hard worst-path budget. Put b=B/η and measure energy in units η/κ.

| Shared-bias radius ratio | First dimension with strict adaptive pilot-energy savings |
|---|---:|
| b=0 | No such dimension |
| 0<b≤1/2 | Not determined here; at least 6, finite upper bound below |
| 1/2<b≤2/3 | 6 |
| 2/3<b<3/2 | 5 |
| 3/2≤b≤∞ | 6 |

The nonmonotonicity is in the **dimension threshold relative to the best fixed policy**. It does not assert that absolute adaptive energy increases when bias uncertainty decreases. All constructive energy comparisons have strict margins; equality at an error boundary can leave a common report.

A fixed schedule on n≥2 channels has infimum nT, T=1+min(b,1), by the unchanged-output single-bit collision and fixed sequential axial strategy. The [four-channel lower bound](https://github.com/20171806011/EM-FloatFormer/commit/c3df9162dc68e21cd881a3390feb8c30ee510e1a) applies at all b. At b=0, answering zero for every coordinate driven at magnitude at most 1 on the true all-positive path, and its exact value on stronger coordinates, preserves any never-strong coordinate as a possible flip. Thus even feedback must drive each coordinate above 1 on that path. T=1 and fixed scheduling matches.

The remaining ingredients are:
- **Five-channel constructions in the middle band.** A first rank shot leaves at most two candidate sign worlds. One axial dark-reference probe then distinguishes any pair. For b≤1, drive all channels just above 1+b/2. For 1≤b<3/2, drive four just above 1.5 and one just above b+0.5. Approaching the strict thresholds gives costs 6+3.5b and 8.5+b respectively when n=5. These beat 5T exactly on the stated open middle band. The real collision proof and scoped optimization are in [the five-channel construction note](construction/README.md).
- **Six-channel constructions outside that band.** For 1/2<b≤2/3 use six identical amplitudes just above 1+b/2 and at most one axial probe just above T. The limiting cost 7+4b is below 6T. For b≥3/2, the [prior unequal six-channel construction](https://github.com/20171806011/EM-FloatFormer/commit/3eb3017b3066957f32478b59b41e86395ccd314a) already works for b≥1 (energy 11.58 < 12).
- **Five-channel lower bounds completing both side bands.** [The separate proof note](lower/README.md) retains suitably shaped sign sets along one genuinely common transcript. For small b its twelve-state residual and pendant-square lemmas use the actual finite bias radius; for large b the two potentially wide bias placements of the previously published proof fit inside b=1.5. The equality 5T is insufficient for any adaptive decision tree in either side band.

For any 0<b≤1 the uniform one-follow-up construction works in dimension n whenever n>2+2/b. Therefore a finite saving dimension exists for every strictly positive bias radius, even though its exact value for b≤1/2 is not known here.

These are mathematical guarantees under calibrated hard error bounds, not a bound on electronics or wall-plug energy. The exact optimal adaptive energy when a strict advantage exists and the smallest dimension for positive b≤1/2 are not settled here.

## Reproduction with Lean 4.19.0

```sh
lean --trust=0 -DwarningAsError=true UniformRank.lean | diff -u uniform-axioms.txt -
python3 verify_phase.py | diff - phase.tsv
python3 verify_caps.py | diff - caps.tsv
sha256sum -c SHA256SUMS.txt
```

The root Lean file checks the any-channel sufficient no-three-world inequality for the uniform shot (and its six-channel energy comparison). The construction and lower-bound notes give the scope of their other Lean files. The first Python script uses exact difference constraints across every three-world choice in five discrete fixtures and two six-channel fixtures, including positive (ambiguous) controls at equality. The second script checks integer versions of the constructive bias/shape inequalities. Neither finite replay supplies the full continuous proof; see the proof notes for their mathematical and Lean scope.
