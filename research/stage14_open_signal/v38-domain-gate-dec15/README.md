# V38 — out-of-family single-capture gate: no host admission

Anchors: [original V37](https://github.com/20171806011/EM-FloatFormer/commit/6c04b886fad45a02925844605046c963c9cd1513) and [independent V37 reconstruction](https://github.com/20171806011/EM-FloatFormer/commit/13c721c7bcebf4bb930c480199ad68f7f42ebd28). This comparison uses synthetic
signals, not RF recordings, G2, a Qwen model or learned host.

| Condition | B_ORIG strict /64 | C_L12 strict /64 | RAW original strict /64 | R_PHASE strict /64 on fresh repair split |
|---|---:|---:|---:|---:|
| Standard 20 dB | 64 | 64 | 64 | 64 |
| Standard 8 dB | 64 | 64 | 64 | 64 |
| Slow 8 samples/symbol | 16 | 36 | 64 | 37 |
| Slow 12 samples/symbol | 11 | 37 | 64 | 28 |
| Off-grid carrier offset | 0 | 0 | 64 | 64 |
| Carrier sweep | 0 | 0 | 64 | 64 |
| Nonrectangular pulse / light two-path | 64 | 64 | 64 | 64 |
| 0 dB boundary (diagnostic only) | 23 | 11 | 0 | 12 |

Independent units are 64 mothers **per condition and per held split**.
Four paired layouts and ten query branches share each mother. Strict
success requires correct localized class, correct actual true intervals,
all actual negative rejections, and both reference swap and movement
checks. The main stages each use one main and one reference capture per
query; historical four-capture P2 results are separate acquisition context.

The compact C_L12 and R_PHASE each classify/localize 256/256 for **each**
class in all seven primary cells. In both off-grid and sweep on the
**same independent repair-held mothers**, C_L12 returned 0/512 true
intervals and R_PHASE 512/512, with identical 9,472 B parent digests and
class outputs. A local phase-compensation repair therefore fixes these
specific tested synchronization failures without storing more. It does
not fix slow-clock identity: R_PHASE returns 348/512 and 304/512 true
intervals in the two slow-clock cells. Their strict mother intervals
are about [40.93%,73.53%] and [27.84%,60.59%]. This includes independently
drawn channels, shorter messages at fixed packet duration and delay,
not an isolated contrast of clocks alone.

Both compact stages actually reject every tested primary absent reference,
including each novel 2-edit, 5-edit and contiguous-burst family; no primary
false admissions or negative abstentions. This cannot outweigh the true
references that are rejected or not answered. Zero false admissions
over 64 independent mothers gives a one-sided 95% upper bound of
4.57% for average mother-level event probability, not <1%. The sparse
flat8 magnitude-only control goes to class+region 4/8 and falsely admits
32/32 negatives; the ordinary result is not a power-only shortcut.
This control keeps the exact main sample magnitudes; there is no
separate large matched-power suite or RAW phase-erasure gate.

RAW reads identical observed waveform/reference data and no casewise
truth; it uses a broader simulator-informed nuisance menu and 65,536 B
of raw main data. It passes all seven primary cells. This localizes a
failure of the compact pipeline/clock readout in these synthetic tests,
not an equal-byte proof that compressing the records is impossible.
At 0 dB RAW rejects all 512 true references; no physical or universal
nonidentifiability claim follows. R_PHASE returns 428/512 at 0 dB
and falsely admits 20 negatives; the cell remains non-gating.

Keep the specific carrier repair and class evidence as engineering
diagnostics, but **stop local phase patching and block Qwen admission**.
A next separately authorized plan should test a clock-aware identity
representation before sealing and compare raw and compact with matched
demodulation/verification, rather than merely tuning the same fixed
four-sample reader.

## Full execution evidence

- [Frozen original baseline and prespecified candidate](v38-base-execution.tar.xz)
- [Single conditional repair, fresh dev/held and four-split audit](v38-sole-repair-execution.tar.xz)

Unpack the sibling directories and follow EXPORT-NOTES.md. Both contain
the actual synthetic case-level archived scores, source, locks and paired
truth joins. They exclude private waveforms, real data, weights, credentials
and caches. Readbacks can independently reconstruct gates from actual
returned intervals without resimulating. Original producer stages in
sequence: 11.605 s + 92.097 s + 15.690 s + 125.548 s ≈244.94 s wall on
one CPU/thread; peak recorded RSS 80,482,304 bytes. Toy and independent
replay overhead separately small. No spend or host launch.
