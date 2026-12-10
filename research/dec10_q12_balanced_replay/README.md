# Q12: matched edits, shared randomness, and what an evidence citation can support

**中文摘要。** 要检验一句回答真的随所引证据而变，不能只看“改了以后准确率下降”。先把所问窗和对照窗的替换做成可逆、同样处理的实录编辑，再在预先声明的同一随机输入下，逐条核对原答正确、改所问窗后答案跟随真值翻转、改无关窗后答案不变。三臂单独都是 80% 正确，联合却可以只有 40%，也可以有 80%；没有逐条对齐就不能报告确定的联合通过率。即使三臂全过，也不能由此读出模型内部查阅顺序，或不经核验就排除处理链暴露的替换提示。

This is a minimal **Q12 response dependence** audit, not a new accuracy result for the Stage 10 host. Given a claimed time/frequency window and a declared allowable physical edit family, it tests whether a frozen reader's typed answer, under a specified common noise input, follows the independent signal comparison at the claimed address and survives an unrelated edit. It is a conditional behavioral statement on the tested replacements. It cannot establish a particular hidden representation, exclusive dependence, or natural causal necessity outside those alternatives.

### What is new relative to the pinned baseline

- [Stage 10 verdict and packet](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage10/README.md) stop the native learned host at Gate 1. [Q11](https://github.com/20171806011/EM-FloatFormer/blob/4de215cb4fa461aedec3ce6b8e84b3edea78d9f0/research/dec09_q11_stage10_archive/README.md) found only 58/256 archived swaps preserve both status bytes. The full receipt here must freeze **all** visible status/metadata, not just a trusted-update bit.
- [C5](https://github.com/20171806011/EM-FloatFormer/blob/0433fdd18fc3e64a9cc122f88d7ea85c924811cb/research/dec10_c5_causal_criteria/README.md) already distinguishes a paired summary edit from direct internal phase decoding. We do not repeat its four-cell donor/role counterexample. [Redundant windows](https://github.com/20171806011/EM-FloatFormer/blob/c00ef7f81cf7e6bd3db3150d02debcff1145f959/research/dec09_q12_redundant_citations/README.md) show why a single window's insensitivity doesn't prove non-use. [Shared gain](https://github.com/20171806011/EM-FloatFormer/blob/982092945404b31be69fa5c6e19afab42c4671e1/research/dec09_q12_shared_nuisance_edits/README.md) cautions that equal edit size does not hold the receiver's nuisance state fixed. [Q13](https://github.com/20171806011/EM-FloatFormer/blob/3dfed765c7ed7ca36987f67d60757684c1e7dd63/research/dec10_revision_contracts/README.md) separates local write preservation from repairing an upstream incorrect answer. None supplies the common-random-input **three-way joint** statistic or the reversible raw-frequency panel here.

### Public replay result

24 hash-verified original BRAMS recordings on four nights; no host runs, training, or active transmissions. Raw receiver audio is public, with each parent SHA independently reverified as pinned in [the previous holdout](https://github.com/20171806011/EM-FloatFormer/tree/274cdd6dd73b19f0ecd0a23b8a3f1213bc942858/research/dec09_brams_localizer_holdout); no injected version, archive host outputs or natural echo labels are used. The procedure asks only which of two exact frequency-bin powers is larger in a specified old tile. The alternate is an **offline swap of complex Fourier coordinates**, not an alternate independently recorded scene.

| Offline reader/control | Correct factual / 192 | Correct target replacement / 192 | Correct sham / 192 | All three on same triple / 192 |
|---|---:|---:|---:|---:|
| Read queried frequency bins | 192 | 192 | 192 | **192** |
| Read the other tile's bins | 96 | 96 | 96 | **0** |
| Only matched status + invariant waveform summary (can abstain) | 80 | 80 | 80 | **0** |
| **Invalid**: supplied factual truth and generic “some edit” flag | 192 | 192 | 0 | **0** |
| **Invalid**: supplied factual truth and “queried slot edited” flag | 192 | 192 | 192 | **192** |

The matched foil answered 160/192 at each arm (80 correct, 80 wrong); no selective abstention can create positive signed credit for a genuinely matched view. The deliberately invalid rows are adversarial scorer checks; their hidden flag and factual truth must never be passed to a candidate. The second invalid row shows why even a perfect numerical joint score is not proof if the matching/masking receipt is absent.

All 192 exact edit realizations per pooled role have **the same** sample-distance distribution, by using each actual edited waveform once as relevant and once as a sham under the two late questions. Individual target and sham edits to different windows are not claimed to have equal norm. The experiment controls measured invariants, not every possible edit artifact. Other proof and physical limits are in [THEORY.md](THEORY.md) and [REPLAY.md](REPLAY.md).

[Per-file and per-night result](RESULT.json) · [Fixed protocol](PROTOCOL.md) · [Kernel coverage and replay](COVERAGE.md)
