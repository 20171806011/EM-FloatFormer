# UMT-1 · Offline research edition / 离线研究版

[Read offline / 离线排版版](UMT_READER.html) · [Monograph / 论文](UNIFIED_MASTER_THEOREM_MONOGRAPH.md) · [中文导读](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#guide) · [Proof and certificate ledger / 验收矩阵](UMT_ACCEPTANCE_MATRIX.md) · [Milestones](STATUS.json)

The proposed **universal strictly positive redundancy threshold is false**. [ED0 and ED0a](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#ed0) are counterexamples, not unfinished steps. [GE5](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#ge5) gives a criterion on a compact posterior menu when the coding match holds. For the two-bank service use [FW7](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#fw7) for the minimum additional rate, [SC7](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#sc7) for a shared cap, [FI1](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#fi1) for interleaving at a fixed deployment reserve and [QC3](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#qc3) when the ideal edit first binds. None is a hardware performance guarantee.

**不要直接把纳特换成准确率。** [DR4](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#dr4) 区分停止证书与实际要执行的策略；[DR5](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#dr5) 区分已作答错误率、错误且已作答的概率和包含拒答代价的风险。零额外冗余、正门槛、不可行都可能出现，须先明确旧服务、观测顺序、受保护的动作和编辑半径。

## Short routes through the proofs / 阅读路线

| Question | Start here |
|---|---|
| When do information and risk agree on stopping, including refusal? | [DR1–DR6](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#dr1), [BK1–BK9](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#bk1) |
| How much is lost if a net sign authorizes the wrong tree? | [RG3](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#rg3) gives the exact net interval. [RG6](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#rg6) treats interrupted panels. [PC2](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#pc2) gives the minimax binary price. |
| What is the combined price of rank, edit radius, probes, frame and lookahead? | [UM1–UM3](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#um1); for the deployment-reserve transition see [ZR1](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#zr1) |
| Is any rank bound sufficient on unequal, fixed site experiments? | [SL3–SL4](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#sl3), [LH1–LH5](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#lh1) |
| How much memory at a particular finite length? | [SL7](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#sl7), [SF1–SF2](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#sf1): four signs and 60 million signs |
| Does phase cost reads? | [EQ1–EQ10](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#eq1), [GX2](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#gx2), [CL7](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#cl7) |
| Which baseline results are recovered? | [Reductions and boundaries](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#synthesis), [source snapshot](UNIFIED_MASTER_THEOREM_MONOGRAPH.md#sources) |


## Replay / 一键复核

Use **CPython 3.11 or newer** with the standard library, with no optimization. Extract the files without text conversion. In PowerShell or a UTF-8 shell, from this directory:

```powershell
python -B -X utf8 repro/run_all_umt.py
```

The runner checks assembly, invokes every certificate with assertions enabled and stops on an error, missing PASS, stderr or changing inputs. An additional instrumented pass [checks executed divisions and powers](repro/check_numeric.py) in the mathematical programs and their rational helper. This pass supplements unmodified runs of all certificates. No Internet, training, notebook execution, third-party packages or sibling projects are required. To compare with the release receipt and check the manuscript separately:

```powershell
python -B -X utf8 repro/run_all_umt.py --verify-record
python -B -X utf8 repro/build_umt_monograph.py --check
```

The first command also replays the full set. `REPLAY.json` stores the ordered outputs and the SHA-256 of each staged Markdown source, audit, program, this guide, the assembled manuscript, offline reader and ledger. The receipt is for reproducibility, not an external signature. The changing milestone log, the receipt itself, the transport archive and local launch or progress logs are not inputs to its hash. A changed source, line ending, or different printed output can cause a receipt mismatch even if a new independent replay passes.

## Reading and editing / 阅读与维护

Open [UMT_READER.html](UMT_READER.html) locally in a modern MathML-capable browser. It is a self-contained reading copy: no fonts, scripts or equations are fetched. Press **/** to search by proof ID or title, click a formula to see its exact LaTeX, or switch themes. Use **Contents** on a narrow screen. All mathematical text is present without JavaScript. The linked ledger is a separate local Markdown file.

The canonical monograph is UTF-8 Markdown with inline and display LaTeX. Use a math-capable reader. Its named anchors point to exact proof locations. All statements, including the analytic arguments behind finite interval subproofs, are in the monograph. `stages/M4_audit_pass*.md` summarize independent internal reviews; the original `stages/AUDIT_pass*.md` files retain criticism of pre-repair drafts and additional explorations. The matrix refers to the **incorporated** proofs, not every extrapolation in an audit. A successful run is not a proof-assistant certificate.

For maintainers: edit a source chapter in `stages/`, then run `python -B -X utf8 repro/build_umt_monograph.py` without `--check` to regenerate the manuscript. After changing mathematical text or the reader engine, also regenerate the companion with `python -B -X utf8 repro/build_reader.py` (optional publishing dependency: Pandoc 3.8.3; use `--check` to compare a fresh rendering). The standard-library replay does **not** run Pandoc: it validates source digests, every original TeX annotation and label, embedded assets, navigation and bookmarks in the supplied reader. Only after reviewing changes, `python -B -X utf8 repro/run_all_umt.py --record` writes a new receipt following a successful replay. `python -B -X utf8 repro/package_umt.py` creates a local handoff ZIP; append `--check` to validate an existing ZIP against the current sources and receipt without changing it. The extracted directory does not need a second copy of the ZIP.
