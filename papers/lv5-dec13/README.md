# LV5 · Five draft papers and source map

**Editorial snapshot: 13 December 2026, UTC.** The five papers organize the mathematics developed during the latest research cycle. Earlier results appear where they supply prerequisites or motivation. This is a set of pre-submission drafts, not a universal LV5 theorem, publication announcement, or independent formal proof of every sentence in the drafts.

| Draft | Central question | Type of result |
|---|---|---|
| [01 · Online memory](01-online-memory.html) | Does offline or predictive compression imply a recursively implementable finite state? | Equal-rank separations; timing and representation distinctions. |
| [02 · Active evidence](02-active-evidence.html) | When do labels, paid observations and restoration slots trade? | Exact finite incidence and scheduling laws. |
| [03 · Freshness budgets](03-freshness-budgets.html) | Can inspecting before and reacting after be priced by one exchange rate? | Exact finite criteria, counterexamples, and scoped asymptotics. |
| [04 · Composition](04-causal-composition.html) | What must an interface expose to preserve feasible end-to-end decisions? | Labelled accept/exit, joint risk, budgets and signal-state coherence. |
| [05 · Safe revision](05-safe-revision.html) | Can a correct update be installed without breaking what was already correct? | Exact constrained-write costs, codebook obstructions, and certificates. |

## 中文导读

这五篇分别问五件事。**在线记忆**问的是：同样的预测秩，为什么有时只要两个状态，有时必须随时域增大？**主动取证**问的是：主动复扫能少记多少，为什么光数总收据会低估代价？**观测前后预算**问的是：先承诺和后反应能否互换，为什么两类预算对最难任务给出同一个数，却在两件具体任务上反向排序？**因果接口组合**问的是：两个模块分别看起来完全一样，为什么接上同一个后续模块就不一样？**安全更新**问的是：期限内更新正确，何时也能保证更新途中一直正确？

最适合承担 LV5 主论文的是 **04**：它给出可以用于判断的接口条件。**01** 适合做独立的短论文切口：一个可复述的反例可以直接排除“预测秩足以控制在线记忆”的自然猜想。其余各篇有自己的操作模型与下界，不宜只作为一篇长文的实验小节。这里的“五篇”是编辑判断，不是已经验证过期刊优先权或投稿适配的承诺。
 
## Suggested reading order

Start with **04 · Composable causal interfaces**. The two-module example explains why a summary can preserve every one-stage marginal and still destroy end-to-end feasibility. Then read 01 for the implementation barrier, 02 for when physical measurements can replace labels, 03 for why evidence timing defeats a scalar exchange rate, and 05 for when a correct answer can be installed without damaging earlier work. These are five complementary contributions rather than five versions of one universal result.

For editing, use the Markdown files. The matching HTML files are standalone and include native MathML; open them locally in a recent browser. `SHA256SUMS.txt` records the delivered bytes.

## Scope and verification

The 67 commit-pinned README paths below were checked for accessibility at packaging. The provenance routes results to their closest draft. **A link here is not a claim that the full result is proved again in a draft.** Use the documentation and named verification record at the pinned commit for exact model hypotheses, axes of comparison, and check coverage. We distinguish kernel-checked declarations, written analysis and exact CPU enumerations. Reused lemmas are not new theorems. The abstract evidence and update models do not establish RF hardware behaviour or device energy.

The already frozen one-read spectral package applies under a uniform relative spectral gap and a short-test contraction condition. Its two dictionaries separately encode a choice of probe and the response to the measured symbol; it does not prove that a second probe can be chosen after a mandatory finite write. The active two-read run investigates that different interface.

The completed passive binary-signal Codex report has its own internal delivery record (not publicly linked). The worker reported a fresh replay; the parent verified the archive and 194 file digests on the earlier cloud instance. It was not pushed to GitHub and is not a new parent Lean verification. The continuous adaptive two-read Codex is deliberately excluded because it had not delivered a terminal result when drafting began. Worker-checked but unpublished operational-budget and rescanning releases are not represented as published. The engineering-only Dot2API candidate designs, GPU and model performance are outside this mathematics issue.

### 01 · Online memory and time

- [causal-global-tape-three-state](https://github.com/20171806011/EM-FloatFormer/blob/b5277cf3b0a803c4f109d65ce9d67304b80af3fb/research/causal-global-tape-three-state/README.md)
- [causal-global-tape-three-state-slack](https://github.com/20171806011/EM-FloatFormer/blob/818367c781561830f8cb9bcc5f182bacb3e2d04e/research/causal-global-tape-three-state-slack/README.md)
- [causal-global-tape-dimension](https://github.com/20171806011/EM-FloatFormer/blob/496a940946f427d242743daf9346b96bd2b566b6/research/causal-global-tape-dimension/README.md)
- [causal-global-tape-balanced](https://github.com/20171806011/EM-FloatFormer/blob/8c7e24d2cb58ff4cbca8903a311e7a85675eceae/research/causal-global-tape-balanced/README.md)
- [causal-global-tape-unbalanced](https://github.com/20171806011/EM-FloatFormer/blob/998c99ad6ec7df6e1749bf9db57d5b493788b944/research/causal-global-tape-unbalanced/README.md)
- [causal-global-tape-binary-gap](https://github.com/20171806011/EM-FloatFormer/blob/3e4b6e207cd020a33012b812e50142852d91017b/research/causal-global-tape-binary-gap/README.md)
- [causal-spectral-memory](https://github.com/20171806011/EM-FloatFormer/blob/6c868d6c4346e3bbe9de6ea2762f91e8d58c1e51/research/causal-spectral-memory/README.md)
- [causal-global-tape-binary-minimum](https://github.com/20171806011/EM-FloatFormer/blob/85bf3c07c0184344509ce4965290d087076bf772/research/causal-global-tape-binary-minimum/README.md)
- [causal-global-tape-amplification](https://github.com/20171806011/EM-FloatFormer/blob/cc6c85d05fd7905dd53c1e04f9c40a6a4e92e5c5/research/causal-global-tape-amplification/README.md)
- [causal-marginal-memory](https://github.com/20171806011/EM-FloatFormer/blob/2c85e822d3a56c36265c9af18972fe38d59b597d/research/causal-marginal-memory/README.md)
- [causal-cyclic-clock-memory](https://github.com/20171806011/EM-FloatFormer/blob/2d33f285c9cb381783b36f4a3e80346ea1d7d511/research/causal-cyclic-clock-memory/README.md)
- [causal-global-tape-lane-access](https://github.com/20171806011/EM-FloatFormer/blob/4a875e9052aaae130d7b91c27786878c971cb8d9/research/causal-global-tape-lane-access/README.md)
- [causal-private-write-memory](https://github.com/20171806011/EM-FloatFormer/blob/69cfe568c12b8a07a64a4dfca526207d8a9cb24a/research/causal-private-write-memory/README.md)
- [causal-finite-horizon-memory](https://github.com/20171806011/EM-FloatFormer/blob/cd25047569356f589c3396b8eb2c7f2e9d9ff612/research/causal-finite-horizon-memory/README.md)
- [causal-arithmetic-memory](https://github.com/20171806011/EM-FloatFormer/blob/d1286d3ff36e314b1735964d34dd6efe890a7067/research/causal-arithmetic-memory/README.md)
- [causal-coin-blind](https://github.com/20171806011/EM-FloatFormer/blob/ea2aa3537e4581c8106fed858df63c593bce93ff/research/causal-coin-blind/README.md)
- [causal-write-order](https://github.com/20171806011/EM-FloatFormer/blob/aa6b2eefa77ddbeef46957d425786f3696019e0e/research/causal-write-order/README.md)

### 02 · Evidence access and calendars

- [causal-prospective-lineage](https://github.com/20171806011/EM-FloatFormer/blob/4045bd76a3af00517bd55d5086910fbae8e4e1d2/research/causal-prospective-lineage/README.md)
- [causal-costed-evidence-order](https://github.com/20171806011/EM-FloatFormer/blob/e5d6d8a6ad508229652fff37712fa2cccedec0b1/research/causal-costed-evidence-order/README.md)
- [causal-evidence-clock-energy](https://github.com/20171806011/EM-FloatFormer/blob/943d939861575313627f421b95977f3c1257c755/research/causal-evidence-clock-energy/README.md)
- [causal-graded-evidence-clock](https://github.com/20171806011/EM-FloatFormer/blob/5b78fb3e37ec5ab71ef520df7840e3e5d57576eb/research/causal-graded-evidence-clock/README.md)
- [causal-hard-energy-evidence](https://github.com/20171806011/EM-FloatFormer/blob/cc056db1bd140123a3b0864de99083f13fdb1844/research/causal-hard-energy-evidence/README.md)
- [causal-traceable-proof-memory](https://github.com/20171806011/EM-FloatFormer/blob/0c5effd6b618043e8245bc9a2c0d2292e2356c6b/research/causal-traceable-proof-memory/README.md)
- [causal-private-traceability](https://github.com/20171806011/EM-FloatFormer/blob/2b33c0e51429b5ffddf1721de234b37101902e6e/research/causal-private-traceability/README.md)
- [causal-reference-quotient](https://github.com/20171806011/EM-FloatFormer/blob/b39d472f057f7bbb8a72460891849c147b26bb90/research/causal-reference-quotient/README.md)
- [causal-tight-traceability](https://github.com/20171806011/EM-FloatFormer/blob/506f6d459938a51e873194105b0fde89cc04b432/research/causal-tight-traceability/README.md)
- [causal-rare-receipts](https://github.com/20171806011/EM-FloatFormer/blob/d7e9b2fd7b9ec3b8ae7a617d338d44b04df7fc94/research/causal-rare-receipts/README.md)
- [causal-receipt-dimension](https://github.com/20171806011/EM-FloatFormer/blob/0f874f6a6f80d67bda3b16139e5a3e747b44588f/research/causal-receipt-dimension/README.md)
- [causal-physical-margin](https://github.com/20171806011/EM-FloatFormer/blob/f7308d2f901bcf6957d85a4db38a525ae07f326a/research/causal-physical-margin/README.md)
- [causal-timed-capacity](https://github.com/20171806011/EM-FloatFormer/blob/54686208a0ef497dfcc2d2aa735e59fbf3bc6e1e/research/causal-timed-capacity/README.md)
- [causal-active-test-calendar](https://github.com/20171806011/EM-FloatFormer/blob/0f96eafe1d3fabec8f52f389c900bd68f0156799/research/causal-active-test-calendar/README.md)
- [causal-erasure-calendar](https://github.com/20171806011/EM-FloatFormer/blob/13783f5677d473e0e876d936a3e98bfffe7d8a82/research/causal-erasure-calendar/README.md)
- [causal-board-readback](https://github.com/20171806011/EM-FloatFormer/blob/abfe6792fd2087609b6355560a9827f9aaf1d155/research/causal-board-readback/README.md)
- [causal-reset-read](https://github.com/20171806011/EM-FloatFormer/blob/c69ac4bb77931d7298ad5895a49f4acc9c527c7a/research/causal-reset-read/README.md)
- [causal-debt-memory](https://github.com/20171806011/EM-FloatFormer/blob/3430f1be9f0c7c76c39ffdb0551bf5766de53ec0/research/causal-debt-memory/README.md)
- [causal-partial-rescan](https://github.com/20171806011/EM-FloatFormer/blob/368e7d201c801156205c29aef1a06a866064ffe6/research/causal-partial-rescan/README.md)

### 03 · Before- versus after-observation budgets

- [causal-freshness-depth](https://github.com/20171806011/EM-FloatFormer/blob/5b39dfc9f7dd18b6eacc229d279fc1a75d8067c2/research/causal-freshness-depth/README.md)
- [causal-binary-exposure](https://github.com/20171806011/EM-FloatFormer/blob/b948d1241923473f5030db456e4999b208906818/research/causal-binary-exposure/README.md)
- [causal-tape-budget](https://github.com/20171806011/EM-FloatFormer/blob/d928f3f9eaf130a886f362645b22bd809cc68210/research/causal-tape-budget/README.md)
- [causal-neutral-read](https://github.com/20171806011/EM-FloatFormer/blob/f754d9f3a1d3fe62971c7e31e8f972b1cebb2bbe/research/causal-neutral-read/README.md)
- [causal-adaptive-freshness](https://github.com/20171806011/EM-FloatFormer/blob/1c337a8d0d6e0f32d30af3c96ca720b9946da78a/research/causal-adaptive-freshness/README.md)
- [causal-approximate-freshness](https://github.com/20171806011/EM-FloatFormer/blob/e8d827bfff7581362844823672cac1fdde1976d5/research/causal-approximate-freshness/README.md)
- [causal-public-audit-time](https://github.com/20171806011/EM-FloatFormer/blob/4152843c1f22e19f52029da829df85ca01e603a3/research/causal-public-audit-time/README.md)
- [causal-cube-stopping](https://github.com/20171806011/EM-FloatFormer/blob/e95b6db5288fc215f67325e0b979a59ed6a5f6a2/research/causal-cube-stopping/README.md)
- [causal-budgeted-influence](https://github.com/20171806011/EM-FloatFormer/blob/5924dbdb980f4feb01ab2aa87bcfd8298cddc6f4/research/causal-budgeted-influence/README.md)
- [causal-ternary-exchange](https://github.com/20171806011/EM-FloatFormer/blob/28a740fa2e5d240a5f8328f5349374f59375e951/research/causal-ternary-exchange/README.md)

### 04 · Composable causal interfaces

- [causal-global-tape-and-composition](https://github.com/20171806011/EM-FloatFormer/blob/72696102c073aa3dcddf4746a26d19e1ae6c3f68/research/causal-global-tape-and-composition/README.md)
- [causal-module-composition](https://github.com/20171806011/EM-FloatFormer/blob/baa0a50c9f85a32f969edce2000cbd4f22b71e6b/research/causal-module-composition/README.md)
- [causal-economic-signature](https://github.com/20171806011/EM-FloatFormer/blob/16b834a3872460aaa79d312795cd6aac3b287744/research/causal-economic-signature/README.md)
- [causal-root-exposure](https://github.com/20171806011/EM-FloatFormer/blob/a809e5d189d82baf6e90743f9317cbabb53a5d42/research/causal-root-exposure/README.md)
- [causal-support-holes](https://github.com/20171806011/EM-FloatFormer/blob/3c89d26456cd572e875d736bf4646801f9b45e73/research/causal-support-holes/README.md)
- [causal-approximate-composition](https://github.com/20171806011/EM-FloatFormer/blob/f98ff52bdb91f1091891c9dbd0abde746366a083/research/causal-approximate-composition/README.md)

### 05 · Safe revision and write constraints

- [causal-revocable-or-summary](https://github.com/20171806011/EM-FloatFormer/blob/703af2a1354dd7d86a2625e87832a0b0aab53e0e/research/causal-revocable-or-summary/README.md)
- [causal-overwrite-any-address](https://github.com/20171806011/EM-FloatFormer/blob/a9b547c85119e965ccc89de81e2b5d007ab6d9c4/research/causal-overwrite-any-address/README.md)
- [causal-overwrite-probe-replay](https://github.com/20171806011/EM-FloatFormer/blob/656873dfb835219cff8841256b12300dfd94d715/research/causal-overwrite-probe-replay/README.md)
- [causal-revocable-witness-update](https://github.com/20171806011/EM-FloatFormer/blob/6d2d9b7ad0ba3548ba47330dc18bf9dcb03d3d8d/research/causal-revocable-witness-update/README.md)
- [causal-live-witness-selector](https://github.com/20171806011/EM-FloatFormer/blob/d393730b96e84d042c2569f2840c8c13d5073682/research/causal-live-witness-selector/README.md)
- [causal-selective-audit-deadline](https://github.com/20171806011/EM-FloatFormer/blob/31036bff17a179d526e35db2e62c947f4f4acc34/research/causal-selective-audit-deadline/README.md)
- [causal-intermediate-protection-price](https://github.com/20171806011/EM-FloatFormer/blob/756d660bef00141049753798e62a57aac1372e94/research/causal-intermediate-protection-price/README.md)
- [causal-exogenous-update-codes](https://github.com/20171806011/EM-FloatFormer/blob/cc38da169317360b3efd2dd6e45be9fe52e65f96/research/causal-exogenous-update-codes/README.md)
- [causal-hint-bandwidth](https://github.com/20171806011/EM-FloatFormer/blob/d90d63223572ac69af20cb23c45450c42b1762cd/research/causal-hint-bandwidth/README.md)
- [causal-safe-code-capacity](https://github.com/20171806011/EM-FloatFormer/blob/10a2fef83fb17ae1d48e04b2eafafd810ea2e4a2/research/causal-safe-code-capacity/README.md)
- [causal-batched-writes](https://github.com/20171806011/EM-FloatFormer/blob/f2689c59414a465acf0ce695235dde451dd1958e/research/causal-batched-writes/README.md)
- [causal-batch-obstructions](https://github.com/20171806011/EM-FloatFormer/blob/b25268dd5644093afb0f63fdb26aa4a3f5406255/research/causal-batch-obstructions/README.md)
- [causal-finite-hint-locality](https://github.com/20171806011/EM-FloatFormer/blob/0613cb1e0d6b4e84f22205cf4216b2ead385e273/research/causal-finite-hint-locality/README.md)
- [causal-protection-conversion](https://github.com/20171806011/EM-FloatFormer/blob/d9fc92b949f12b6f170cc0493658a07be4acfb5f/research/causal-protection-conversion/README.md)
- [causal-protection-peak-rate](https://github.com/20171806011/EM-FloatFormer/blob/c1ee3580dd674dac8a5892b98cd3275297df7987/research/causal-protection-peak-rate/README.md)


