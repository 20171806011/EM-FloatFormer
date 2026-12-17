**I would keep the reversible frontend, but stop asking it to be the entire perceptual system.** My recommended experiment is to preserve the existing raw-I/Q path, add a small question-blind encoder that can compare distant parts of a capture, and test whether its **final BF16 tokens** make physical relationships easier to read. Do that **before attaching the new encoder to Qwen**. If the old tokens already pass that test, skip the new encoder and spend the next training run on language alignment instead.

The north star should be operational: **encode a previously unseen capture once; after the encoding is fixed, ask several previously unseen questions; require the answers to change correctly when the physical evidence changes, remain stable when only a nuisance changes, and abstain when the observation cannot distinguish two explanations.** A system that does that across held-out physical acquisition groups has demonstrated something stronger than caption fluency. A system that can also give precise measurements has demonstrated an additional capability, not merely a better version of the same score.

**Evidence boundary.** I rechecked the local Stage 12 audit notes, Stage 14 reports, M3B configuration and decision code, CSI implementation, public-data split policy, and Stage 15/16 gate auditor. I did not see the remediated six curve files or a new L4 baseline in the local results directory at inspection. The remediation status is therefore Teamwork’s report, not a result I independently observed. No files were changed, no model or test was run, and no cloud service was contacted. Below, **locked** means an existing project criterion; **proposed** means a new criterion to freeze before data or results are opened. Source paths are relative to `research/stage14_open_signal/` unless otherwise indicated.

## 1. Bottleneck verdict

| Diagnosis | What I accept | What I would change |
|---|---|---|
| **A. Invertibility is not legibility** | This is the strongest architectural diagnosis. A low waveform reconstruction error does not imply a low-complexity readout for a relation between two distant events. | The evidence does **not** yet establish that QR is the primary bottleneck for *amplitude*, or that a deep encoder is necessary. Test the current final tokens with the same inexpensive readout you propose for the new ones. Also, do not publish “166,000× C5 separation” as a general effect size: the saved Stage 14A report gives a **mean L2** for full and a **max difference** for power-only on that example. Those are not the same statistic. Exact BF16 power-only equality on admitted twins, plus independently measured full-token discrimination, is the stronger claim. |
| **B. Missing perceptual pretraining** | Task-agnostic training could teach relational features that a few hundred JSON-supervised updates do not. | It is a hypothesis, not a prerequisite established by analogy to vision. Complex reconstruction can teach the identity map; contrastive training can teach receiver identity; an invariant objective can deliberately erase the frequency shift or phase difference we need. Only an equal-data, equal-budget ablation can establish which pretraining objective helps. |
| **C. Supervision starvation** | The number of independent physically distinguishing decisions is small. This is the strongest optimization diagnosis. | `12,016` is a proxy count, not an in-context mask; “87% syntax” was not measured. In our previous audit, the eight amplitude-only grounded windows had CE **0.01521/0.01526**, versus **0.01506** for perfect formatting and a fair guess on the single A/B token. That is evidence of an insensitive aggregate metric, **not** proof that the A/B probability was exactly ½. Test loss weighting while holding the task fixed; test curriculum in a separate contrast. |
| **D. DeltaNet forgets** | Plausible, especially if a useful short-delay signal disappears with added delay. | Twenty-four DeltaNet layers are not twenty-four independent proofs of information loss. There are eight full-attention layers, and the hybrid network can rewrite evidence. Even gap zero has a long question suffix. A different LLM also changes its tokenizer, pretraining, numerical abilities and interface. Diagnose writing, reading and delay **within Qwen first**. |
| **E. Understanding versus metrology** | Essential distinction. Good prose is insufficient; exact decimal generation is also an insufficient definition of understanding. | The current frequency tolerance is **one observation bin**, \(F_s/N\), not “\(1/8192\) of a bin.” And \(1/65536\) cycles/sample is a carrier-error scale for **one demodulation-based solution** to the separated-pulse C5 problem, not a theorem that all ways of answering require an explicit CFO estimator. Sub-bin estimation can be possible at adequate SNR under a suitable signal model. State those conditions. |

The minimal causal chain is:

1. **Observability:** does the capture, with the *available* calibration, determine the answer?
2. **Accessible representation:** is the information present after the actual BF16 interface, and can a modest reader extract it on new scenes?
3. **Native use:** does the language model write, retain and use that information to answer the question, rather than exploiting a prompt or output prior?

Data diversity, pretraining, curriculum and backbone choice are interventions on that chain. They are not five conclusions we should assume in advance. The Stage 12 notes make this distinction explicitly: C1 and C5 give real geometric constraints; C2 does not infer comparator failure just from numeral-manifold curvature; C3/C4 warn against attributing an observed failure to a mathematical mechanism without the corresponding intervention. See `../stage12_math/notes/C1_audit.md` through `C5_audit.md`; for the preservation evidence see `results_stage14a/local_stage14a_report.json:92–98` and `results_stage14b/STAGE14B_REPORT.md:11–22`.

## 2. Define the claims before choosing the architecture

| Level | What would count | What would **not** count |
|---|---|---|
| **P0 — Information preservation** | Independent reference works on raw and BF16-inverted signals; gain, validity, silence, weak components and coherent twins survive. | A good average NRMSE alone; reconstructing from a tensor the LLM never receives. |
| **P1 — Perceptual legibility** | A frozen-token, capped linear or shallow reader recovers ordering, timing, frequency and relative phase on fresh joint scenes, carrier phases, positions and sample rates. | A large supervised probe that learns a new receiver; exploiting a fixed pulse location; decoding only on the probe-training distribution. |
| **P2 — Native perceptual grounding** | From one sealed EBQ root, the LLM answers new comparative, localization and multi-event questions; tracks donor evidence on swaps; distinguishes equal-power C5 twins; abstains appropriately. Both members must be correct. | Forced-choice LL alone, a plausible caption, correct formatting, or a readout fitted outside the LLM. |
| **P3 — Native quantitative grounding** | Open numerical answers, scored in physical units, with error distributions versus SNR, observation duration, calibration and token budget. Report direct greedy output separately from fixed additional decoding compute. | Providing the right magnitude in the candidates, using an external calculator, or quietly replacing a one-bin endpoint with correct sign. |
| **P4 — Field generalization** | Locked natural-capture evaluation, independent physical references, grouped uncertainty, controls and blinded adjudication on eligible sources. | Treating digital injections as natural events, counting overlapping windows as independent acquisitions, or claiming CSI generalization from two passing I/Q sources. |

Some questions must be impossible. One unreferenced recording can reveal **net observed frequency** without identifying transmitter oscillator error separately from Doppler. Relative pulse phase needs a meaningful common reference. Uncalibrated CSI phase does not become absolute propagation phase because the network is large. Build **observationally identical cases with different hidden explanations** into the abstention exam. Otherwise a model can be penalized for being physically right.

## 3. Recommended candidate: a protected waveform path plus learned relational tokens

### I/Q: keep 92 tokens in the first comparison

Use the existing **64 raw + 24 spectral + 4 metadata** layout. Freeze the Stage 14B raw and metadata maps, including their scales. Start with **one** candidate, not a tournament of ViTs, Conformers, wavelets and resamplers.

- **Input:** calibrated quantities only when actually available; complex sample pairs, valid mask, sample coordinates, \(F_s\), and allowlisted acquisition metadata. Keep local log-gain; do not z-score every burst independently. Provide the signed complex multiresolution STFT as a fixed, general coordinate transform—not a list of detected peaks or estimated events.
- **Learned encoder:** a small shared patch stem and four width-192 blocks is a reasonable first size. Use local processing followed by two blocks with **global attention within the declared observation**. Keep complex carrier channels and real scalar channels separate. A bias-free complex linear map followed by a real magnitude-dependent gate preserves common phase covariance; ordinary unrelated ReLUs on I and Q do not. General attention can use **both real and imaginary** learned Hermitian products. This gives it the capacity to compare arbitrary positions without prescribing a pulse lag, an estimator, or a task output.
- **Readout:** 24 fixed, question-independent summary queries, indexed by scale/time region, can read the whole observed page. There is no query for “CFO,” “pulse 2,” or “emitter count.” The model gets positions and lawful coordinates, not gold event boundaries. For multi-page inputs, all mixing is restricted to the declared observation; no future or neighboring held-out acquisition is visible.
- **Protect the comparison:** retain the original spectral information rather than forcing the new design to win by discarding it. For example, for an original unit spectral feature \(s_j\) and unit learned summary \(h_j\), emit
  \[
  e_j=\beta_s\!\left[\sqrt{1-\rho^2}\,Q_s s_j+\rho\,U h_j\right],
  \quad Q_s^\top U=0,\quad U^\top U=I.
  \]
  Fix \(\rho=1/2\) for the first candidate; \(\rho=0\) is the old spectral path. Use a **constant-summary control at the same \(\rho\)** to distinguish learned information from changing spectral gain or token statistics. The raw path and its analytical inverse remain unchanged. This preserves the FP32 norm under the stated conditions; it does **not** prove the nonlinear encoder is an isometry, or exempt its final BF16 outputs from testing.

This is a clean test of A: **same observed samples, same number of LLM positions, same hidden width, same dtype, same raw evidence; different access to learned cross-block relations.** I would choose it over both replacing the lossless path outright and adding more tokens immediately. More resolution is a later, separate experiment.

**Critical control:** in the power-only arm, remove raw and phase-bearing inputs **before every learned branch**. Do not compute a full-complex summary and then zero only the 64 raw output tokens. Require `torch.equal` on the **complete final BF16 model-visible input** for each admitted power-collision pair, including masks and metadata. Conversely, global rotation of a coherent scene should preserve a relative-phase answer; rotating only the second event should change it. These are different interventions.

### Pretraining: teach transformations without supplying the answer

Use three training-only losses. The auxiliary decoder is discarded before language alignment.

1. **Masked complex reconstruction.** Mask raw support **before** constructing any overlapping STFT, gain or RMS view; otherwise another view contains the answer. The auxiliary decoder reads **only the learned summaries**, not the protected raw path. Include Cartesian complex error and multi-resolution complex spectral error, with bounded per-scale weighting so loud captures do not absorb the budget. On coherent synthetic scenes, predictable masked structure has a meaningful target. Independently drawn thermal noise does not: report against its conditional error floor rather than demanding its exact phase.
2. **Operator consistency, not blanket invariance.** On tuples of transformed observations, enforce the known action only on channels and coordinates for which it is valid. Common phase rotates carrier channels; invariant relational channels should not rotate. Positive gain changes a gain coordinate; it must not disappear. Delays reindex valid support, and grid-aligned frequency translations reindex compatible spectral views. The transform parameters are available to construct the **loss**, never as model-visible labels or an auxiliary “predict CFO” task.
3. **Cross-window consistency.** Use two views with known relative sample coordinates and common reference; match their prediction on valid overlap or on coherent held-out support. Randomize gaps, positions, carrier, pulse shapes, relative phase and number of components. Include incoherent views where such consistency is **not** demanded. Compare with a local-only encoder on identical scenes and updates. This tests learned long-range coherence without putting the C5 solution into the model.

Two mathematical cautions matter here. With \(\nu=\delta/F_s\) and \(g x[n]=a e^{i(2\pi\nu n+\phi)}x[n-d]\), composing \(g_1g_2\) produces the phase term \(\phi_1+\phi_2-2\pi\nu_2d_1\). **Time and frequency shifts do not commute without a phase correction.** On finite cropped, clipped or aliased observations, the nominal group action is not even exactly invertible. Test exact identities on the valid idealized domain and approximate consistency elsewhere. Also, **superposition is a signal formation law, not a symmetry of every representation**: train on mixtures in the linear sensor regime, but do not impose \(E(x+y)=E(x)+E(y)\) on gain-normalized nonlinear features or require unique source separation from an ambiguous mixture.

For a first preregistration, use reconstruction alone versus the same reconstruction plus operator and cross-window consistency, with fixed component scales chosen on **training-only** calibration batches. Log the components, representation variance and coordinate-shuffled controls. A constant representation can have excellent consistency loss; it cannot pass the frozen-token exam.

### CSI: share the reasoning interface, not fictitious physics

CSI is \(H[t,a,k]\): packet time, antenna/link, and subcarrier. It is **not** a one-dimensional ADC waveform. The current `TypedCSIEncoder` accepts only `(T,A,K)`, subsamples time above `max_time_tokens=16`, and stride-selects subcarriers above 64; its coordinate header uses a uniform timeline. Thus it does not establish full-window recovery of arbitrary batched CSI or irregular packet timing (`iq_frontend.py:1175–1204,1231–1265,1299–1326`).

Use a typed CSI stem feeding the same relational blocks and language interface. Implement `(B,T,A,K)` masked tiling, physical packet timestamps when available, antenna/link coordinates, subcarrier indices/spacing, per-packet/per-antenna gain, missingness and phase-reference scope. Preserve all declared cells across tiles with explicit ownership; verify reassembly against the original indices and values. If a window exceeds budget, **declare a smaller observation or split it**, never silently stride it and claim full recovery. Common receiver phase, per-packet phase errors and antenna-relative phase are not interchangeable augmentations. Learn cross-link or cross-packet coherence only where the acquisition supports that reference.

Give CSI its own matched-token baselines, counterfactuals and admission. Useful tests include locating a change in packet time versus subcarrier index, comparing link gains, and distinguishing coherent relative phase from loss of phase reference. Respect the separate 16,384-token CSI phase; passing the 1,024-token I/Q pilot is not long-context kernel or memory admission (`TEST_INFRA.md:30–36`).

## 4. Experimental sequence and stop rules

### Common rules for all new phases

- **Split physical parents before slicing, masking, transforming, mixing or captioning.** A derived example inherits *all* parent groups. Partition synthetic data by latent scene and generator regime, not just noise seed. Hold out waveform compositions, sample-rate grids, time locations and question/paraphrase families. Separate training, probe-fitting, development selection, fresh promotion, and sealed confirmatory panels. Neither labels **nor unlabeled bytes/statistics** from the sealed field groups enter pretraining.
- For CAMRAS preserve the **29 confirmatory UTC groups** and historical exposure exclusions; restrict pretraining to the clean train allowlist. For LoRadar the archive part is not the physical session; the nominal 181-session manifest is explicitly pending cross-part physical verification. WIDEFT splits by physical unit, CTTC by acquisition/run, Madrid remains a single-capture case study. Keep Intel MultiX sessions together and group ETH CAEZ by the acquisition/campaign where sniffers are correlated. Check CAEZ’s distinct license. See `public_datasets.py:589–593,738–827,1047–1095,1172–1176`. If an eligible second source or enough independent CSI groups do not exist, the corresponding claim is **not established**.
- Freeze generators, scene allocations, optimizer steps, seed lists, maximum looks and selection order before fitting. Use **pair/scene-stratified paired resampling** on synthetic data and acquisition-group resampling on field data. Report each training seed; do not count one scene’s questions or windows as independent replicates. For new screening gates below, use one-sided 90% bounds on a fresh promotion panel, with simultaneous bounds across the named primary endpoints. Confirmation uses the locked thresholds and intervals, not the screening thresholds.
- Use native BF16 GPUs only, with admitted FP32 numerical islands for QR, FFT/reference arithmetic and loss accumulation. Freeze hardware/backend within each direct contrast. Record independent scenes, physical decisions, input/answer/teacher tokens, updates, wall time, peak memory and actual spend. Reusing the same IQ in ten questions is useful training, not ten independent captures.

### Phase 0 — Finish and interpret M3B.2b without changing its question

**Hypothesis:** the existing system may already have acquired evidence sensitivity that grounded CE cannot reveal.

1. Require the hardware-matched L4 frozen baseline and **both arms × all three checkpoints**, correct digests, same pair IDs/donors, passed reload and cache-fork invariants. Pair-streaming must preserve root/sibling independence and results against the old implementation on a bounded parity panel. `B=8` is for the specifically admitted equal-length non-EBQ workloads; **EBQ and one-shot qualification remain authoritative at B=1**. Scored parity is not necessarily literal-text parity for a later open-language claim.
2. For each family compute the locked worst margin
   \[
   m=\min_f\min(p_f-.70,\ p_f-s_f-.15,\ p_f-b_f-.15).
   \]
   Here \(p\) is intact **both-correct**, \(s\) is recipient-truth swap both-correct, and B’s \(b\) is the larger of original-frozen and current-frontend/frozen-backbone controls. Earliest passing dose wins; A wins a same-dose tie. Then the sealed 500-pair panel opens **once**: ≥350 both-correct and ≥75 lead counts over each control per family. A selected, qualifying B also needs its frozen-frontend/fresh-LoRA transfer bridge.
3. If neither passes, extend only under the existing **≥5 pp improvement in worst margin, 500k→750k, and positive one-sided 90% stratified-bootstrap lower bound**. Otherwise stop that recipe. Do not substitute member accuracy or best-family gain. `stage15_train.py:4284–4447,4451–4502,7015–7085`; `configs/stage15_pilot_v2.json:130–166,270–295`.
4. Read the four write/read cells, physical donor tracking, continuous-angle panel, first-divergent-token margin, both-members-positive rate and `0/32/96` trajectories. **Good candidate LL but poor open numbers** points first to alignment/numerical generation; **good zero-gap use then loss with delay** motivates the registered gate-adapter diagnostic; **weak even at zero gap** motivates raw-versus-inverted reference and the registered Givens/identity contrast. Neither a pooled decay statistic nor an incomplete dose file authorizes a diagnosis. Preserve the v2 negative if it is negative. The program below is a **new version**, not a retroactive v2 repair.

**Compute:** no additional training to interpret the six files. Budget the remediated evaluation from measured per-dose wall time and resident memory, not the training `tok/s` or the old one-hour baseline. If v2 qualifies, it is the incumbent the new design must beat; there is no obligation to replace it.

### Phase 1 — Locate the first failure, without an LLM

**Hypothesis:** on answerable scenes, physical evidence survives BF16; if it is already shallow-readable from QR, a new perceptual encoder is not the first missing component.

**Experiment:** before fitting any new encoder, compare original IQ, independent DSP on BF16-inverted IQ, frozen Stage 14B tokens, raw-only, power-only, metadata-only and physically compatible swaps. Use a balanced train-only probe set, e.g. **8,192 independent twin pairs total**, and **512 fresh pairs per primary endpoint** for promotion. Include unseen positions, durations, \(F_s\), rotations and pulse separations. Timing questions must not give away the boundaries they ask the model to locate.

Fit exactly two external readers on final model-visible tokens: regularized linear readout and a capped shallow reader, e.g. one width-64 attention-pooling block plus a two-layer MLP, **≤250k trainable parameters**. Same reader budgets and physical coordinate access for every frontend. When an interval is part of the question, the reader may receive it; it may not receive a hidden answer interval. Score open signed \(\nu\) and circular phase, not just candidate sign. Fit on probe-train, freeze, and compare FP32 with BF16. **These readers never ship with the candidate.** A linear reader on purely phase-covariant features need not recover a rotation-invariant quantity at all; the shallow reader is the legitimate go/no-go test.

**Proposed gates:**

- On predefined answerable reference strata: raw physical reference ≥95% both-correct per family; BF16-inverted loss ≤2 pp. Preserve the existing stress gates: ≥99% of pages under 2% NRMSE, exact silence, ≥95% weak-component recovery, and the registered C5 collision/separation tests.
- Four inexpensive legibility endpoints: A/B ordering; open signed frequency with correct sign and \(|\hat\nu-\nu|\le1/64\) cycles/sample; onset **and** offset within one 128-sample block; continuous relative phase with wrapped error ≤\(\pi/4\). Require the shallow reader’s **both-correct lower bound ≥75%** per endpoint and **paired lead lower bound ≥15 pp** over the stronger applicable swap/metadata-only control. Require BF16 degradation ≤2 pp. Record linear results separately. These are proposed **perceptual screening tolerances**, not the official metrology gate.
- **Stop/branch:** raw fails → correct observability/reference before model work. Raw passes but inversion fails → fix the interface. QR passes legibility → go directly to language alignment with QR as incumbent. QR fails legibility but inversion passes → authorize Phase 2. A failed shallow probe is a failure at the declared reader budget, **not** proof that information is absent.

**Compute estimate:** roughly **0.5–3 L4-hours** for batched feature extraction, probe fits and evaluation, to be recalibrated on train-only data. Ten minutes is plausible for a cached small probe, not a promise for the entire audit. Run the typed CSI version after the tiler and independent index/reconstruction checks pass; do not label an I/Q-only pass “EM + CSI.”

### Phase 2 — Test whether learned relational pretraining buys legibility

**Hypothesis:** at fixed final token budget, pretraining a global relational encoder makes difficult observables more accessible than QR, a random encoder, or an equally trained local encoder.

Use one frozen synthetic scene distribution covering tones, bursts, chirps, drift, multipath, mixtures, phase resets, clipping, weak components and unanswerable cases. Randomize the nuisance variables independently of the targets. On real data, use only admitted training groups. Stage the comparisons:

| Contrast | What it tests |
|---|---|
| QR and same-\(\rho\) constant/random summaries vs **global encoder + reconstruction** | Whether learned summaries help beyond preserving raw evidence and changing token statistics. |
| Global reconstruction-only vs **global reconstruction + operator/cross-window losses** | Whether physical self-supervision adds anything at the same exposure/update budget. |
| Global vs **local-only** with the winning objective | Whether long-range access in the encoder helps. Match width, parameter count and updates; use a bounded local receptive field shorter than the test separations. |
| Synthetic-only vs **80/20 synthetic/eligible real train**, for the surviving recipe | Whether replacing a fixed number of synthetic exposures with real ones improves held-out *development-group* transfer. Do not compare a larger mixed corpus with a smaller synthetic one and call the difference a domain effect. |

One first dose: **2,048 updates × 32 observation tiles = 65,536 exposures per trained arm**, single discovery seed. Predeclare one optimizer schedule and identical transform draws across matched arms; include masked views in compute accounting. Fit the **same** frozen readers from Phase 1. Test coherent twins both at the original separation and at unseen separations/locations. Protect against learning “compare block 12 with block 44.”

**Proposed gate:** pass all absolute Phase 1 legibility and preservation gates on a fresh panel; on the prespecified blocking endpoint require **≥10 pp point gain over QR and paired lower bound >0**, with no other primary endpoint dropping >3 pp. If a simpler eligible encoder passes and global or operator supervision does not give a reproducible increment, choose the simpler encoder and **do not claim that mechanism**. Before an expensive LLM comparison, repeat the selected contrast with a second encoder seed. If no candidate passes, stop at P0/P1 and report which physical relation remains expensive to read.

**Compute estimate:** at a measured 5–40 complete tiles/s, this dose costs **0.46–3.64 GPU-hours per trained arm**, plus probes and setup. Budget approximately **4–20 L4-hours** for the staged screen, not a massive pretraining campaign. Increase diversity or dose only after the first fixed experiment, under a new recorded allocation. A useful negative here saves far more than an extra week of unstructured LLM tuning.

### Phase 3 — Align readable tokens with language, separating encoder, loss and curriculum

**Hypothesis:** a readable representation still requires supervision that rewards *changing the answer with the evidence*. Test this directly rather than changing frontend, answer format and curriculum at once.

**3A. Minimal causal contrast.** Use a \(2\times2\): QR versus the Phase 2 finalist, crossed with ordinary CE versus **in-context payload-weighted CE**. If QR alone cleared Phase 1, run only its two loss arms. Freeze the encoders. Use the same eligible Qwen connector/gated rank-32 LoRA, initialization, training scenes, answers, anchor stream and **750k student tokens per cell**. Keep the full JSON prompt, decoder and evaluator unchanged for this comparison.

For example, assign weight 4 to the actual token spans of scalar/choice values, event payload leaves, and abstention decisions/reasons; weight 1 elsewhere. Freeze a tokenizer-offset rule for punctuation/sign merges. Within grounded window \(G\), use
\[
L'_G=\frac{|G|}{\sum_{i\in G}w_i}\sum_{i\in G}w_i\ell_i
\]
in place of its existing loss sum. Keep the common supervised-token denominator and anchor CE/KL unchanged. This is clean training supervision: **no field mask or derived physical quantity is an input at inference**. Log actual payload and nonpayload NLL, first divergence, supervised tokens, and unique decisions by family. The old proxy in `stage15_train.py:2787–2809` cannot provide these measurements.

**3B. Curriculum, as a separate contrast.** For the winning simple recipe, compare a staged ordering versus shuffled ordering of the **same multiset** of records, e.g. **3M student tokens per arm**. Start with comparative and coarse grounding, then units/medium precision, then precision, compositions and abstention. Include evidence-grounded short captions and paraphrases, not just schema copying. Make counterfactual siblings equally fluent with opposite truths; balance event position, polarity, units and renderer. Use many questions per physical scene, but train each suffix from the question-blind encoding without exposing a sibling answer. Keep the registered clean/irrelevant-attachment anchors. Score free-language claims separately from numeric JSON.

**Proposed promotion:** on fresh 512-pair perceptual panels, ≥70% both-correct and ≥15 pp over swap and frozen controls **in every primary family**, plus transfer to held-out question templates and positions with no >10 pp drop. Require correct abstention ≥90% on unidentifiable scenes and answerable coverage ≥80%. To claim an encoder, loss or curriculum advantage, require a positive paired lower bound for **that contrast**, not just an absolute pass. Include a separate text-only control that gives the LLM an explicitly stated measurement and asks it to express/convert it; this diagnoses language/numeracy, never counts as signal understanding.

**Branch:** if a frozen probe passes and all native arms fail, do not scale SSL by default. If the model prefers the correct twin candidate yet cannot generate the value, prioritize native numeric alignment. If it fails to change even the first decision on a short question, prioritize the connector/writer. If QR with better supervision matches the deep encoder, **publish the simpler outcome**.

**Compute estimate:** at 100–200 student tok/s, 3A’s full four cells cost **4.2–8.3 training GPU-hours**; 3B’s two arms cost **8.3–16.7**, before evaluation. Use small fixed engineering panels at intermediate checkpoints and one complete promotion panel per finalist. Full B=1 EBQ can cost more than training.

### Phase 4 — Test memory only when there is evidence to forget; measure precision separately

**Memory experiment.** Freeze the winning encoder and compare native/adapted write × native/adapted read from identical isolated B=1 roots. Use short, standard and paraphrased suffixes; neutral delays `0/32/96`; and held-out multi-question trees. Save **per-pair** margins and outcomes so paired intervals are possible. Compare recipients, physical donors and frozen readers at fixed frontend.

For the **new protocol**, trigger a gate intervention only if short-delay discrimination is useful and the 96-token delay causes **≥15 pp loss in both-members-positive rate with a paired interval excluding zero**, or the separately locked v2 routing rule applies in v2. Then compare standard LoRA versus gated LoRA on `in_proj_a/b`, first at **250k matched tokens each**. If claiming that *placement* matters, also match the extra adapter parameter budget with a non-gate placement control. Require recovery of **≥10 pp at long delay**, positive paired lower bound, no >3 pp short-delay loss, and unchanged clean bypass. Gate telemetry supports interpretation; it is not itself retained information.

A similar-sized **pure-attention open model** is worthwhile only if frozen-token legibility is strong and hybrid memory remains a live explanation. Pin and admit its actual revision, adapter budget, neutral prompt, context and hardware. Match **unique physical examples and decisions**, and separately report tokenizer tokens/FLOPs/time. A win there means *this alternative system performed better*, not “DeltaNet caused the failure.” A Q-Former/Perceiver is eligible only with **fixed question-blind latent queries before root sealing**. Post-question access to the waveform or an external feature bank changes the EBQ experiment.

**Precision experiment.** With no tools, plot native error at frequency tolerances **16, 4 and 1 observation bins** and phase tolerances **\(\pi/2,\pi/4,\pi/8\)**, plus median/p90 absolute error, signed bias, unit mistakes and selective coverage. Separate clean tones from mixtures, finite-SNR cases and unidentifiable cases. Compare direct greedy/full JSON with a separately budgeted deliberation condition, e.g. 32 additional model tokens, same evidence and scoring. A later 184-versus-92-token resolution study must preserve **the same observed waveform span** and report the extra compute. Neither additional deliberation nor extra positions counts as a pass of the locked 92-token direct gate.

**Stop:** no useful zero-gap signal → no gate-unlocking or backbone sweep. Good perceptual scores but failed metrology → report **P2, not P3**. For advancement to a locked Stage 15 claim, require the original quantitative endpoints and a fresh one-shot qualification for the new recipe—not its easier perceptual gates.

**Compute estimate:** **0.7–1.4 training GPU-hours** for the first two 250k arms at the above rates; plan several additional hours for branching EBQ. A second backbone or higher resolution requires its own admission and budget decision.

### Phase 5 — M3C confirmation and general-ability preservation

**Hypothesis:** the result survives seeds, task composition, evidence delays and irrelevant attachments without trading away ordinary language ability.

Only after promotion, freeze the frontend, token budget, curriculum, dose and metrics. Implement/admit the full evaluator **before** opening its battery; `stage15_eval.py` was not present in the inspected tree. Run the locked **frozen / token-only / prefix-latched / ungated × three seeds** comparison. Keep the ungated arm as a scientific comparator; do not deploy it as a guaranteed clean-bypass candidate. Select the winner using the registered rule, not inspection of the nicest caption.

The independent auditor requires signed offset, timing and coherent-phase **LCB95 ≥80%**, unseen-tree EBQ **LCB95 ≥75%** and the defined **≥10 pp gain over frozen** for an adapted winner, event F1 ≥0.80, unidentifiable abstention ≥0.90 and answerable coverage ≥0.80. For retention, distinguish:

- **Clean text:** true adapter bypass, zero logit difference under the matched path.
- **Irrelevant attached signal:** no algebraic zero-degradation guarantee. Demonstrate paired noninferiority in the locked contexts using **≥5,000 unique problems per confirmatory benchmark**, adjusted \(\alpha=.0125\), and the required Tango/bootstrap UCB ≤1 pp. Repeated prompts or seeds are not new problems.

See `e2e_tests/gate_auditor_e2e.py:620–671,675–721,796–872` and `TEST_INFRA.md:24–36`. **Fail a required gate → no M3C pass**, even if perceptual improvements remain publishable.

**Compute estimate:** for frozen dose \(D\), the nine trained arm-seeds alone cost roughly \(9D/(3600r)\) hours at measured rate \(r\); the frozen cells still incur evaluation. At \(D=3\)M and \(r=100\)–200 this is **37.5–75 training hours**, not an estimate of the full battery. Profile retention and EBQ separately. This is where I would consider **`causal-conv1d`**, before freezing the confirmatory environment: new pinned wheel/image, clean zero-diff, Gate D, Q1 fork parity, finite repeatable backward/update/reload, actual kernel dispatch and measured decode/EBQ speed. Do not change kernels between arms to finish sooner.

### Phase 6 — Locked Stage 16 field exam

**Hypothesis:** the locked system answers independently measurable questions about **natural held-out captures**, not just simulator or augmentation conventions.

Before opening the field panel:

- Implement/admit `stage16_eval.py`, immutable panel-open ledger, grouped scoring, independent reference acquisition/estimation and pre-unblinding adjudication. Lock checkpoint, frontend, prompt and decoder. Verify LoRadar physical groups and the number of eligible independent groups **before claiming the exam is feasible**.
- Preflight authorized access, pinned revisions, tokenizers, disk and serial BF16 loading for **both** `mistralai/Mistral-7B-Instruct-v0.3` and `allenai/Olmo-3-7B-Instruct`. I did not verify live access. These are isolated **judges**, not alternate signal models. No silent substitution. Use ≥100 separate calibration cases, ≥90% atomic-claim recall and unsupported-claim agreement, 2/2 nonnumeric support, deterministic numeric tie-break and a hashed pre-unblinding ledger.
- Score **natural observations and digital interventions separately**. For natural truth use independent measurements or blinded references with stated uncertainty. If an absolute SNR, emitter identity or phase has no defensible reference, test an identifiable relation or abstention instead—by design before opening, not by removing failures afterward. Report CSI separately even if two RF sources qualify.

**Locked gate:** ≥2 independent qualifying sources; per source ≥20 acquisition groups and ≥100 cases, grouped primary LCB95 ≥70%, ≥15 pp lead over control, with raw paired group ledgers. Supported-claim LCB ≥80%; unsupported-claim UCB ≤10%. At zero adverse groups the upper bound is \(1-\alpha^{1/n}\): **20 groups is insufficient** for 10% at .05; **29** suffice at .05, **42** at .0125. Do not import the retention alpha automatically into the field exam, or claim extra independent groups by slicing CAMRAS more finely. Madrid remains a case study. If group counts or judge access are inadequate, report **“field qualification unavailable,” not “passed on a proxy.”** `e2e_tests/gate_auditor_e2e.py:905–979,1012–1037,1074–1101,1197–1247`.

**Compute estimate:** reserve a separate **rough 5–30 GPU-hour planning allowance** for field generation, serial judging and calibration; replace it with measured cost per case and per judged claim before panel opening. Independent reference work and group verification may dominate elapsed time.

## 5. Resource decision and first deliverable

Treat the quoted **2,511.64 CU** as one reported reserve, not 1,280 L4 hours *plus* 190 A100 hours or a guarantee that either is available. Use the reported ~$20 Modal remainder for bounded admission and pilot work; do not assume it covers confirmation. At each promotion, use measured BF16 throughput, batch-parity eligibility, full-evaluation wall time and remaining credit to authorize the next **fixed exposure budget**. If capacity is unavailable, preserve the checkpoint and decision state; do not downgrade to T4, shrink a sealed panel or change the endpoint.

**The first new deliverable I would approve is one table, not a new LLM checkpoint:** rows = raw reference, BF16-inverted reference, QR linear probe, QR shallow probe, power-only, metadata-only and swap; columns = amplitude pair accuracy, open signed-frequency error, onset/offset error, continuous C5 error, and BF16 degradation, on fresh grouped scenes. Add typed CSI rows when the tiler is admitted. The outcome tells you which expenditure is justified: **better measurement, better representation, or better language alignment**. That is the shortest credible route from “the waveform is still in there” to “the model demonstrably uses it.”