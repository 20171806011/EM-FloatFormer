**I found no evidence that the trainer drops the grounded labels, turns off `prefix_latched` during backward, or detaches Arm B’s frontend. I did find a concrete reason the loss can look good without the model learning to read I/Q.** In eight training windows whose grounded examples were *all amplitude ordering*, Arm A’s grounded CE was **0.01521** and Arm B’s was **0.01526**. Predicting the JSON perfectly and guessing the single A/B token with probability ½ would give **0.01506** on those same windows. That is a much more informative comparison than `0.17 / 0.129`.

Two immediate qualifications:

- **The 750k behavioral result is still unknown.** No `m3b_curve_arm_*` artifact was present in the local results directory when I inspected it. Flat training CE is not a failed curve gate.
- **I would not certify the full L4 `eval_curve` from the 9.12 GiB training peak.** The production EBQ code retains **480 hybrid cache roots simultaneously**. Q7 benchmarked **3 pairs**, not the production **120**. There is also a hardware mismatch if the L4 evaluator reuses the existing A100 frozen-baseline JSON.

I inspected the source, saved JSONs, the actual pilot `.pt` manifest, and the frontend tensors and Adam moments from the saved checkpoints. The numerical checks below are CPU calculations on those artifacts. I did not import the project, run a model, regenerate waveforms, rerun tests, query cloud services, or change the repository or cache. Paths below are relative to `research/stage14_open_signal/` unless noted.

## 1. Training-path forensics

### Labels, gate, and objective

| Question | What the active M3B path actually does |
|---|---|
| Does the answer predict itself? | **No.** Input is `[pre, IQ, post, answer]`; labels are `-100` through the prompt, then the answer IDs including EOS. CE uses `hidden[:, :-1]` against `labels[:, 1:]`. The first answer token is predicted from the last prompt position. `stage15_train.py:1009–1073`; `stage14b_align.py:127–153`. |
| Does `use_cache=False` lose the latch? | **No on the inspected serial training path.** The mask is computed over the entire sequence as `cumsum(signal_mask)>0`, so it stays active over the question and answer. Student forward **and** `.backward()` run inside the same gate context. There is a fallback for autograd worker threads, and checkpointing is non-reentrant. `gated_lora.py:133–218,270–286`; `stage15_train.py:1214–1228,1276–1322,3241–3253`. |
| Is the joint frontend really differentiable? | **Yes.** Only text embeddings are obtained under `no_grad`; Arm B’s IQ path has an explicit `requires_grad` assertion. The first update requires finite, nonzero gradients on **each** QR parameter and at least one nonzero LoRA-B gradient. Effective \(Q\) subsequently moved. Arm A’s frontend state hash did not change. `stage15_train.py:602–627,1035–1053,1165–1186,3483–3536`. |
| Is the denominator 2,048 tokens, or 75/25 by loss? | **Neither.** About 2,048 **student input tokens** define an accumulation window. Each example contributes a **sum** divided by the total **supervised answer-token count** in that window. The clean teacher is bypassed; teacher/student anchor targets are checked for equality by answer ordinal. `stage15_train.py:222–273,1257–1316,1371–1397,3398–3406,3460–3480`. |

With the frozen unit weights, the update objective is

\[
L_w=\frac{\sum_{i\in G_w}\ell_i+\sum_{i\in A_w}\ell_i+
                 \sum_{i\in A_w}D_{\rm KL}(p_{\rm clean}\Vert p_{\rm attached})}
                {N_{G,w}+N_{A,w}}.
\]

`grounded_ce` and `anchor_ce` are logged with their **own** denominators, not as their contributions to \(L_w\) (`stage15_train.py:3538–3555`). Joining the 345 history rows to the actual windows gives:

| Measured quantity | Arm A | Arm B |
|---|---:|---:|
| Grounded CE, weighted by actual grounded supervised tokens | 0.18245 | 0.18261 |
| Anchor CE, weighted by actual anchor supervised tokens | 0.67602 | 0.66267 |
| Anchor KL, same weighting | 0.18243 | 0.15655 |
| Share of summed **window objectives**: grounded CE / anchor CE / anchor KL | 66.8% / 26.2% / 7.1% | 67.8% / 26.0% / 6.2% |

So **“anchor CE is four times larger, therefore anchor gradients dominate” does not follow**. Only 9,227 of 102,176 supervised tokens were anchors. Anchors could still oppose the useful signal gradient—they explicitly reward ignoring irrelevant attachments—but neither gradient direction nor cancellation is recorded by these scalars.

Your binned means reproduce. The underlying curves are not literally constant: both start at `grounded_ce=0.29233`; their last windows are `0.06404` and `0.06150`. The cross-arm correlation of the 345 window CEs is **0.9970**. Same windows, same labels, same initialization and closely related models explain why these are not two independent confirmations of a physical floor. Also, B’s late gradient-norm mean is strongly affected by **update 334: 19.06545 before clipping**; it is not evidence of sustained late acceleration.

### What the physical-token counter measures

`count_physical_value_tokens` is an **accounting proxy, not a loss mask**. It tokenizes `str(value)`, units and reasons separately from the actual JSON. An event list is serialized under `"value"`; the counter can therefore tokenize a Python representation of the whole list, including keys and punctuation. Conversely, a tokenizer can merge a numeric sign with the preceding JSON delimiter. Neither the in-context positions nor their individual losses are saved. See `stage15_train.py:2787–2809,3424–3426` and `atomic_suite.py:477–505`.

This matters numerically: **48 multisource examples account for 3,646 of the 12,016 proxy tokens (30.3%)**, whereas **500 amplitude examples account for only 500**. The reported 34.8 per update is not 34.8 independent physical decisions. Nor is the other 87.1% known to be boilerplate; some evidence coordinates are genuine targets in auxiliary tasks.

If there were a true in-context mask of fraction \(f\), then
\[
\bar\ell_G=f\bar\ell_{\rm value}+(1-f)\bar\ell_{\rm other}.
\]
Dividing by \(f\) gives the value CE **only if the other loss is zero**. Using consistently token-weighted totals gives about **1.41**, not 1.32, and **neither is an observed value-token CE**.

There is useful partial identification without a model rerun:

| Family alone in the grounded portion of a window | Windows | Grounded supervised tokens | A CE | B CE |
|---|---:|---:|---:|---:|
| Amplitude ordering | 8 | 1,887 | 0.01521 | 0.01526 |
| Signed frequency | 4 | 1,002 | 0.31206 | 0.31339 |
| C5 phase | 16 | 4,434 | 0.09855 | 0.09782 |

The amplitude windows contain **41 answers**, hence the fair-choice reference \(41\log 2/1887=0.01506\). Their **entire** grounded NLL is 28.71/28.79 nats, so the mean NLL of the A/B token there is **at most** 0.7002/0.7022; some of that loss could be on other tokens. This does **not** prove uniform guessing. It does show why the aggregate curve is insensitive: even going from a calibrated coin flip to perfect ordering on **all 500** amplitude answers would lower the all-grounded mean by only **0.00373**, holding everything else fixed.

### Does the manifest feed real twins?

**The primary text/label pairing checks out; the manifest does not itself contain the synthetic IQ bytes.**

- I read `m3b_pretokenized_stream_manifest.pt` and followed the first **345 actual windows**: **1,878 distinct grounded members, 939 complete pairs, 1,282 anchors**. The primary counts were **250 amplitude pairs, 283 frequency pairs, 305 C5 pairs**; the rest span **four auxiliary families**. There are seven families total, not four. Every primary pair had identical pre/post prompt IDs and distinct answer IDs. All grounded answers ended in EOS `248046`. The supervised counts reconcile window by window with the training reports.
- I independently checked the seeded polarity assignment against the stored answer IDs for **all 1,676 primary members**; all agreed. Every amplitude pair differed at exactly the A/B token. **Every frequency pair differed at exactly one token as well**: the signed delimiter; the magnitude digits were identical between twins. That distinction matters when interpreting candidate-answer EBQ.
- The generators swap burst gains at **4–18 dB** separation with nominal **16–28 dB** SNR, reverse complex tone frequency with shared noise, and rotate the second coherent pulse. In the consumed frequency subset the seeded allocation was **200 isolated** pairs at nominal **11–32 dB** and **83 moderate** at **6.5–9.8 dB**. C5 had **247 antipodal / 58 high-angle** pairs, nominal **13–26 dB**. “All high-SNR” is not the design. `atomic_suite.py:2322–2367,2452–2509,2603–2667,3693–3729`.
- At runtime the trainer regenerates the synthetic examples, **joins by example ID**, and takes the pages from that example and the text IDs from the manifest. The generator also checks the antipodal C5 power-only collisions when called by the trainer. Real pages are the **irrelevant anchors**, not the primary grounded signals. Real-anchor page hashes are checked; there is no analogous per-grounded-waveform digest or runtime retokenization of regenerated gold in the manifest load path. Thus the evidence is strong against a wholesale polarity/index bug, **not** an independent byte-level attestation of every Modal waveform or its realized SNR. `stage15_train.py:2820–2859,2882–2908,3408–3426,6718–6774`; `atomic_suite.py:3835–3871`.

## 2. Mechanism ranking, conditional on a low curve

My ranking **if the curve is poor and even gap-zero candidate discrimination is weak** is **H1 and H4 first, H2 next, H3 not yet established**. H1 best explains the *metric*. H4 is a particularly strong explanation for the *task ordering*. A useful gap-zero signal that then disappears would move H3 up.

### H1 — Sparse decisions under teacher forcing: strongest explanation of flat CE

The model receives the correct preceding answer tokens during training. It can learn the schema, copy intervals, predict a requested unit, and exploit digit prefixes without learning the map from IQ to the first decision. On the frozen **curve** ledger, I count:

| Family | Members correct | **Both** correct | Parsed |
|---|---:|---:|---:|
| Amplitude | 195/400 | **1/200** | 393/400 |
| Signed frequency | 0/400 | **0/200** | 392/400 |
| C5 | 0/400 | **0/200** | 400/400 |

All **400** frozen C5 outputs say `0.0 rad`. For amplitude, **193/200** twin pairs received byte-identical output strings. The starting problem is largely **well-formed answers that do not change appropriately with the evidence**, not inability to emit JSON. Source: `results_stage15/m3b_frozen_baseline.json`, family sections beginning at lines `8,4410,8812`.

**Is value weighting clean? Yes, as a separately frozen training recipe.** A generic weight on existing gold output fields is supervision, not a model-visible physical shortcut. I would keep the original prompt, full JSON answer, decoder, and one-shot evaluation unchanged; derive spans from the **actual in-context tokenization**, including tokens straddling a sign boundary; and preserve the total grounded weight per window:
\[
\sum_G\ell_i\ \longrightarrow\
\frac{N_G}{\sum_G w_i}\sum_G w_i\ell_i.
\]
Leave anchor CE/KL unchanged. Fix the field rule and multiplier before training, not per family after seeing results. Do not supply at inference the span, candidate answers, correct sign, gold interval, DSP estimate, or a family-specific head. A shorter answer format is not inherently leakage either, but it **changes the generation task and token budget**; it is a poorer first ablation and cannot silently replace the v2 gate.

### H2 — Arm B moved modestly, but it did move

I extracted the three saved `raw_weight` matrices at each dose and recomputed reduced QR with the code’s positive-diagonal convention. These are **effective projection displacements from Stage 14B**, not estimates from the largest element:

| Dose / completed updates | \(\|\Delta Q_{\rm raw}\|_F\) | \(\|\Delta Q_{\rm spec}\|_F\) | \(\|\Delta Q_{\rm meta}\|_F\) | Raw relative to \(\|Q_0\|_F\) |
|---|---:|---:|---:|---:|
| 250k / 116 | 0.26513 | 0.23346 | 0.08615 | 1.51% |
| 500k / 230 | 0.28844 | 0.24975 | 0.10237 | 1.65% |
| 750k / 345 | **0.30963** | **0.25658** | **0.10475** | **1.77%** |

For raw, the three successive checkpoint-to-checkpoint distances divided by intervening updates are **0.002286, 0.001455, 0.000870**. These are **net displacement rates**, not total optimizer path length. The final underlying \(\|\Delta W_{\rm raw}\|_F\) is **0.27917**.

The logged `grad_norm` is **global, pre-clip**, not raw-branch telemetry. But the checkpoint’s Adam second moment gives a real branch-specific quantity: \(\sqrt{\sum_j v_{t,j}/(1-0.999^t)}\), the bias-corrected exponentially weighted RMS of the **post-clip** gradient Frobenius norm. For `raw_proj.raw_weight` it is **0.3342, 0.2518, 0.2088** at the three doses. It is **not** the instantaneous gradient at update 345, nor the physical-value-only gradient. Those are not saved. See `stage15_train.py:3124–3146,3258–3287,3511–3516,3644–3649`.

I would **not** call `3e-5` proven too small. A positive uniform shrink of \(W\) from decoupled weight decay alone leaves the sign-fixed \(Q(W)\) unchanged in exact arithmetic. More importantly, this is a **per-token orientation change**, not a new ability to combine distant tokens. Scale does not look grossly wrong: the loaded raw/spec/meta \(\beta\) values are **0.65685 / 0.65701 / 0.65765**, versus native embedding mean/median L2 **0.65577 / 0.65198**. Norm matching is not semantic alignment; isometry is not readability. `iq_frontend.py:580–641`; `results_stage14b/stage14b_report.json:8–13`.

### H4 versus H3 — What information is present, and how hard is it to use?

| Task | What survives | What Qwen must learn |
|---|---|---|
| **Amplitude ordering** | Each 128-sample raw block is peak-normalized for the waveform coordinates, **but the log peak is separately encoded**. Absolute and relative band power also exist. | Token L2 norm itself cannot say “louder”: the feature is unit-normalized. Read the gain/power **directions**, bind them to the two queried intervals, and compare. Page RMS alone cannot determine which interval is stronger. This is the easiest of the three. `iq_frontend.py:236–299,411–419,555–569`. |
| **Signed frequency** | The STFT is **complex, two-sided, `fftshift`ed**. Sign is not erased. Raw phasors and adjacent-frame coherence retain phase progression; sample rate is in metadata. | Sixteen pooled bands are useful for sign/coarse location, but a band is \(F_s/16\) wide; the curve requires error \(\le F_s/N\) at \(N=4096\) or 8192. That is **256 or 512 tolerance bins per pooled band**. Finer phase information, \(F_s\), unit conversion and decimal generation must work together, including on held-out sample rates. `iq_frontend.py:337–389,430–452,496–515`; `atomic_suite.py:51–55,1759–1807`. |
| **C5 relative phase** | The raw branch preserves complex phase. But the two pulses occupy raw blocks **8–15** and **40–47**. No STFT window or adjacent-frame product spans both pulses. Within an isolated pulse, \(Z_i\overline{Z_j}\) cancels a common phase rotation. | The model needs a **long-range coherent comparison**, not local power or local coherence alone. For separation \(\Delta=4096\), the phase of the cross-pulse product includes \(2\pi\nu\Delta+\Delta\phi\). A demodulation-based solution gets a \(\pi/8\) error budget from carrier error alone at about **\(1/65536\) cycles/sample** on the correct wrap branch. That is genuinely harder than identifying a frequency band. `atomic_suite.py:1811–1848,2603–2637`; `iq_frontend.py:361–389`; compare the offline reference at `stage15_train.py:8098–8115`. |

**`GivensMixed` was not active in A or B.** The proposed diagnostic mixes waveform coordinates conditioned on the adjacent block. Both layers reuse the **same** `(0,1),(2,3),…` block partition; they do not propagate across 32 blocks. Also, the raw layout is `[all Re, all Im]`, so reshaping consecutive coordinates into pairs is not a per-sample complex IQ rotation. It is a legitimate general invertible local transform, **not** a hidden long-baseline C5 solver. A negative result would rule against this mixer, not against all reversible frontends. `stage15_train.py:7806–7819,7858–7889`; `iq_frontend.py:254–263`.

**H3 remains plausible even at “gap 0.”** In the actual training manifest the question/chat suffix **after IQ** is 141 tokens for frequency, 157 for C5, and 163–164 for amplitude, before even reaching the first divergent answer token. Zero means *zero additional filler*, not immediate readout. Conversely, frozen `in_proj_a/b` does not make the entire memory path immutable: the incoming hidden states, DeltaNet QKV/Z/out, eight full-attention layers, and MLP paths can change. Measured \(g=-\exp(A_{\log})\,\mathrm{softplus}(a+dt_{\rm bias})\) and \(\beta=\sigma(b)\) describe gates; \(\exp(\sum g)\) is **not measured retention of the physical answer**. `gated_lora.py:40–44,1673–1699,1749–1769`.

## 3. Decision tree after `eval_curve`

1. **Establish that a result exists and is comparable.** Require the expected two arms × three dose files, correct checkpoint digests, same pair IDs/strata, and passed `reload_reverification`: clean bypass exactly zero, real cache-fork parity, isometry, BF16 reconstruction, silence, weak-component recovery and C5 collision/separation. The selector accepts whatever dose files are present; a partial `CURVE_FAILED_BOTH` is not a completed experiment. `stage15_train.py:418–447,6994–7009,7034–7059`.

2. **Use the registered unit: pairs, per family.** For each arm/dose inspect intact both-correct \(p\), recipient-truth swap \(s\), and baseline \(b\). For B, \(b\) is the **larger** of Stage 14B frozen and **current B frontend with backbone adapters bypassed**. The decision is
   \[
   m=\min_f\min(p_f-.70,\ p_f-s_f-.15,\ p_f-b_f-.15).
   \]
   On 200 pairs that means **140 correct and leads of 30**, in **each** family. Inspect the paired `0→1` and `1→0` counts by stratum across doses, not just net gain. Check swap **donor-truth** accuracy as well: reproducing a donor’s literal JSON is not strong evidence if everyone emits zero, and literal strings can differ across requested units. Compare the nominal discrete C5 panel to the separate continuous-angle diagnostic. `stage15_train.py:4197–4281,4284–4346,6471–6540`.

3. **Read all four B=1 cells, not just adapted/adapted.** Compare native-write/native-read, native-write/adapted-read, adapted-write/native-read, and adapted/adapted **at the same frontend and on the same subset**. An adapted-read gain with native writes is evidence of improved extraction; a write gain at fixed reader suggests a changed stored representation; an interaction means neither alone suffices. Check gap-zero greedy both-correct against full-answer LL margin, first-divergent-token margin and the fraction with **both members’ margins positive**. A frequency candidate test gives the correct magnitude in **both** alternatives: positive LL discrimination can coexist with zero open numeric accuracy.

   Across 0/32/96, inspect family and evidence-bucket LL/positive rates, gap and post-prompt per-head decay/write summaries, and fork disjointness. The `signal` gate summary is pooled across native/adapted prefills and copied into the cells; do not interpret it as four independent write measurements. The repeated filler changes text and position as well as delay. `stage15_train.py:3778–3795,3844–3883,3989–4069`; `gated_lora.py:1525–1539,1831–1845,1915–1929`.

   **Reporting limit:** the dose JSON saves curve **pair vectors**, not the trained members’ raw decodes or slot errors; EBQ saves aggregates, not its per-pair margin records, and first-difference means are not broken out by family. If Teamwork already has a sidecar, inspect parse/EOS failures, A/B collapse, frequency sign versus error-in-bins and wrapped phase error. If not, those are **unavailable**, not zero. No pair-level EBQ confidence interval can be recovered from a mean alone. `stage15_train.py:4039–4096,5482–5549,6994–7008`.

4. **Honor the stop.** Earliest all-family pass wins; A wins a same-dose tie. Then use the sealed 500-pair qualification **once**: 350 both-correct and leads of 75 in every family. A qualifying B has the separate frozen-frontend/fresh-LoRA bridge. If neither passes the initial curve, extend **only** if an arm improves its **worst margin** by at least 0.05 **and** the 20,000-draw paired, within-stratum bootstrap **one-sided 90% lower bound is strictly positive**. It is not a five-point gain in the best family or in member accuracy. `stage15_train.py:4355–4447,4451–4502,7051–7079,7424–7436`.

**Single next experiment if extension is not earned, or fails:** within v2, do **one matched 250k diagnostic selected by the existing delay rule**, not a sweep of loss, LR, gates and frontend.

- **Useful zero-gap discrimination that decays:** rank-32 LoRA on `in_proj_a/b` **versus the same frozen-frontend recipe without those extra targets**. Look for an intervention–control improvement specifically in delayed evidence use, not just lower CE. This isolates the utility of allowing those projections to adapt, not uniquely “decay” versus “write” or extra parameter capacity.
- **No useful zero-gap discrimination:** the first and cheapest discriminator in the registered branch is the independent physical reference on **original IQ versus BF16-inverted IQ**. If raw fails, investigate task/reference validity; if raw succeeds and inverted fails, investigate representation fidelity. **Do not pay for a mixer to explain a failed reference.** If both succeed, the registered single training contrast is **trainable local Givens versus frozen identity mixer**, identical LoRA/init/stream/budget. The reference uses known task windows and units offline; it must never feed the learner. The implementation evaluates the first up-to-50 pairs/family and does **not** automatically stop training on a bad reference.

The routing heuristic uses the latest dose per arm, pooled metrics, and a delay vote from **either** arm; inspect its actual `probe_evidence`, not just the diagnosis string (`stage15_train.py:6406–6468,8236–8255,8345–8469,8512–8589`). **If designing a new protocol rather than completing v2**, my first choice would be the single **loss-weight-only** contrast described above, with unchanged full-JSON evaluation. I would not insert it into the frozen v2 decision tree or use it to reopen qualification.

## 4. L4, cost, kernels and M4 readiness

**L4 is scientifically suitable for matched BF16 work; the present full evaluation is not demonstrated to fit, be hardware-matched to its baseline, or cost one hour.**

- **Actual hardware differs from the headline.** The three `results_stage15/wheel_install_modal_*.json` files, lines `3–14`, report **A100-SXM4-40GB for frozen and A, A100-SXM4-80GB for B**. All are SM80; these were not identical physical training SKUs, so do not attribute throughput differences to QR alone. Modal reports Python **3.13.3** versus Q7’s **3.13.16**; the numerical package pins match, but “identical environment” is too strong. The launcher passes the saved frozen JSON by default, and `eval_curve` consumes it if present (`launch_modal_stage15.py:288–291,1768–1771`; `stage15_train.py:6872–6890`). An L4 A-versus-B **checkpoint evaluation** is matched if both are scored there; their leads over an A100 frozen baseline are not strictly matched without an L4 frozen control or demonstrated cross-device row parity. Likewise, switching training hardware exactly at 750k introduces a change at the dose boundary.
- **Peak memory:** 9.10/9.12 is `max_memory_allocated` during the training loop, not total device memory or an EBQ peak. EBQ builds \(3\times40\times2\times2=480\) native/adapted roots before scoring; the cache is not offloaded (`stage15_train.py:3798–3809,3828–3895`; `gated_lora.py:840–869`). The same pinned model’s recorded layout has 24 DeltaNet layers, 32 value heads and \(128\times128\) head state (`research/stage10/qwen/gate1_emit/param_whitelist.json:16–41,85–112`, from repo root). At that layout, the **recurrent tensors alone** for 480 roots are **11.25 GiB at BF16 or 22.50 GiB at FP32**, before weights, KV, convolution states, forks and workspace. I did not measure the live cache dtype or an OOM. The admitted L4 reported **22.03 GiB**. The engineering remedy for a future version is to **stream one pair’s roots through the same four cells and three gaps**, preserve root/fork semantics and prove output parity—not shrink the scientific panel.
- **Wall time and cap:** Q7’s L4 **184.34/186.51 tok/s** is from three *training* windows per arm. Its adapted B=1 generation took **55.48 s for 12 examples**, and EBQ **126.79 s for 3 pairs** (`results_stage15/q7_kernel_benchmark_l4.json:1904–1928`). A full dose has **3,200 adapted greedy examples** including continuous-angle intact/swaps; B adds **1,600 current-frozen** examples, plus EBQ in either arm. A crude linear extrapolation across six checkpoints is **~24.7 GPU-hours for the adapted rows plus ~8.45 for EBQ**, before B’s extra controls and reload checks. **Not a forecast**, but already ~$26.5 at the supplied $0.80/hr. The last saved billing snapshot showed **$7.660572** compute against $27.50, not a live balance; the launcher’s pre-check is not a reservation for future spend (`launcher_meta_modal_train_arm_arm_b_tok750000.json:78–92` under `results_stage15/`; `launch_modal_stage15.py:430–442`). I would budget from the real workload, not the frozen baseline’s wall time. Colab remains a reserve; I did not verify CU balance or current 503 status.
- **`causal-conv1d`: worth benchmarking before M3C, not changing mid-pilot.** The dispatch report explicitly shows reference convolution at prefill and one-token decode. But no saved measurement establishes the speedup from adding the wheel, and it will not fix 480 resident roots. The present launcher **rejects** an installed `causal-conv1d` (`launch_modal_stage15.py:1098–1103`). Use a separate pinned image/admission: wheel and ABI, target GPU, actual prefill/decode/backward dispatch, zero-diff clean bypass, cache-fork parity, deterministic update/reload, and **timed B=1 generation and EBQ**. Adopt only if the end-to-end savings justify it. B=8 engineering-panel parity does not authorize B=8 EBQ or qualification.
- **M4 is not ready merely because the judge IDs exist.** Mistral and OLMo are the **blinded judges**, not replacement signal backbones. The frozen run log reports unauthenticated HF requests; it does not establish access to the exact Mistral weights. Before a paid M4 run, separately verify authorized access, exact revisions/tokenizers, cache space and serial loading for **both** judges; no silent substitute. `stage16_eval.py` was absent in the inspected tree and `plotting.py:340–342` is a placeholder. The auditor requires isolated judges, masked identities, independent measurements, ≥100 calibration cases, ≥90% recall/agreement, and a pre-unblinding ledger (`e2e_tests/gate_auditor_e2e.py:905–959`). Size **independent acquisition groups**, not just cases: even zero adverse events in 20 groups gives a one-sided 95% upper bound of ~13.9%, above 10%; the corresponding minimum is 29 groups at \(\alpha=.05\), 42 at \(.0125\). See `TEST_INFRA.md:24–35`.

**Bottom line:** keep the 750k runs. They establish that the optimization path is live and the projection moves, **not** that the model reads physical values. The first result to look for is whether changing only the IQ changes **both twins’ answers or candidate preferences in the correct directions**. Let that result—and the registered worst-margin rule—decide the next experiment, not the appearance of the aggregate CE.