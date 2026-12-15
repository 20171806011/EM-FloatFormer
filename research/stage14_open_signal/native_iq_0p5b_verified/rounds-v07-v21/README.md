# Native I/Q evidence selection — rounds 7–35

This index archives the completed synthetic CPU development rounds following the [rounds 1–6 summary](../README.md). The results, protocols, source, per-example records and reproducibility instructions are in the round ZIPs. Two superseded/interrupted branches are retained explicitly as process evidence, not experiments that completed. No new experiments were run to prepare this release. These are not real RF recordings, 4B tests or stage-promotion results.

| Round | Result and boundary | Package |
|---|---|---|
| 7 | Naming and formatting did not solve binding: all four intended answers correct on 0/48 opposed records in both arms and wording families. | [V07](emf-native-iq-v07.zip) |
| 8 | Literal-text carrier control: native canonical 6/8 without, 7/8 with the fixed diagnostic postfix; intended answers all correct on 0/2 opposed records. | [V08](emf-native-iq-v08.zip) |
| 9 | Matched translation: original anchor 96/96, left/middle/right 35/36/27 out of 96; only 6/96 correct under all three layouts. No alignment follow-up. | [V09](emf-native-iq-v09.zip) |
| 10 | Public RAW64 proxy only, not true G2: external arithmetic 12/12, native host 0/12; forced choice 6/12. | [V10](emf-native-iq-v10.zip) |
| 11 | Original input weights located; incomplete historical source/runtime identity. No G2 or host run. | [V11](emf-native-iq-v11.zip) |
| 12 | Genuine G2 constructor ran. First observed identity divergence was QR Q/R; historical gate rejected. No host run. | [V12](emf-native-iq-v12.zip) |
| 13 | Newly named functional G2 baseline: separate arithmetic 12/12; native host 0/12, forced choice 6/12. | [V13](emf-native-iq-v13.zip) |
| 14 | Original unexecuted protocol retained separately. Joint link plus native final norm: eight updates; native 0→4/8, forced 4/8, both evidence-switch pairs 0/4. | [Training](emf-native-iq-v14-train.zip) · [Protocol only](emf-native-iq-v14-v0-not-run.zip) |
| 15 | Initial interruption saved four groups and no holdout. Authorized cold repeat completed eight groups: original 0→4/8, forced 4/8 throughout, both switch pairs 0/4. | [Completed run](emf-native-iq-v15-complete.zip) · [Interrupted run](emf-native-iq-v15-interrupted.zip) |
| 16 | Learned late cross-position link: native 0→2/8, forced 4/8; external raw and compressed readouts both localized 8/8. | [V16](emf-native-iq-v16.zip) |
| 17 | Zero-fit: external reader localized 8/8 using actual pre-question layer-0 cache values; native evidence choice still failed. Ordered-write prototype checked offline only. | [V17](emf-native-iq-v17.zip) |
| 18 | Pre-fit stop: centered output variation ≈1.6e−6 below 1e−5. No host forward or holdout score. | [V18](emf-native-iq-v18.zip) |
| 19 | Q/K normalization restored pre-fit variation; eight updates completed. Native training 0/32 and holdout 0/8; forced holdout 4/8 and both switch pairs 0/4. | [V19](emf-native-iq-v19.zip) |
| 20 | 128 local updates. Unseen localization 8/16, reference switch 0/8, reject 0/8. Qwen not loaded. | [V20](emf-native-iq-v20.zip) |
| 21 | Complete reference library: dedicated offline position readout reached 16/16 in each phase. Learned reference switching and rejection stayed at 0/8 per phase. Qwen not loaded. | [V21](emf-native-iq-v21.zip) |
| 22 | Real-key alignment 80/80 per phase; true key never outscored null, but the summed 512-key probability still misfired on absent inputs (rejection 0/8 per phase). 128 local updates; no Qwen loaded. | [V22](emf-native-iq-v22.zip) |
| 23 | Both phases clear local binding (16/16 and both paired tests 8/8 per phase). After 8 real Qwen joint-fit groups, heldout native and forced 4/8, A/B 0/4; rejection degrades to 6/8 per phase. | [V23](emf-native-iq-v23.zip) |
| 24 | Frozen upstream maintains both phase gates. Writer readout retains present localization and paired swaps, but absent rejection drops to 1/8 per phase; all 14 false positives are partial event edges. No Qwen loaded. | [V24](emf-native-iq-v24.zip) |
| 25 | Designed readback from actual FP32 writer values recovered evidence with worst vector error 3.94e−8. Learned rejection real 8/8, quadrature 6/8 (required 7/8); no Qwen. | [V25](emf-native-iq-v25.zip) |
| 26 | Blind no-reference rank-64 readout passes both phases before and after a real 8-group Qwen fit; the prior learned readout also passes this cohort. Native 0/8, forced 4/8, A/B 0/4; evidence ablation changes margins but not choices. | [V26](emf-native-iq-v26.zip) |
| 27 | Same-content first-64-row reversal shifts native logits but forced choices stay first; offline relative position 8/8. Exact-question text control also fails (native 0/4, forced 2/4). No training. | [V27](emf-native-iq-v27.zip) |
| 28 | Two of four bare first-sentence continuations contain correct explicit answers; original first-token result is unchanged. Fixed stem and explicit role labels both yield 2/4 per family and zero correct pairs. Text gate closed; no I/Q. | [V28](emf-native-iq-v28.zip) |
| 29 | Pure-text factorial: role choice native and forced 8/16, correct reference pairs 0/8. Reversing mention order reversed the signed reference effect in three of four layouts. Reverse role-to-symbol lookup native 0/16 and two-candidate 14/16. Neither normalization passed; no I/Q. | [V29](emf-native-iq-v29.zip) |
| 30 | Frozen Qwen terminal-state ridge on held-out symbols: 32/64, matching recency; 0/8 families entirely correct. Does not rule out other decoders. Implicit-text and I/Q gates stayed closed. | [V30](emf-native-iq-v30.zip) |
| 31 | Local directed relation on previously seen synthetic signals: chronology 8/8 when matched, but false ordinals on 4/24 absent-reference cases. Joint gate closed; no host or conditional reuse test. | [V31](emf-native-iq-v31.zip) |
| 32 | Six previously studied synthetic groups: frozen relation plus moment calibrator rejected 24/24 absent references and preserved matched chronology, vs 23/24 rejection for the peak comparator. 576 graph query permutations and eight zero-reference writes verified; no host or new I/Q. | [V32](emf-native-iq-v32.zip) |
| 33 | Real returned intervals fixed two centroid misses, but crossing identical donor references across six known synthetic mothers yielded 4/240 false admissions for moments and 7/240 for peak. Joint gate did not pass. | [V33](emf-native-iq-v33.zip) |
| 34 | A development-locked cosine witness on existing 116×32 storage downgraded four crossed false admissions: 239/240 rejects, one abstention, zero admissions; retained true location/order unchanged. Limited to previously studied periodic synthetic signals. | [V34](emf-native-iq-v34.zip) |
| 35 | New paired synthetic periodic control passed; clean aperiodic true rows remained locatable but the presence readout rejected all, and independent noise put all negatives above the frozen cosine threshold. No host. | [V35](emf-native-iq-v35.zip) |

## Reproduce the evidence

1. Download and unzip the package for the round. Review its REPORT, DESIGN, COMMANDS and recorded stop/result receipts. Follow the package's offline readback commands from its extraction directory. Offline replay recomputes metrics from archived rows; it is not a model rerun.
2. To rerun CPU inference or training, use the frozen protocol, source versions, dependency notes and original commands. Several rounds require separately authorized G2 or connector checkpoints; where unavailable, only the archived score replay and public-source checks are portable. Legacy module paths may need to be mapped to your local environment. An interrupted or never-executed condition must not be scored as zero.
3. This public repository does not include private model weights, trained parameter arrays, optimizer state, recordings, or live caches. V7/V8 also omit the optional frozen diagnostic postfix tensor and replace private task IDs; refer to their PUBLIC_EXPORT_NOTES and use PUBLIC_SHA256SUMS for the exported files, not their original intake locks. Other round ZIPs are exact copies of reviewed evidence packages and contain no exported parameter arrays. The original private bundles remain retained separately.
4. See [PACKAGES.json](PACKAGES.json) for the public file list, sizes and checksums. Treat paired synthetic cases from one mother as dependent, and read all ratios at their reported denominators.
