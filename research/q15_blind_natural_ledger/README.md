# Q15: Two natural-event lists and a blind audit are not a linked confusion matrix

A genuinely independent audit can determine the total number of natural targets and still fail to tell whether the detector found them. In the finite example here, two selective but highly specific registries, all digital-injection scores, and **every uniformly pooled, unlinked audit count** can be the same while natural recall is either **1/3 or 20/39** and false alarms are either **7 or 0 per hour**. The missing receipt is the binding between an independently judged natural RF event or negative and the detector's frozen time-slot decision.

With a separately justified bound on the two registries' association among true events, the missing hidden counts and the natural metrics have sharp finite-frame bounds. A sampling plan that obtains complete independent truth on a small, preselected part of the actual time exposure and retains the binding can shrink those bounds. If recorded independently and already available, stratify adjudication **after** locking the detector, not physical acquisition after learning the past.

[Model and audit design](THEOREM.md) · [Lean coverage](COVERAGE.md) · [Exact CPU fixtures](CHECK.json)

## Relationship to existing evidence

- [Q15 natural truth](https://github.com/20171806011/EM-FloatFormer/tree/d2f383e40fcc1486d27f2c4b47b3ab95c5413f59/research/dec09_q15_natural_truth) and [BRAMS blind scan](https://github.com/20171806011/EM-FloatFormer/tree/e9c3749152f18dce7e87f056072eaf0574ad96ba/research/dec08_brams_full_search) distinguish proximity to an optical time from an independently adjudicated RF echo. This study does not relabel off-reference triggers as false alarms.
- [Q15 clock binding](https://github.com/20171806011/EM-FloatFormer/tree/3eb3145627550526761a74ff52a2473af4ae64c0/research/dec09_q15_clocked_truth_binding) and [joint time join](https://github.com/20171806011/EM-FloatFormer/tree/905d23a771b6d140446130706125c920e9baa859/research/dec09_q15_joint_time_join) address time alignment itself. This finite ledger assumes it has already established which target and potential alarm each opportunity means; ordering alone cannot supply missing labels.
- The [shared-blind witness-port design](https://github.com/20171806011/EM-FloatFormer/tree/0170571e160cdccd437c5b0c8cd2ad341f2d2255/research/dec09_q15_shared_blind_regime) allocates multiple ports to find confirmed missed events and requires a complete complementary coverage menu. The [grouped truth audit](https://github.com/20171806011/EM-FloatFormer/tree/d87b42f5f1729fdf68d88c9be38594a9b23c4cc9/research/dec09_grouped_truth_audit) concerns a paired rollout, including selective returns. This is instead a one-detector natural confusion ledger with selective positive lists, an explicit dependence sensitivity analysis, and an independent but unlinked count as a negative control.
- [Q20 common-interface replay](https://github.com/20171806011/EM-FloatFormer/tree/e336208f654948b56ca02e9cf7bfebe821347542/research/dec10_q20_blind_mini) keeps digital waveform edits, independently computed numerical archive truth and natural source truth separate. No new radio replay, source identification, or trained detector result is claimed here.

Classical incomplete-table capture estimation goes back to [Fienberg](https://doi.org/10.1093/biomet/59.3.591); the design-based weighted count identity is [Horvitz–Thompson](https://doi.org/10.1080/01621459.1952.10483446). The application-specific result is a joint integer confusion ledger, an exact indistinguishability example surviving independent **aggregate** truth counts, and a small binding-aware audit contrast.

## Reproduce

Use Lean 4.36.0 and built mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 on LEAN_PATH. Then:

    set -o pipefail
    ./replay.sh | diff -u LEAN_CHECK.txt -

The Python arithmetic replay uses only the standard library. It does not obtain any waveform, label, or instrument access.
