# EM-FloatFormer: independent reconstruction checks after V37

These are owner-directed follow-up controls, not a rerun of V37, a replacement
Work task, the original G2 adapter, model weights, or field results.
Prior round: [V37, originally scoped NO_GO](https://github.com/20171806011/EM-FloatFormer/commit/6c04b886fad45a02925844605046c963c9cd1513).
V37 passed 96/96 returned true intervals; it failed fixed absence and
modulation gates. The follow-up isolates why before asking a new joint question.

**Class A3.** A fixed lag-4 differential moment on a 1,280-byte route gives
64/64 whole mother successes under all three predeclared primary synthetic
conditions (20 dB, constant arbitrary carrier offset, and 6 dB). Stress
extrapolation gives 62/64 at 0 dB and 3/64 at -6 dB. Gain/global-phase negative
control and instantaneous equal powers passed. This is known two bursts per
scene, not universal detection or automatic clock discovery.

**Class B1.** Same classifier, independent 32 mothers: nominal 4, 4.2
samples/symbol and gentle sweep each 32/32; periods 8 and 12 give 3/32 and 0/32;
stronger sweep 7/32. Locations were correct across these conditions. A fixed
lag can confuse same-symbol short transitions and long coherent pooling can
cancel a swept carrier. This is a concrete boundary even when given correct
event neighborhoods, not a signal class/semantic limitation of Qwen.

**Presence P1.** On a separate 64-mother cohort at 8 and 20 dB (same
mothers across paired layouts, not independent branch replications), the old
raw center verifier and a separately calibrated center rule falsely admit all
512/512 center-copy absent queries; three windows fix that family but blindly
admit 512/512 of a different three-edit absent family. The whole-packet hard
comparator rejects that family but abstains for all one-edit cases at both
levels, and rejects all true questions at 0 dB. "Whole packet" here is a raw
comparator, not a claim of a sufficient compact store.

The structural collision in `root-audit/REFERENCE-COVERAGE.md` explains
why threshold tuning cannot repair missing reference coverage. We checked
the exact historical reference-window operator on 192 new analytically
paired examples with visible feature bytes identical; that exercise is a
coupling, not a performance rate. The independently drawn P1 negatives
are separately scored.

## Offline audit

The archives contain synthetic generators, frozen protocols, score/ground
truth records, and replayers; follow the README in each subdirectory or
nested ZIP. All raw waveform arrays, hidden states, real data, weights,
credentials and live caches are excluded. Designed controls are not a
claim of real RF generalization. No paid compute, 4B/LoRA, production
stage promotion or Qwen host trials.

## Joint P2: scoped synthetic gate passes, then meets a low-noise boundary

The P2 program computes both the fixed C2 class statistic and a full-packet
content verifier from one sealed 9,472-byte main representation (8,192 B
of four-sample complex means in paired FP16 plus 1,280 B of class summaries).
It searches legal time positions and a three-point CFO bank, and separately
tests dense mismatch and explicit one/three-edit alternatives via a fixed
soft likelihood. Raw F-exact serves as a separate 65,536-byte control; it
does not feed the compact decisions. No query or class label steers writes.

At 20 dB, 8 dB, and an in-bank fixed CFO at 8 dB, one capture gives 64/64
strict mothers in each condition. Per condition there are 512/512 correct
localized classes, 512/512 correct true returned intervals, and 2,560/2,560
rejected same-modulation absent references (including one-edit forms), with
zero abstentions. The 64 mothers are reused across the paired conditions;
this is not 192 independent observations. On the same 8 dB representation,
the dense-only verifier falsely admits 1,248/2,560 absent queries. The
predeclared sparse-plus-dense alternative eliminates those false admissions.
The benefit is tied to that tested alternative family, not to arbitrary
message edits or signal models.

At 0 dB with one capture the strict result is 4/64, true intervals 420/512,
12 true rejects and 80 true abstentions, with 184 false admissions (all in
the one-edit arms). With four *total* extra-evidence captures per original
scene and per reference, phase/timing/gain/CFO aligned and averaged before
sealing, this same synthetic condition becomes 64/64. This is an acquisition
resource diagnostic, not four rereads of one realization, not a claim that
four is necessary, and not zero-latency capture. No general clock/frequency
robustness is claimed. Class B1 independently exposes failure at different
clock factors and strong chirp.

One CPU/thread, 49.57 s process wall, peak recorded RSS 39,464 KiB for the
P2 producer. Ledger storage and full acquisition cost are distinct. The
tested gate passes only this product of known four-sample timing, rectangular
iid PSK and disclosed nuisance settings. A reasonable next task is a single
host-independent matched test outside the known CFO/clock grid and under
unknown channel and acquisition constraints, before opening a host trial.

Archive links:
- [Separate controls and root audits](emf-v37-independent-controls.zip)
- [Joint P2 source, scores, truth, seals, and replay](emf-v37-joint-rebuild.zip)

P2 offline: unzip, enter `presence-b`, check `sha256sum -c SHA256SUMS`,
then use `python3 -B audit_joint_p2.py .` to compute all condition/arm
rows from the seal. The original replay writes derived files; use a clean
scratch copy with generated CSVs/VERDICT removed if re-running it.

## Independent class-only redesign C (not the classifier used in P2)

After the fixed-lag failure, the independent class lane preregistered an
equal-byte 2×2 ablation on a third, fresh seed namespace. At the same
1,280-byte per-record class budget, lag 12 with row-local coherence
passed the five individual primary 6 dB gates (complete mothers
64/58/64/61/64 of 64; intersection 57/64). The original globally pooled
lag-4 method was 64/0/12/12/26 on those same conditions. The marginal
Q-back-and-forth challenge reached exactly its predeclared target
244/256 in its weakest arm. Outside the predeclared family (24
samples/symbol, larger sweep, or 0 dB), the redesign did not pass.
This is a separate **class-only** result, not a jointly retested replacement
for the classifier used by P2.

[Equal-budget classifier redesign source and scores](emf-v37-class-redesign.zip)
