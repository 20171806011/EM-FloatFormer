# Four-arm CPU diagnostic: gain, block correspondence, phase and rare mismatches

Design only. No V51 actual panel, fit, heldout access, Qwen rerun, GPU, or push.
Prior frozen results: V49 scored 0/18 strict roots and never rejected; V50
scored 0/18 and always rejected on a different dev set. No between-run paired
causal effect is estimated. A V49 training-root witness was replayed through
the same FP32 projection implementation, not byte-matched to unretained
original tensors. The V49 endpoint had wrong-slot ranks and no common rejection
interval. Those observations are not outcomes for the design below.

## Proposed paired diagnostic, not a new fitting recipe

Use one preselected, authorized, labeled-after-seal panel and freeze the
checkpoint, comparator weights, scores/threshold, masks, dtype, source of
timing and operation order, and family splits. H/R enter unchanged at the
source boundary. Distinguish stored byte-equivalent recordings from each
arm's deliberately transformed evidence supplied to the frozen computation.
Store a complete per-root roster: six ordered two-candidate histories,
three late references (truth P/Q/ABSENT balanced), optional one unrelated
late reference per history. Keep all children and noise descendants with
their root. No training, threshold refitting, per-condition normalization
or best-arm selection. Pair all four arms by UID with the same base
observations and all eligible rows; no replacing unreadable roots. Compare
rank margins and full-trial success as well as per-class rejection and
availability. An unchanged-source reader may be a diagnostic witness, but
not a replacement output. Any exact match via auxiliary processing is an
assisted bench result, not native inference.

| Arm | Only addition relative to preceding arm | Preregistered interpretation |
|---|---|---|
| A | None; untouched frozen comparator/operation | Reference for same-input differences. |
| B | Independently normalize old and reference observations by one global positive RMS scalar each, computed with legal masks before comparison | B over A on gain-only controls, and invariance under a known positive rescaling, supports gain sensitivity. If source encoding has already normalized or R/H zero energy, do not claim this factor was tested. |
| C | B plus fixed correspondence of within-slot blocks using acquisition/timing information available independently of the reference identity | C over B supports a correspondence opportunity in this interface. Do not split/label by true slot, choose a lag by answer, search candidates, or assume chronological row geometry undocumented. Invalid/ambiguous physical maps stay blocked. |
| D | C plus a single documented global phase canonicalization per comparison, not independent phase per block or class | D over C on phase-only controls supports global coherent phase sensitivity. RMS, pairing, and phase can interact; D only tests adding phase conditional on B,C. If projected dimensions do not support a justified complex phase action, report the arm unavailable, or explicitly run a separately declared upstream assisted diagnostic. |

Rare mismatch is a **within-arm** contrast, not an extra fit or fifth winning
arm: report equal-denominator rejection of two-edit near foils separate from
independent foils and check all exact positives. Compare the signed true vs
other-slot margin and accepted-foil score margin; a maximum local residual
may be descriptive if predeclared, never a replacement score. Near-only
failure conditional on readout says global discrimination on small edits
remains poor, not that the representation mathematically erases them.
History-only and reference-only can each answer 6/18 core; one-slot+reference
12/18 where the other slot is truly invisible; always reject 6/18. Verify
these input restrictions from actual exposed bytes before using the bounds.
Near negatives must be physically true absences, not values adversarially
selected by any model. Report absolute calibration (e.g. exact zero absent
logit) separately from relative slot ranking; improved relative ranks with
failed rejection do not authorize optimizing a cutoff.

Hold operations frozen and apply isolated synthetic perturbations as
calibration: gain-only, reference storage-order permutation with fixed
clock tags, phase-only, all combined, weak two-edit variant. A positive
result in a single arm is conditional on preceding operations; a nested
sequence does not estimate full interaction effects or localize a layer.
Do not transfer perfect toy recovery to RF, native host behavior, general
reliability or an untested fitted comparator. This is a prospective gate,
not permission to access heldout or infer new V51 results.

## Toy implementation and exact smoke

Run `python3 -B toy_diagnostic.py` with Python stdlib only. A **transparent
toy** distance decoder intentionally uses synthetic complex vectors and a
fixed physical block tag, not the V49/V50 network or their actual projection.
All four modes share one deterministic fixture (four roots, 24 complex
samples, 18 core prompts plus six IID controls/root); there is no fitted
parameter. Predeclared threshold 1/16, immutable across all modes and
scenarios. Each candidate triplet differs at exactly two symbol positions.
Stored block permutations and gain/phase/nuisance settings are generated,
not inferred from labels. The two edits may be damped but unchanged in
identity. Zero energy is not produced by this fixture. Local max residual
is logged without influencing decisions.

Strict core roots in order A/B/C/D: clean 4/4/4/4; gain-only 0/4/4/4;
block-only 0/0/4/4; phase-only 0/0/0/4; joint 0/0/0/4; joint + weak edits
0/0/0/0. In the final toy stratum D locates all 48 positives and rejects all
24 IID foils, but rejects 0/24 near foils. These are engineered sanity checks
with no inference over draws. They demonstrate why an IID-only pass would
misdiagnose the rare-edit problem. Full counters are in toy-results.json.
