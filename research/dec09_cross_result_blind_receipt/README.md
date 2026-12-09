# Cross-result blind receipt: a valid event is not necessarily useful evidence

**This is a synthetic semantic conformance check, not a Stage 10 release
gate.** It adds one small layer over the previous time/record receipts:
given a sealed synthetic input and precommitted follow-up, which conclusions
are *forced* by that particular typed observation? Valid but uninformative
follow-up must produce a specific abstention, not an accurate-by-luck
answer. Results say nothing about an actual reader's internal evidence use.

## Why it is not another four-shot preregistration

- [b6cbbe1](https://github.com/20171806011/EM-FloatFormer/commit/b6cbbe1)
  defines a four-shot real bench **plan** for absolute W1 localization
  and independently checks unchanged gain/W2; it gives the tested arms
  **zero** post-freeze acquires. It remains the right planned intervention
  for that question. Here we check whether an already lawful receipt
  supports the *claimed scope*, plus a distinct one-live-read prediction
  after independently metered prior calibration. No extra bench shots
  are proposed or tried.
- [649cd208](https://github.com/20171806011/EM-FloatFormer/commit/649cd208)
  is the source-to-producer-to-wire plus independent truth requirement.
  A syntactically valid native packet, shared program lock or archive
  join does not pass it. The current checker consumes **no** actual
  34-byte record or native metadata; it cannot satisfy that missing link.
- [92bff271](https://github.com/20171806011/EM-FloatFormer/commit/92bff271)
  already tests synthetic encoding, causal receipt ordering, phase
  provenance and role budgets. This does not replace its generator
  or repeat oracle/reader trials. The addition is a small shared
  compatible-world table that can accept a well-formed observation
  *and still reject the claimed knowledge*.

## What the executable locks and scores

Every synthetic episode has one opaque frozen old-record digest, one
question/context, and an allowed call list. The complete pre-reveal
declaration has the candidate-visible fields and its **conditional
resolution table**: what answer set would remain for each possible
valid result of the named evidence. The checker does not expose the
actual synthetic world to that declaration. A receipt must bind the
same synthetic packet, required parent/epoch or calibration cohort,
role, sampled window or reference locator, typed scope and value,
after the seal. Unexpected, missing, malformed, re-timed or
contaminated records fail closed. The hash and event indices enforce
this local fixture order only; **they are not external timestamps,
signature verification, or physical attestation**.

The simulated referee then asks which of the predeclared counterworlds
survive the valid receipts. For a non-singleton, the allowed result is a
null answer and a named missing control; a proposal that correctly
guesses the synthetic private label is still rejected. This is a
claim about the registered **finite fixture**, not a theorem that
any open-ended real waveform is identified when a compatible set is
a singleton. All same-context counterworlds have identical visible
old views; different answers cannot be justified from those
identical views alone. Neither that equality nor a valid typed
later contrast shows that a frozen host attended to a specific
coordinate. To make an evidence-use claim in a real trial would
still require admissible outcome-bearing contrasts under identical
full cue context and a reader comparison, not just immutable
locations, words, a generator action, or successful format parsing.

| Frozen typed question | Lawful but insufficient receipt | Resolving receipt in this fixture | What is *not* a pass |
|---|---|---|---|
| Q12: a W1 score effect at **fixed** gain | Ordinary edit: same-parent W1 edit and a real score change, but gain \(1/6\to1/8\). Direct and gain-only worlds both predict \(1/56\). | Clamped edit: separate referee-only W1 replacement, independent same-parent W2/gain receipt, \(g=1/6\) before and after. The fixture's worlds give \(1/56\) vs 0. | Edited-window ID, equal replacement size, or a different gain asserted to be clamped. No post-edit referee truth is returned as reader evidence. [9820929](https://github.com/20171806011/EM-FloatFormer/commit/9820929) |
| Q8/Q9: which one selected window can change a disputed answer after calibration | Disagreement audit: the independently joined **population** checksum on paired candidate disagreement is \(-1/4\) in both worlds. | Also agreement audit: matched sign-truth checksum on the **agreed** stratum of the disputed prefix, \(+1/4\) vs \(-1/4\). This separate calibration receipt picks right with positive polarity vs left with inverted polarity. | Treating audit as the live read, scoring only frozen sign when claiming recalibrated value, or assigning a future second candidate to the live chooser. [b293898](https://github.com/20171806011/EM-FloatFormer/commit/b293898) |
| Q16: coherent held three-line tick power | Even probe: native fits/carrier plus valid **complex sideband relative** product. On \(\theta\in\{0,\pi,\pm\pi/2\}\), the target remains either \(\{10,2\}/36\) or \(\{8,4\}/36\). | Two quadratures: two independent first-harmonic interface contrasts identify all four finite support cases; held power never supplied as a pilot. | Treating the sideband ratio as two individually carrier-referenced phasors, or treating correct separate native fits as certified composition. This is a finite control, not full-circle calibration tested on hardware. [6642cf4](https://github.com/20171806011/EM-FloatFormer/commit/6642cf4) |

The route check distinguishes the parent binding of one simulated
business read from the population calibration binding of the audit. Each
truth contributing to a real population moment still needs its own
independently matched source/epoch/pair seal. The two designed audit
moments are not two live reads or two labeled trials. After the audit
receipt is accepted the chooser seals the **one arm** and both
conditional answers (including whether they revise the frozen prior)
before a simulated new sign arrives. Repeating, substituting the
unchosen sign, or relabeling an audit receipt as a business read
fails closed. This stage describes a matched stationary hypothetical;
it is not a stochastic policy accuracy calculation or a live trial.

```text
python3 -B check.py | cmp - exact-check.txt
sha256sum -c SHA256SUMS
```

The exact replay includes supported abstention for every insufficient
legal arm, rejected lucky answers, matched positive controls, and
contamination failures. This is an executable conformance artifact
using previously proved fixture values (no new mathematical claim and
no new Lean proof). No native producer is modified; no real capture,
sealed file, model, contact, or spend was used. The outstanding native
request is still the independent actual source-to-wire and matched truth
receipt for a lawful common parent, followed by a reader test. **Native
Stage 10 remains GATE1_STOP.**
