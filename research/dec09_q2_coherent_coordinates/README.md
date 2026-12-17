# Q2: phase reference, time metadata, and physical sampling are different transformations

A short coherent baseband fixture distinguishes what the *answer* should do from what the physical trace can prove. In particular, a phase jump in one window isn't necessarily a propagation event, and sample bytes alone do not give hertz.

## Minimal coherent fixture and negative controls

Generate an analytic complex sinusoid at 125 Hz. Take eight samples at actual rate 1,000 samples/s, in two adjacent windows of four samples. The first sample of the second window has index 4. Read within-window slope in cycles/sample, and define the boundary residual after advancing the first window's slope over the four-sample interval:

$$J=\arg\bigl(x_4\overline{x_0}\,(x_1\overline{x_0}/|x_1x_0|)^{-4}\bigr).$$

Require nonzero samples and enough stable samples per window to estimate the slope. The fixture exercises arbitrary reference phase, a local jump, amplitude scale, re-labeling the same values with new clock metadata, and **actual new sample positions on the same analytic signal**. The last is synthetic resampling, not new evidence from a receiver.

| Condition | Cycles per sample within each window | Corrected jump | Hz reported with declared clock | Declared index-0→4 interval |
|---|---:|---:|---:|---:|
| Base, 1,000 samples/s | 1/8 | 0 | 125 | 4 ms |
| Rotate every sample by +90° | 1/8 | 0 | 125 | 4 ms |
| Rotate just second window by +90° | 1/8 | +90° | 125 | 4 ms |
| Multiply all amplitudes by 2 | 1/8 | 0 | 125 | 4 ms |
| **Same samples**, declare 2,000 samples/s | 1/8 | 0 | 250 | 2 ms |
| Analytically sample at 1,250 samples/s; declare 1,250 | 1/10 | 0 | 125 | 3.2 ms |
| Those same faster samples, wrongly declare 1,000 | 1/10 | 0 | 100 | 4 ms |

Whole-record phase rotation changes absolute observed phase by the rotation, not magnitude, within-window derivatives, or cross-window differences. A local rotation leaves each window's internal derivative but adds the relative local phase offset to cross-window evidence; including the boundary edge in a supposedly stationary frequency estimate is a mistake. A gain change affects amplitude by ×2 and power by ×4 here, not any unit phasor. No time relabel or physical sampling operation is inferred from phase rotation.

**Coordinate law.** For a new time coordinate $t'=\alpha t+\beta$, $\alpha>0$, the same continuous signal has numerical frequency $f'=f/\alpha$, elapsed duration scaled by $\alpha$, and phase at numerical origin $\phi'=\phi-2\pi f\beta/\alpha$. With the same indexed samples, normalized cycles/sample and phase at each particular sample are unchanged. This is covariant *coordinate arithmetic*, not a change in physical SI frequency. Merely relabeling the rate while still calling the unit SI Hz can produce a numerical answer that is physically wrong. Actual resampling at fixed physical tone frequency changes cycles/sample, while truthful metadata recovers the same 125 Hz.

## What a window jump can and cannot identify

The exact same eight **signal-channel** complex values can arise from (i) a real signal-only phase step, or (ii) a step in the receiver's phase reference. A classifier seeing only that signal cannot distinguish them, even noiselessly. For a local, independently stable reference acquired in the same receiver phase convention, comparing the phases of $x_n\overline{z_n}$ cancels a shared reference step. It does not cancel a signal-only phase step. The check uses a separate stable analytic 250 Hz reference and subtracts its own phase slope before reading the jump: 90° remains in the signal-only case, and zero in the shared-reference case. This is a decision about **two known mechanisms and a trustworthy common reference**; an arbitrary reference-path phase jump or an unmatched channel destroys the argument.

## What sample values can and cannot say about rate

With unknown common LO offset $L$ and ideal alias-free normalized phases $d_i$, a tone of true frequency $f_i$ yields $d_i=(f_i-L)/F$, where $F$ is actual samples per SI second. One known tone is not enough to identify $F$ when $L$ is unknown. For known reference 100 Hz and observed normalized frequencies $(1/10,1/5)$, both of these worlds produce **the same complete reference and target sample strings**:

| Actual F | Actual L | True target frequency |
|---:|---:|---:|
| 1,000 samples/s | 0 Hz | 200 Hz |
| 1,200 samples/s | −20 Hz | 220 Hz |

A second known tone at 300 Hz differs between these worlds. In general two independently known tones give

$$F=\frac{f_2-f_1}{d_2-d_1},\qquad L=f_1-Fd_1.$$

A certified *spacing* alone gives the rate; an absolute reference fixes the LO. If normalized frequency errors are adversarially bounded by $\epsilon_1,\epsilon_2$, let $\hat d=\hat d_2-\hat d_1$ and $\epsilon=\epsilon_1+\epsilon_2$. For known positive $f_2-f_1$, the exact rate interval under the supplied error box is

$$\left[\frac{f_2-f_1}{\hat d+\epsilon},\frac{f_2-f_1}{\hat d-\epsilon}\right]$$

when $\hat d-\epsilon>0$. If $\hat d-\epsilon\le0<\hat d+\epsilon$, its upper endpoint is unbounded; if $\hat d+\epsilon\le0$ the data do not fit a positive rate. This assumes the shared constant LO, correct reference identity, alias-free ordering, and a single sampling-rate epoch. Safety action: do not provide a precise Hz claim from an uncertain difference, a single reference and unknown LO, or a hidden metadata relabel.

## Reproduce and use as a protocol

    python -B verify.py | cmp - exact-check.json
    lean --version
    lean Coordinates.lean | cmp - lean-axioms.txt

The exact JSON stores a portable hash of normalized analytic phases and amplitude. The executable also constructs numeric I/Q, checks measured phasor ratios and power against the exact values, checks identical I/Q bytes for the ambiguity, and verifies the second known tone breaks it. `verify.py --rate-contract` accepts an independently sourced two-tone metadata receipt as JSONL: `reference_hz`, `normalized_cycles_per_sample`, `errors_cycles_per_sample`, plus the required provenance flags (known frequency references, alias-free ordered readout, shared clock epoch, shared constant LO and credible errors). Flags are not hardware attestation. The self-contained fixture reports a finite bracket [20000/21,20000/19] samples/s and a second case with no finite upper rate. For any real trace the receiver should log trustworthy time units and reference-path provenance before this score is used.

Seven Lean 4.19 declarations passed on integer phase differences/cancellation, removing the LO, distinct-tone uniqueness, the single-reference observational ambiguity and nominal-rate bias. The continuous sampling and bounded-noise interval argument is written above rather than formalized end to end. No `sorryAx`, recording, model or physical device run.
