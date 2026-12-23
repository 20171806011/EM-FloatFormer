# Minimum paired phase/reference diagnostic (finite and synthetic)

**Purpose.** Check that an implementation retains the task contrast and uses the declared reference correlations, not just a waveform's magnitude features. This test has exact pass and fail regimes before any training or measurement. It is a synthetic binary phase/reference interface, not an assertion that quantized symbols model an analogue Gaussian channel.

## Observation and erasure timetable

1. Early payload is six independent binary coordinates x1,...,x6, fully available to the encoder. A signed symbol represents each bit: 0↦(I,Q)=(1,1), 1↦(−1,1). The two points have both equal magnitude and equal component magnitudes. They are integer atoms, no random analogue perturbation or physical capture.
2. Fix a hard b-bit seal; erase all early payload and working buffers other than this seal. No per-example truth, early phase trace, or seed is handed to the later decoder. The layout is either known before sealing or revealed explicitly in the separate late-layout test; a public layout identifier is not evidence about x.
3. The later device yields four signal symbols and one pilot symbol, with underlying bit labels y=(x1+e[g1], x2+e[g2], x3+e[g3], x4+e[g4],e0). Additions are mod two. Disturbance (e0,e1) ranges over all four assignments for each fixed x. Paired uses g=(0,0,1,1), crossed uses g=(0,1,0,1). The device generates these finite symbols by rule, not by implementing electromagnetic XOR. Both menus pay the same five replies, four distinct signal-address occurrences, and one identically declared pilot output. Each individual signed reply is fair conditional on any fixed x under the complete nuisance enumeration, in both menus. The joint dependencies differ.
4. In the late-task test disclose which target was chosen only now. Task one is (x1+x2,x5); task two is (x3+x4,x6). Both must be recoverable pointwise from the same seal plus the same late waveform for all disturbances. The early-task control, a different experiment, gives the task to the encoder before erasure. No joint target is required in a single query: because the exact same state and observations could be given either task, zero error for both is equivalent to recovering their stack by running the two decoders on copies of that data.

## Predictions and matched explanations

| Timing and late display | Paired optimal seal | Crossed optimal seal |
| --- | ---: | ---: |
| Task known before erase; signed I/Q | 1 bit per task | 2 bits per task |
| Task only after erase; signed I/Q | 2 bits shared | 3 bits shared |
| Task only after erase; late component magnitudes (seal intact) | 4 bits shared | 4 bits shared |

With unknown layout and unknown task at seal time, signed shared optimum is 3 bits.

Paired: y1+y2 and y3+y4 directly recover the two phase contrasts; retain x5,x6. Crossed: the pilot cleans x1 and x3; y2+y4 cleans the sum x2+x4 but not either one. Retain x2,x5,x6, then compute x4=y2+y4+x2 and recover both requested contrasts. The two contrasts share exactly one missing direction in the crossed layout; counting two missing contrast bits would incorrectly predict four total seal bits. For an early-known task, retain just its own x5 or x6, plus x2 in crossed layout. None of these encodings uses a seed.

Independent lower-bound certificates use same-observation cliques, not the claimed decoder. In paired layout the span of e5,e6 gives four distinct stacked targets at a common late signed trace. In crossed layout the span of e2+e4,e5,e6 gives eight distinct stacked targets at a common late signed trace (vary e1 accordingly). For an individual task project the same clique onto only that task's target. If retaining only component magnitudes of the late data, every trace is identical, and e1,e3,e5,e6 give sixteen distinct stacked targets. Therefore the four-bit magnitude requirement is exact. These coordinate direction symbols e_j are payload directions, not the disturbance labels e0,e1.

## Fail controls

- **Same archive, amputated late phase:** remove signs only from the late display, not from the seal. Magnitude-only input must give exact collisions below four bits. Its failure cannot be blamed on a weaker early encoder; even an arbitrary early encoder of fewer than four bits is insufficient. The checker reports a concrete pair of distinct payloads with identical seal and late magnitude trace but different targets.
- **Wrong correlation with intact phase:** run the paired archive and paired decoder on the crossed layout. For each fixed x and each task, exactly two of four disturbances flip the claimed contrast while preserving the dormant x5 or x6 component. Magnitudes and individual signed marginals cannot diagnose the swap; the wrong rule makes 256 errors in 512 test calls.
- **Resource/scoping:** if a would-be baseline can reread erased payload, retain an uncharged seed carrying x, use a task tag pre-seal in the late-task test, or access the signed display in the magnitude-only test, it did not run this benchmark. A check passing only in the known-task timing does not pass the common-seal timing.

## Replay and reuse

Run python3 check.py; it uses fixture.json. Compare audit.json exactly. The generic certificate function independently enumerates each matrix/noise menu, common late traces, and archive collisions; a matching lower witness and passing candidate archive certify the exact result. Do not label unmatched upper/lower values as exact. The built-in explicit signed decoder and prelocked fault assertions refer to this particular diagnostic; for a different matrix fixture supply corresponding candidates/decoders and replace those bespoke assertions. No executable is a training script.

What this does **not** test: analogue scaling, ADC/phase noise, achievable Gaussian accuracy, nonbinary propagation effects, or actual LLM hidden states. A physical implementation would first have to produce and verify its own joint error model; matching amplitude distributions alone is not that verification. No RF observations, actual hardware access, Qwen execution, or external transmission occurred.
