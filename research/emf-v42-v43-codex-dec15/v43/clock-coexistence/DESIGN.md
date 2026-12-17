# V43 successor mathematical witness, fixed before enumeration

This is a separate exact finite channel and clean constant-envelope waveform construction, **not** a V43 re-evaluation, calibration, train, or cohort. The goal is to exhibit jointly true clock ambiguity and readable late identity, and a stronger scoped clock-indexed content query whose canonical hard commitment loses information.

## Domain and encoding

Fixed m=24 samples per supercell, L=32 cells for the task-sized example, main duration 768. BPSK message phases b_j in {0,12} within phase lattice Z24, iid fair. An optional QPSK alphabet {0,6,12,18} changes no reasoning. Active sample phase within each nominal symbol is b_j+q[k], with q[k]=[1,0,-1,0][k%4] (15-degree harmless constant-envelope phase dither), reset at each symbol's origin k=0. For clock P=8 or 12, repeat the cell message 3 or 2 nominal symbols. At a common onset both render q[t%4]+b_[t//24]. Equiprobable P8/P12 independent of iid supercell messages. Every captured trace has its own independent uniform common phase g and optional independent phase slope f in Z24; add g+f*t. Another admissible clock P=6 comparator may use ANY integer clock phase modulo 6, arbitrary per-symbol phase in Z24 and any slope. Its clean model must use the same within-symbol dither law (not arbitrary per-sample pulse). No oracle clock, source label or candidate order is input to the main readouts.

Noise support: independently per supercell and observation, at most one arbitrary nonzero phase substitution, preserving exact unit magnitude; e.g. 1/2 no substitution, otherwise uniform one location and one nonzero increment. Proof for all bounded errors, not an independent-sample AWGN performance claim. Main and reference errors, slopes and common phases are independent conditional on contents/physical clock. The late marker is a known-format first cell, physically clocked at P: +,-,+ over 8-sample segments, or +,- over 12-sample segments. It is the same regardless of identity outcome. No sequence ID, period tag, answer, or true location is supplied. Marker/payload use fixed lane and length across labels.

## Two queries, not conflated

1. Direct supercell-waveform identity, modulo common phase. On late positive use same latent cells; on one-supercell negative change one BPSK coordinate by 12 (or QPSK coordinate by fixed nonzero alphabet increment). Joint main/reference evidence must distinguish all such alternatives even when clock posterior is exactly tied. Reference clock pilot separately shows that real clock is observable when one gives the experiment a label-independent phase witness; pilot is not required for direct identity. Alternately, all allowed unequal normalized codewords are negatives.

2. Clock-indexed content. Seven zero-based nominal symbol indices
   42,45,48,51,54,57,60. The meaning of the query is the symbol sequence
   at those same indices at the actual transmitter clock, relative to cell 0.
   Clock 8 produces supercell indices 14..20; clock 12 produces indices
   21,22,24,25,27,28,30: disjoint independent binary keys even conditioning
   on common-phase anchor. Late capture observes its clock pilot plus a
   relative-phase anchor and seven content cells. It uses the same
   length/format for truth, one-symbol edit and any unequal-key negative.
   True contains exactly the clock-indexed key; difficult negative
   flips one of its symbols. Clock P in the marker is the same under
   both labels, not a route to the label. Different clock interpretations
   of the same main record have different relevant content.

An exact decoder estimates the slope and per-cell common-phase-relative
symbols from received phases; pilot detection uses phases, not envelope
or candidate order. Bounds and exhaustive finite tests: compute exact
minimum per-cell Hamming distance to period-6 under every phase/slope
pair with arbitrary per-symbol phase; marker distance modulo global
phase; prove correction radii using bounded errors. Verify full
clean/vs-one-hard-edit signs on QPSK test, permutations, representative
deterministic substitutions at 768 samples, and exact tiny projected
Bayes risk using complete enumeration rather than Monte Carlo.
Separately show a compactness necessity only for zero-error
all-unequal negatives of the projected query and a transparent
canonical fixed-tie clock commitment retaining one component.
No claim all possible hard representations fail or that a posterior
mixture is universally necessary. Do not compare this directly to V43
held roots or assume existing V39 objective encodes this source law.
