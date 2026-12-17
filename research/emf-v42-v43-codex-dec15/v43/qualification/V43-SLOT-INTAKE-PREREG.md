# V43 two independent weak-clock I/Q qualification campaigns

Execution scope: single CPU, 150 seconds hard limit, no data/model download,
GPU, host, MIX/SLOT inference, fit, training or export. The exact two recipes
instantiate V43-CANDIDATE-SLOT-COLD-LOCK; no iterative sweep.

## Signal laws and custody

There are exactly 192 PCG64 mother roots in each of two disjoint private
salt namespaces. A purpose-separated seed includes the campaign name,
root ordinal, stream name and private seed. Lock commits both secret
salts, this document, implementation, original fixed V39 files and three
legacy digest-only ledgers before generating any recorded signals. Never
release salts. No old payload or recorded observation is replayed.
The old V43 shared-grid payload has 30 logical epochs, old orthogonal
payloads have 77/64 symbols; this pair of campaigns has exactly 28 payload
epochs. In addition, the new latent fingerprints use the same rotation-
canonical alphabet as V39/V42 and are compared with all prior pinned
code fingerprints and with one another. Scan exact new I/Q digests against
old V42 train/held waveform and late-capture digests and against each
other. Nothing reconstructs old V43 raw digests, which were not retained.
Any repeated latent ID invalidates all involved roots and matched donor
branches without redraw; real reused raw digest fails closed.

Each main is 8192 complex samples. Two burst starts are independently
uniform integers in [1408,3072) and [4736,6528), with 768 samples/burst.
Each burst contains 32 blocks of 24 samples (the common lattice for
possible 8- and 12-sample periods). Twenty-eight non-pilot epochs carry
independent balanced sign bits, same BPSK sign alphabet. A pilot pair
is the existing V43 fixed pilot shape repeated with opposite sign: on its
first 24-sample epoch, samples 0–7 are +1, 8–11 are exp(i*pi*phase),
12–23 are -1, and in its second 24-sample epoch all flip sign.
Phase assignments (.55,.65) to first/second pair are exactly balanced
through a fixed independent permutation of 96 root pairs. Neither
phase assignment nor the donor grouping is selected using outcomes.

- Boundary-pair family: tag epochs [0,1] and [30,31], no resampling.
- Fractional-family: tag epochs [1,2] and [28,29], v[n]=(1-d)s[n]+d*s[n-1],
  with s[-1]=0. Delta .25/.55 and phase orientation crossed with equal
  counts (48 roots per panel). Both families exactly whole-packet clean
  RMS normalized.

Main uses one uniform carrier phase independent of both messages and
recording locations. Background and each main burst have independent
circular complex Gaussian noise with total covariance sigma^2, sigma=.45.
Every late reference uses an independent carrier phase and independent
complex noise at the same sigma, and its observed whole-record mean
power is normalized to one. All 768-sample reference captures use the
same pilot path, phase orientation and delta as the main, independently
of their semantic relation. The acquisition-side whole-record power
matching tolerance is 1e-6. No condition/role is supplied to the blind
clock. Each mother has four independently captured late objects:
true-0, true-1, one independently selected logical-epoch edit of target
#(m mod 2), and an unrelated message taken from another actual root m xor 1
(the same apparatus panel) in a fresh late capture. No raw bytes are
reused. One donor message may deliberately correspond to another root's
truth; this is not an independent new payload nor additional mother.
The four branches have randomized role order from a separate RNG and an
unchanged same main/compact evidence object and identical fixed shape.
No reference is shown to another branch.

## Frozen eligibility and independent readers

Use the original V39 clock preprocessor with no calibration, unmodified
weights and candidates, and exact 14,024-byte decode. Group posterior
by period. A root has registered clock ambiguity if at least one event
has maximum grouped posterior <= .90 and its two leading distinct
period groups are exactly {8,12}. Count every other pair (including
8/4 harmonics) and single-period two-code split separately. The compact
grouped scoreboard is computed before any raw reader and cannot see
truth, membership, event location, branches, or which seeds are good.

Reuse the original independent sliding full-window energy to find two
nonoverlapping raw windows, and the established carrier-de-rotation,
logical clock summation, exact sign word up to global polarity, unique
matching among the two slots, and 128-wide interval path. The only
adaptation is to extract the 28 fixed payload epochs around the known
two pilot pairs. Reader knows apparatus clock, mask and calibrated
carrier, never actual location, target slot, labels, ID or bits. Raw
qualification requires all four branches simultaneously: both true
windows localized with overlap >=96, and both negatives strictly R.
Ambiguous U is failure, not rejection. No output of a model or MIX/SLOT
readout participates. Report all mother, branch, failure and per-panel
denominators as well as independent partial/no-read counts. Before
opening any future comparative trial, the same individual mechanism
must have at least 16 raw-readable direct 8/12 roots of 192. Do not
append seeds, retune values, soften a gate, or compare representations
even if here one reaches 16; send intake result for independent review.

### Previsible amplitude-only threat

Fractional interpolation does not prevent a time-local power shortcut.
For each neighboring BPSK epoch boundary the noiseless interior first
sample amplitude is 1 if signs agree and |1-2d| if they flip, before the
common normalization. Thus the clean detailed magnitude profile can
encode sign transitions; equal record RMS by itself does not make
evidence phase-essential. Record clean magnitude-profile separability
(no data provided to readers) and an independent amplitude-only finite
noise control: same blind sliding energy windows; at adjacent payload
epoch boundaries threshold normalized sample power at
(1+(1-2d)^2)/2 + sigma^2, then compare exact binary transition strings
across both slots. This fixed unfit method is a diagnostic only; its
failure cannot prove that all power-based readers fail. Boundary family
has constant clean magnitude by design. No alteration of study recipes
in reaction to either outcome.
