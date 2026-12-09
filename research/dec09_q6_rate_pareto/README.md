# Q6: One short pulse, two late questions, one shared memory

A receiver finishes a seven-sample record before it learns whether it must
report **pulse amplitude** or **arrival time**. On a six-state physical toy
source, the exact zero-failure budget is **2 shared bits vs 3 bits split
between private task fields** (arrival tolerance one bin). If both task
failure rates may be at most 1/6, the exact budgets are **1 vs 2 bits**.
The target tasks are not copies: both amplitudes occur at arrival bin 1,
and each amplitude occurs at three different arrival bins.

## Record, budgets, and losses

There is exactly one pulse, X[n]=A if n=J and zero otherwise, for n=0,…,6.
The six equally likely (A,J) are L@0, L@1, L@6, H@1, H@3, H@4 with
L=1 and H=3 in calibrated amplitude units. The source can be read
sequentially. The only retained source-dependent information is one message;
after the record there is no raw lookback and no new read. Late decoders are
allowed different readouts of the shared message.

The amplitude failure event is absolute amplitude error > e_A, where
0≤e_A<1. The two acceptable amplitude intervals are disjoint; one may
replace the estimate by an L/H decision without increasing failure.
Arrival failure means |estimated J−J|>r for the chosen timing radius.
For integer r≥0 and integer J, real estimates cannot cover more source
points than integer centers in 0,…,6: the feasible intersection for
any covered set has integer endpoints and can be clipped to this range.
Thus the main r=1 case is not sensitive to choosing discrete decoder outputs.

The risk vector (R_A,R_J) averages each loss over the uniform six-state
source and any randomization. We report both components, their unweighted
mean and their maximum **over tasks** when relevant; this maximum is not
a worst-source-record risk. Zero risk here is simultaneously zero on
every record. A cache with C labels uses peak fixed payload
ceil(log2 C); unused binary strings need not be populated. A split budget
stores two fixed-width fields; each task sees only its field. The encoder
of each field may inspect the entire original waveform. An uncharged
source-dependent allocation header or the other task's field would be
shared information and is not part of that baseline.

## Exact joint Pareto frontier at r=1

Each entry below is (#amplitude failures, #timing failures) out of six with
deterministic encoding and decoding. A row lists all nondominated points.

| Available cache labels | Deterministic frontier | Randomized frontier (risks multiplied by 6) |
|---|---|---|
| 1 | (3,3) | (3,3) |
| 2 | (0,2), (1,1) | (p,2−p), 0≤p≤1 |
| 3 | (0,1), (1,0) | (p,1−p), 0≤p≤1 |
| 4 or more | (0,0) | (0,0) |

**Lower bounds.** One label makes amplitude a balanced guess and any
three-bin arrival interval covers at most three source atoms. With two
labels at least one of the records L@0, H@3, L@6 is missed on timing:
they are pairwise too far apart for one center. If there is no amplitude
error, the two message cells must be precisely the L/H classes; each
contains a pair of times more than two apart, so at least two timing
failures. Otherwise there is at least one amplitude failure, giving at
least two combined task failures in either case. With three labels
L@0, L@6, H@1, H@4 require four distinct labels for zero combined
failures: cross-class pairs conflict on amplitude, and both within-class
pairs on timing. Thus at least one combined failure remains. Raw counts
are integers in the deterministic case.

**Witnesses.** With two labels, use readouts (L,1),(H,3). Put all L at
the first, H@3/H@4 at the second, and send H@1 to the second for (0,2)
or first for (1,1). With three labels add (L,6) and move L@6 there,
giving respectively (0,1) or (1,0). A fourth label (H,1) gives (0,0).
All readouts refer to the same payload and are fixed before scoring.

**Exact randomization.** An RNG independent of the physical record
makes any randomized protocol a probability mixture of deterministic
protocols: fix its seeds, including all decoder decisions for all messages
and both hypothetical tasks. All preceding affine score lower bounds
survive expectation. For each of the two nontrivial rows, the same
fixed readout realizes the entire line merely by routing H@1 to its
non-amplitude-preserving label with probability p. The sensor needs
no shared seed with the decoder, no retry and no extra retained bit.
In particular three labels give optimal maximum task risk 1/12
with a coin, versus 1/6 deterministically. With two labels the mean
across the two tasks is as low as 1/6 for both endpoints, but their
maximum risks are 1/3 versus 1/6. A scalar average silently calls both
equally good, even though only the balanced one meets two separate 1/6
requirements.

## Exact private-field comparison and tolerance changes

The first field needs 2 labels for zero amplitude failures. Three labels
are necessary and sufficient for zero timing failures at r=1. With no
bits the relevant error counts are 3 for each query; with one timing bit
the minimum is 1. The corresponding deterministic split Pareto frontiers
at total budgets 0,1,2,3 bits are respectively
{(3,3)}, {(0,3),(3,1)}, {(0,1),(3,0)}, and {(0,0)}.
Even if a public independent coin can reallocate the one bit between
the private fields on each record, the minimum maximum task risk is
3/10: with fraction p sent to timing, the lower counts are (3p,3−2p),
equal at p=3/5. The one-bit sharing gain thus does not depend on denying
the split strategy independent randomization.

For arbitrary nonnegative integer timing radius r, let m_L and m_H be
the minimum numbers of radius-r intervals covering the respective
arrival sets, and m_all the cover number of their union. Exact amplitude
forces disjoint label sets, so the exact shared zero-error label count is
m_L+m_H (a cover assigns every point to a covering interval). Private
fields need exactly 1+ceil(log2 m_all) bits. Each cover number is certified
by starting a length-2r interval at the leftmost still-uncovered point:
any interval covering that point can shift its left edge there without
losing an uncovered point. Iterating proves the algorithm minimal.

| Timing radius (bins) | (m_L,m_H,m_all) | Shared labels | Shared bits | Split bits |
|---|---:|---:|---:|---:|
| 0 | (3,3,5) | 6 | 3 | 4 |
| 1 | (2,2,3) | 4 | 2 | 3 |
| 2 | (2,1,2) | 3 | 2 | 2 |
| ≥3 | (1,1,1) | 2 | 1 | 1 |

For e_A≥1 the midpoint amplitude estimate 2 is always legal, so both
systems reduce to ordinary arrival covering with ceil(log2 m_all) bits.
These are worst-case peak payload budgets, not entropy or compressed
length averages.

## Peak streaming occupancy and benchmark use

Clock position 0,…,6 is prescribed acquisition side information, not
part of the payload. Initialize a valid label (e.g. zero); at the one
pulse overwrite it with the state-dependent label, optionally sampling
the single routing coin then, and never overwrite on zero samples.
Before the pulse, the initial and a possible final label can alias
because the query is not asked early and a pulse is promised. Hence the
constructions need exactly the advertised peak persistent payload, not
an extra “not yet seen” flag. If there is no external acquisition clock,
a simple implementation instead stores a three-bit sample-position
counter; we do not claim this is a minimal counter budget. Sample input,
clock, and fixed decoder/encoder tables are common resources and not
secret or data-dependent memory.

The benchmark lesson is to compare a shared codec against *optimal*
task-private fields at the same peak budget, with predeclared per-task
tolerances and risks. A difference of zero vs one bin changes the
experimental rate curve; performance at an aggregate average does not
identify the safe deployment point. This is an exact synthetic result
with a single calibrated unobstructed pulse, not evidence on noisy RF,
variable pulse count, arbitrary real receive windows, or a language host.

## Reproduction

```bash
python3 -B verify.py | cmp - exact-check.txt
lean --version   # verified with Lean 4.19.0, release
lean --trust=0 -DwarningAsError=true RatePareto.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

The Python oracle extracts amplitudes and arrival locations from actual
integer pulse arrays, independently enumerates all 203 unlabeled
partitions, exhausts arrival interval centers, replays streaming
state witnesses, and checks 202 stochastic routing probabilities using
exact fractions. The Lean kernel verifies ten declarations including
the two lower tables over all 64 and 729 labeled encoders, concrete
semantics and optimum witnesses, and the two fixed-head routing
endpoints. Convexification, arbitrary tolerance-cover identity, and
general sizing/streaming arguments are written proofs, not end-to-end
Lean formalizations. No paid computation, model calls or new recordings.
