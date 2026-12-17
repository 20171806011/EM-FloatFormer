# Which phase information survives a sampling-time mismatch?

In the prior [DICHASUS revisit test](../dec06_geo_phase_revisit/README.md),
array-relative phase helped on measured CSI. But that score still
combines different frequencies coherently. On the *same* 119 labeled
cross-traverse triplets, a new score that only combines antennas
coherently **within each tone** gives up two correct orderings on
unaltered inputs, yet loses none under the tested phase-ramp controls.

| Score | Original CSI | On-grid timing ramp | Off-grid timing ramp | Arbitrary per-tone phases |
|---|---:|---:|---:|---:|
| One common phase per array | 101 | 72 | 75 | 84 |
| Best of 64 timing shifts per array | 99 | 99 | 98 | 98 |
| Antenna-relative phase within each tone | 99 | 99 | 99 | 99 |
| Amplitudes only | 83 | 83 | 83 | 83 |

All entries are counts out of 119, with zero ties at the declared
tolerance. The last three columns are artificial modifications of
the same measured channel coefficients, not new RF recordings.
Notably, the best-grid score retaining 98 correct orderings in the
per-tone stress arm **does not** mean it is invariant; only its two
counts happen to be close. Its mathematics guarantees invariance
only to an on-grid delay plus common phase. For a physical description
of why a sampling-time mismatch appears as a subcarrier phase slope,
see the [DICHASUS calibration tutorial](https://dichasus.github.io/tutorials/tutorial/calibration/).

## Four scores and a two-tone counterexample

For array-normalized vectors X and Y, form
c_k = Σ_a conj(X_ak)Y_ak, summing antennas at a single tone k.
The four scores before averaging over arrays are

1. |Σ_k c_k|;
2. max over 64 bins of the magnitude of the unnormalized FFT of c;
3. Σ_k |c_k|;
4. Σ_(a,k) |X_ak||Y_ak|.

For any pair, these scores are nondecreasing by the triangle inequality
and inclusion of the zero-frequency FFT bin. This says nothing about the
order of *accuracy*. Under an independent complex unit factor per tone
and record, each c_k is multiplied by a unit factor, so score 3 is
unchanged. A phase constant plus an integer-bin phase ramp rotates and
cyclically permutes the FFT, leaving score 2 invariant. A fractional-bin
ramp need not permute those sampled bins. Both invariances require that the
error at a tone be common to antennas in that array.

For a concrete reversal, take a two-tone, two-antenna anchor with all
entries +1. Let the near candidate have identical antennas per tone, +1
on the first tone and −1 on the second. Let the far candidate agree on
the first tone but have antennas +1 and −1 on the second. After
normalizing, their coherent scores are 0 and 1/2, tonewise scores 1 and
1/2, and amplitude scores both 1. Thus a feature removed by per-tone
invariance can be exactly the nuisance that spoils the ordering.
Ramp.lean verifies the corresponding integer numerator reversal and
the two-tone sign invariances, not a continuous Fourier theorem.

## Reproduction and limits

Use the [DaRUS laboratory archive](https://doi.org/10.18419/darus-2218)
and the prior experiment's input byte hashes. Run
`LEAN=/path/to/lean ./verify.sh /path/to/inputs` after preparing those
inputs with the prior fetch script. Protocol.md fixed the perturbations
before running the score. Replaying with Python 3.12.16/NumPy 2.3.5
recovers the prior original-score endpoints (101 and 83), all synthetic
arms, and per-source-run tables. Invariance checks compare every
affected similarity value; the worst observed difference for the
guaranteed-invariant arms was 2.23e−16. The Lean file was run on 4.19.0
with `--trust=0 -DwarningAsError=true`; axiom output is included.

This is a sensitivity experiment with reused lab data, not validation
of the bridge coding theorem, a new site, or a fit to an observed clock
mismatch. Neither the per-tone score nor the FFT alignment corrects
arbitrary per-antenna phase errors, non-common noise or inter-carrier
interference. The FFT arm uses the 64 sampled tones, not continuous
delay optimization. No timing, energy, or statistical-significance
claim is made.
