# When a previous reading can replace a simultaneous reference

The [resetting common-zero model](https://github.com/20171806011/EM-FloatFormer/commit/9179c0e3cc79fad33d9f02840a95f319039b8c3d) has no adaptive pilot-energy savings below six equal-gain registered channels (under its stated error conditions). That dimension threshold depends on the reset assumption. If the same zero persists across the experiment, **two** registered channels already admit a strict adaptive gain, even with only a scalar meter in each shot. A bounded amount of drift preserves the scalar gain.

| Readout and zero model | Fixed pilot-energy infimum | Adaptivity |
|---|---:|---|
| Full two-channel readout, one unknown constant offset | 4η/κ | At most 3.5η/κ; matching lower in the equal-amplitude rank-first subclass |
| Scalar readout, one bit, adjacent drift ≤D | (2η+D)/κ | Same exact infimum |
| Scalar readout, n bits, adjacent drift ≤D | (2η+D)Σ 1/κᵢ | Fixed schedule attains infimum with one initial dark shot and n active shots |
| Scalar readout, two equal-gain bits, adjacent drift D<η | (4η+2D)/κ | At most (3.5η+2.5D)/κ, strictly smaller |

A *dark* read has zero pilot energy, not zero elapsed time or receiver cost. All energies refer only to pilot excitation; errors are worst-case bounded separately on each read, not stochastic. The positive scalar drift result uses one dark reading, then one positive probe per bit, and reverses one sign only if the two remaining candidate explanations disagree. It compares the reversed probe against the actual earlier reading of that same bit, not a modeled or simulated replacement. The larger first pilot compensates for the fact that a reversal of the first bit occurs one slot later than a reversal of the second bit.

## Verification

- [Constant-offset full-channel proof](constant/README.md) gives the fixed lower and adaptive construction, with exact formal scope marked separately.
- [Scalar drift proof](scalar/README.md) gives the pairwise interval/Lipschitz criterion, exact fixed schedules and one-bit adaptive bound, and the two-bit construction.
- `python3 verify_temporal.py | diff - temporal.tsv` independently replays the two-bit scalar protocol at six drift values, including D/η=.99, using exact integer arithmetic and recorded legal ambiguity. This is a finite check, not a hardware measurement or an exact general adaptive optimum.
- See the local reproduction commands and Lean axiom logs. None of these results is a measurement of receiver electronics or wall-plug energy.
