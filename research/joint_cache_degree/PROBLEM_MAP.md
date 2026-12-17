# What must be stored, observed, or computed

The NEW result is the arbitrary-encoder raw-polynomial degree law in
UNIVERSAL_DEGREE.md. The conditional-variance decompositions and binary
mechanism examples referenced below are inherited from
[the previous problem map](../polynomial_address_degree/PROBLEM_MAP.md)
and [POSTERIOR_AND_LIMITS.md](../sensor_bin_certificates/POSTERIOR_AND_LIMITS.md),
not newly proved examples.

For the same original one-read model, leading cache coefficient beta and
raw-polynomial degree exponent gamma have the following frontier.

| Cache coefficient beta | Smallest achievable leading degree exponent gamma | Interpretation |
|---|---|---|
| 7/8 | 1/4 | The most economical known three-query cache needs polynomial degree growing at this power, even after joint redesign |
| 15/16 | 1/8 | Extra counted cache can shorten the required polynomial representation |
| 1 | 0 | Direct target storage supports constant answers |
| Any beta between 7/8 and 1 | 2(1-beta) | The redesigned upper family and new arbitrary-encoder converse match in leading powers |

The lower bound already uses only endpoint queries; the upper is for
{0,1/2,1}. This is a theorem about a specified algebraic readout class
under complete Gaussian risk. It is not a lower bound on neural width,
arithmetic gates, running time, coefficient bits or general nonlinear
computation. The unrestricted continuum-query memory coefficient remains
unsettled by this result.

| Failure | What is missing | What could change it | Scope here |
|---|---|---|---|
| State ambiguity under the available experiment | Target information even with the correct mechanism | A different counted cache or an informative independent observation | More arithmetic on exactly the same information cannot remove the corresponding posterior variance |
| Reader restriction | An operation capable of using available information accurately | A more suitable reader or, within raw polynomials, enough degree | NEW: joint redesign still needs gamma>=1/4 at beta=7/8; the successful upper has the same leading exponent |
| Probe ambiguity about the mechanism | Evidence selecting the correct task-relevant modification | A probe whose laws differ between the competing mechanisms | Inherited indistinguishable-feedback examples remain applicable; this stage does not identify a weight update from ambiguous feedback |

The word 'available' does not mean the cache has zero posterior variance.
The upper establishes sufficient accuracy at scale epsilon for a specified
reader, and the converse establishes an additional degree requirement.
Actions also affect the available information; both our upper and lower
respect the one action selected per complete message and query.

## Three storage accounts

1. Persistent sample record: the counted finite message. Any stored
   sample-dependent weight block belongs here, even if called a patch.
2. Global operator: an explicitly specified algorithm and constants shared
   across samples. It cannot recover information absent from message and
   observation by being given an unrecorded source-dependent parameter.
3. Pre-read/evaluation workspace: coefficients generated deterministically
   from the message, query and global algorithm. They carry no new source
   information, but their physical bits, arithmetic precision and runtime
   must still be reported when studying implementation cost. Keeping them
   persistently changes the storage accounting.

The new law rules out the old optimistic degree-1/8 redesign conjecture.
It leaves open whether the optimal polynomial can be represented and
executed with modest coefficient precision. NEXT_TASK.md turns that
question into a falsifiable test. No missing raw Antigravity receipts are
filled by this abstract theorem; historical learned-host recordings are
not rerun or extrapolated into an unseen-task transfer guarantee.
