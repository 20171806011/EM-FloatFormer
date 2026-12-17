# Four-query rigidity: actual cache failure and two repairs

Baseline: [5396999567076eea25ea9a7e5d99c20fbb5f5cf9](https://github.com/20171806011/EM-FloatFormer/commit/5396999567076eea25ea9a7e5d99c20fbb5f5cf9).
New isolated branch: `research/phase2-four-query-rigidity`.
The prior A2 audit, 7/8 lower bound and finite-query constructions are inherited.
This is a staged research record, not a paper or an end-to-end formalization.

## Now known, excluded explanation, next question

[Paired-state proof](PAIRED_STATE_PROOF.md): the actual old tau=1/2 cache
has fourth-query risk >=c sigma^2 for every measurable one-read reader and
every message-dependent action. At sigma=sqrt(r), risk/r^2>=c/r diverges.
The map preserves the entire cache and a uniformly positive amount of the
compact source; it works after fixing any independent seeds. This rules
out repairing that cache solely with a different action, nonlinear reader,
shared weight block or more computation. It does not prove that every
four-query encoder needs coefficient 1.

[Repairs and budgets](REPAIR_AND_BUDGETS.md) gives two explicit alternatives:

| Cache / extra state information | Fresh reads | Guarantee for all real t in [0,1] |
|---|---:|---|
| Original cache, any shared operator | 1 | Fourth-query risk >=c sigma^2; fails the target asymptotically |
| Original cache plus refined-anchor label | 1 | Risk <=5r^2/16; extra label coefficient 1/8, total coding coefficient 1 |
| Exactly the original cache | 2 independent, preselected | Risk <=9r^2/16; original coding coefficient 7/8 |

The second row is a sufficient additional-bit cost, not a minimality
claim. The third row explicitly changes the observation budget and does
not improve the inherited optimized two-read coefficient 3/4. Any
sample-dependent local weights count as additional state bits; a shared
operator does not. No neural patch or new real-recording run is claimed.

[Next step](NEXT_STEP.md): quantify the minimum appended information
needed to repair this fixed cache with one read. A sublogarithmic repair
would refute the deliberately unproved four-question coefficient-1
conjecture. A lower bound for this cache's repairs would still not be an
all-code lower bound. The unrestricted continuum interval remains [7/8,1].

## Actual evidence and reproduction

[Verification](VERIFICATION.md) separates 22 compiled new Lean kernels
from the written change-of-variables, probability and coding assemblies.
Full successful/failed logs, all axiom lists, hashes and high-precision
construction evidence are retained. The first milestone was published as
[3d775e7](https://github.com/20171806011/EM-FloatFormer/commit/3d775e7de571a5d8022b62928a6dbf08b4e2edac)
before changing the cache or reading budget. [Publication](PUBLICATION.md).

With Lean 4.24.0 and Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```bash
bash research/four_query_rigidity/check.sh /path/to/pinned/mathlib4
python3 -B research/four_query_rigidity/check_pairs.py
python3 -B research/four_query_rigidity/check_repairs.py
(cd research/four_query_rigidity && sha256sum -c SHA256SUMS)
```

Python checks use only the standard library and Decimal at 100 digits;
finite numerical checks are not optimality proofs. The source/model
references are inherited from [one_read_continuum](../one_read_continuum/README.md)
and the [long-term plan](../../docs/LONG_TERM_RESEARCH_PLAN.md).
