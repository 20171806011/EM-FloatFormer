# Liouville queries: the tail becomes an address base

Fixed baseline: `71fca9910c2b3f2a334958a638591d076bc7ae4e`.
Independent branch: `research/phase2-liouville-clusters`.

**New fact.** For alpha=sum_{k>=1}10^(-k!) and queries
`{0,1/2,1,alpha}`, the original one-read model has optimal leading cache
coefficient **7/8**. This is a written operational theorem backed by actual
Lean checks of its new arithmetic, projection and rate kernels, plus the
inherited endpoint lower bound. It is not an end-to-end formal coding theorem.

**Excluded explanation.** Exceptionally close rational relations do not
necessarily destroy storage savings. Fix a rational truncation once and use
the EXACT tail beta=alpha-p/q as the digit base. The address length grows
with precision; multiplication by the actual query is a rational combination
plus one digit shift. No tail is silently dropped when precision enters a
later transition region. A strong arbitrary-height Mahler measure is not
necessary for this query.

**Next question.** Uniformity across ALL real queries is still different.
We prove a clean failure of the shared Cartesian pattern's uniform gap
criterion, not a risk lower bound. The next task must respect actual
positive-mass message cells, rather than promote two candidate points into
a universal converse. [NEXT_TASK.md](NEXT_TASK.md) states the falsifier.

## What was established

For every FIXED truncation j>=2, all sufficiently small precisions admit

    limsup b/log2(1/epsilon) <= 9/8 - gamma_j/4
                           <= 7/8 + 1/(2(j+1)),

where gamma_j is the dimension of an explicitly specified bounded-digit
pattern. Only AFTER each all-scale limsup do we let j grow. This gives7/8,
matching the inherited endpoint converse. There is no chosen precision
subsequence, no assumed uniform starting scale in j, and no claimed
O(log log) remainder at the limiting7/8 coefficient.

The concrete first witness j=3 uses p/q=110001/10^6, N=10^16 digits and
10^-24<=beta<2*10^-24. Its dimension is at least2/3, so its coefficient is
at most **23/24<1**. The actual infinite-series constants and this inequality
are checked in Lean, not merely inferred from decimal approximations.

- [PROOF.md](PROOF.md): full model, transition regions, all cache counts,
  variable-length construction, nonlinear reader, risk and quantifiers.
- [VERIFICATION.md](VERIFICATION.md): exact formal coverage, full logs,
  version pins, finite diagnostics and unformalized operational steps.
- [UNIFORMITY.md](UNIFORMITY.md): why the sufficient projection guard cannot
  simply be made uniform over the whole real interval; precise limitations.
- [SOURCES.md](SOURCES.md): Mathlib and repository inheritance.

## Actual entry points

From the repository root on the retained cloud machine:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/liouville_clusters/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4
python3 research/liouville_clusters/check_codec.py
```

Lean4.24.0 and Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7 are pinned.
There are51 new theorem declarations and21 inherited declarations; all72
complete axiom outputs use only propext, Classical.choice and Quot.sound.
The checker copies sources to a temporary build root, checks every theorem's
complete axiom output, and fails on errors or sorryAx. It does not change
tracked Mathlib sources or previous research files.

The fixture runs the exact-state cache, actual late query, one chosen a=t,
one noisy Y, and a reader receiving only(message,t,Y). At r=10^-400,
10^-800,10^-1200, the same j=3 uses lengths1,6,10 and passes540 cases,
including boundaries and |Z|=U. It also verifies every recovered integer
digit. Exact rational intervals classify later truncations into merge,
transition and above-sigma regimes. These are mechanism diagnostics.
The fixture uses the full translation rectangle, not the astronomically
large optimal greedy-cover table. Its measured label count is NOT claimed
to attain the rate theorem. Optimal-cover existence is a separate proof.

A separate exact-integer certificate evaluates the finite greedy-cover
bound without expanding the table. At epsilon=10^-2400 it gives **7938 bits**,
with `2^7938 < 10^2400`. This is a finite existence bound from the written
protocol and cover theorem, not the actual full-rectangle fixture's cost,
not a fitted slope, and not an end-to-end Lean instance.
