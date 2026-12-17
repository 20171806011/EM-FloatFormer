# The transcendental four-query checkpoint

Fixed parent: `c5c94e8264a34f6fa885c315123a34efd2ef3df3`.
Independent branch: `research/phase2-transcendental-query`.
All new files are confined to this directory. No earlier research is rewritten.

**What is newly known?** For the original one-read experiment at
sigma=sqrt(r), epsilon=r^2, the fixed query set `{0,1/2,1,e-2}` has optimal
leading cache coefficient **7/8**. This is a written operational theorem,
using an independently checked primary transcendence theorem and the
inherited endpoint lower bound. The new finite-cover and decoding kernels
were actually run in Lean; the full coding theorem is not end-to-end formalized.

**Which plausible explanation is excluded?** Transcendence alone does not
force coefficient1. The cache can identify one of many translated address
patterns, leaving the single future observation to identify an answer
cluster. Exact collisions inside a cluster are useful and need not be resolved.
This also explains why failed rational-modular codes did not prove a general
lower bound. We prove coefficient1 only for that explicitly defined family.

**What should be reconsidered next?** Whether every fixed finite REAL query
set has coefficient7/8. The present proof also handles any fixed finite set
in Q(e), but does not establish the needed quantitative separation for
arbitrary real queries. The all-scale versus subsequence distinction remains
central for that broader question.

## Results and their boundaries

| Result | Status and scope |
|---|---|
| Fixed d>=2,eta>0 translated polynomial code | Written bound `limsup b/log2(1/epsilon) <= 7/8+(1+eta)/(4(d+1+eta))`; d=2,eta=1/2 gives55/56<1 |
| Optimal coefficient7/8 for `{0,1/2,1,e-2}` | Take each ALL-SCALE limsup first, then d->infinity; combine inherited endpoint converse; no uniform degree threshold claimed |
| Any fixed finite subset of Q(e) | Same written upper coefficient; matching only when endpoints are included |
| Rational-modular family, arbitrary varying denominators/actions/readers/refinements | New written matching coefficient1, with continuous-source fiber and Gaussian kernels checked |
| One dense constant-distortion Cartesian address set | External sumset theorem plus checked finite reduction obstructs this specific design; no universal converse |
| Raw normalized polynomial boxes with separate offset fields/global guard | Scoped budget obstruction; repaired by a counted list of translations |
| Arbitrary fixed finite real queries | Open; bold conjecture and stop conditions in NEXT_TASK.md |

No O(log log) remainder is asserted at the limiting7/8 coefficient. For
each FIXED d,eta only, the displayed larger coefficient has a logarithmic
logarithmic remainder. Constants and starting precision can be enormous.
The construction optimizes stored sample bits, not practical runtime.

## Read and reproduce

- [TRANSLATED_PATTERN_PROOF.md](TRANSLATED_PATTERN_PROOF.md): model, primary
  arithmetic input, nonwrapping cover, three-colour blocks, full one-read
  risk and order of limits.
- [VERIFICATION.md](VERIFICATION.md): exact formal coverage, complete logs,
  failed attempts, remaining written steps and version pins.
- [SOURCES.md](SOURCES.md): primary-source locations and inherited results.
- [RATIONAL_BARRIER.md](RATIONAL_BARRIER.md), [APPROXIMATION_AUDIT.md](APPROXIMATION_AUDIT.md),
  [NONFIELD_ADDRESSES.md](NONFIELD_ADDRESSES.md): separate routes and precise limitations.
- [NEXT_TASK.md](NEXT_TASK.md): one concrete falsifiable next lemma.

From the repository root, with the pinned Lean and Mathlib installed:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/transcendental_query/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4
python3 research/transcendental_query/make_certificates.py --check
python3 research/transcendental_query/check_translated_codec.py
python3 research/transcendental_query/check_rational_codec.py
```

The successful build log and JSON outputs are retained in `evidence/`.
There are66 theorem declarations in this directory and14 inherited ones;
all80 printed axiom lists contain only propext, Classical.choice and Quot.sound.
`check.sh` uses an isolated temporary build directory and exits nonzero on
compiler errors OR `sorryAx`; generated certificates must match source.
Lean4.24.0 and Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7 are pinned.
The checker does not modify tracked Mathlib sources; it may populate compiled dependency caches.

The translated-code fixture executes the real user-facing mathematical
entry: cache from a continuous source, reveal actual query, choose a=t,
read once, decode using only message/query/read. It uses a fixed N=2 lazy
cover to exercise that interface, not the huge asymptotically optimal
cover. Separately, an exhaustive finite greedy cover checks all1225 grid
points and all16 incidences per point. Neither numerical fixture is used
to infer a limit or replace the continuous-source proof.
