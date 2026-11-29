# Verification ledger and reproducibility boundary

The final successful log, complete axiom output and machine-readable manifest
are in `evidence/`. Failed logs are retained separately and are NOT proof
evidence. Only a zero-exit build without error or sorryAx counts as checked.

## Environment and actual commands

Baseline:71fca9910c2b3f2a334958a638591d076bc7ae4e.
Worktree:/workspace/scratch/942faac06ec6/em-floatformer-liouville.
Lean4.24.0, commit797c613eb9b6d4ec95db23e3e00af9ac6657f24b.
Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
Python3.12.14; standard library only.
The full Mathlib dependency manifest is printed in the build log.

From the worktree root:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/liouville_clusters/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4 > research/liouville_clusters/evidence/lean-final.log 2>&1
python3 research/liouville_clusters/check_codec.py > research/liouville_clusters/evidence/codec.json
```

`check.sh` verifies the Mathlib commit, prepares an isolated temporary module
root, populates dependency caches if needed, recompiles inherited
TranslationCover.lean and the new files, and prints every theorem's axioms
and produced olean hashes. It fails on ANY compiler error or sorryAx.

Successful final build: exit0,51 new declarations plus21 inherited,72
complete printed axiom lists. Their union is exactly propext,
Classical.choice and Quot.sound; the final log has no error or sorryAx.

## Actually formalized

- `LiouvilleTail.lean`: correct index of the ACTUAL infinite series;
  truncation plus remainder identity; positivity and all-index lower/upper
  tails; denominator powers; alpha in[0,1]; integer alphabet identity and
  small-base product; explicit third-truncation constants.
- `SmallBase.lean`: finite digit evaluation, all-length geometric tail
  bound, leading integer dominance, nonzero polynomial gap at ANY length,
  digit-vector injectivity, rational-shift identity, coefficient budget,
  safe digit choice and approximate-cluster rounding bound.
- `YParameters.lean`: every truncation has an exact rational numerator with
  the required bound; actual alphabet lower bound; actual logarithmic
  dimension inequality for every j>=2; stronger reader tail safety.
- `ZProjection.lean`: precise shifted integer coefficient vector and its
  true-query evaluation, height bound and nonzero projection gap; actual
  Liouville parameter safety; nearest-integer digit and residual identities;
  exact transition/merge inequalities; concrete23/24 rate kernel; actual
  all-truncation dimension-to-rate kernels and final squeeze inequality.
- `Uniformity.lean`: an explicit continuous query places a pattern diagonal
  difference in any intermediate annulus; a uniform guard implies small
  diameter. These statements do NOT assert a probability-risk lower bound.
- The21 inherited TranslationCover declarations are actually recompiled:
  finite whole-group cover existence, rounding/clusters, remote blocks,
  elementary risk arithmetic and rate identities.

There are no added axioms, sorry proofs, native-decide certificates or
unexecuted files described as checked. Generic projection lemmas expose
coefficient hypotheses; the actual series parameter theorems supply the
relevant arithmetic bounds rather than assume a Mahler gap.

## Still written, not end-to-end formalized

1. Wiring every source/quantization/candidate set to the generic finite
   kernels, the exact cardinal N^m with grid-rounding injectivity, and the
   choice of length using floors of logarithms. Digit injectivity and the
   all-length separation are formal; full codebook assembly is written.
2. The whole Borel encoder/decoder and Gaussian probability space, the
   inherited tangent estimate, Gaussian tail and clipping integration.
   The finite gap, cover, remote-block and risk algebra is formalized.
3. The complete compact-reader loop and propagated noise induction. Each
   rounding/residual step is formal; the actual full loop is exercised by
   the script at multiple lengths. Exact-real step count is not a binary
   runtime or precision bound.
4. The optimal-bit function, asymptotic message-count calculation and
   operational limsup connection. Actual-series dimension/rate inequalities
   and the squeeze algebra are checked. The coding theorem connecting
   them remains written. Uniform constants in j are NOT assumed.
5. The inherited endpoint Fourier converse remains at its previous formal
   coverage. It is the written lower bound used to match7/8 here.
6. All finite real query sets and the entire interval are unresolved.
   The uniformity spoiler concerns only a sufficient shared-pattern guard;
   it supplies neither positive-mass source pairs nor a universal MSE bound.

## Numerical and exact finite evidence

The source entry point is `encode(s,v,z)`, called before choosing the query;
`observe(s,v,t,Z)` reads once with a=t; `decode(message,t,Y)` has no hidden
state or noise argument. The reader reconstructs integer projection digits
and the block colour using only this permitted information.

At r=10^-400,10^-800,10^-1200, a FIXED j=3 uses lengths1,6,10. All540 cases
pass exact integer coefficient comparisons and error<=3Delta, including
source endpoints, anchor/block boundaries, random interior states and noise
-U,-1,0,1,U. The largest observed error is below0.822Delta. Decimal precision
is r_power+180; the omitted true-alpha tail is explicitly bounded in JSON.
These are finite numerical diagnostics, not proof of a risk or a slope.

Separately, `Fraction` interval arithmetic classifies beta_j*h against r
and sigma with rigorous tail bounds. The same fixed-base reader succeeds
at scales lying in later truncations' merge and transition regions; it
never replaces alpha by those truncations. The code's scalar coefficients
are also checked against the transmitted-message reconstruction.

The fixture chooses a known covering translate from the FULL rectangle.
Its label count is NOT the asymptotic optimum. The optimal greedy subcover
exists by the formal finite-cover theorem plus the written cardinal
instantiation; materializing that enormous table is not attempted. This
limitation is distinct from testing the original one-read interface.

## Failed compiler attempts

`lean-attempt1.log`, `lean-attempt2.log` `lean-attempt4.log`, `lean-attempt5.log` and `lean-attempt6.log` record failed
builds and may contain sorryAx from Lean's error recovery. They are not
proof evidence. `lean-attempt3.log` was a successful intermediate subset
before the all-index parameter and uniformity files were added. The final
log is authoritative for the complete delivered source. The machine
manifest records all runs and their roles.

## Additional exact finite code-size certificate

`finite_budget(power,m)` uses integers and Fractions. It takes
T=10^(3*power/4), R=(256T+1)(48T+1), V=(264T+1)(56T+1),
P=N^(2m), and a cover bound ceil(V*(bit_length(R)+1)/P).
The coarse count is bounded by(2*10^(power/4)+1)(4*10^(power/2)+2),
with three block colours. All resulting labels, including the cover index,
are counted. It checks the physical gap using beta>=10^-24 and
U<=16(power+1). The latter follows from log x<=x-1:
U^2<=254+36*power<=[16(power+1)]^2.

The certified upper bit counts at r=10^-400,10^-800,10^-1200 are respectively
2913,5373,7938. The last satisfies the EXACT integer comparison
2^7938<10^2400. No numerical logarithm comparison is needed. These are
finite code-existence bounds from the greedy theorem and written protocol;
the optimal table is not executed, and this cardinal instantiation has
not itself been formalized in Lean. The fixture encoder's full-rectangle
message count is different and is not reported as optimal.
