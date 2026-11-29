# Verification ledger

This directory separates executed Lean theorems, written operational
proofs, externally verified theorems, and finite diagnostics. A successful
Lean fragment does not certify the full asymptotic coding theorem.

## Fixed environment and commands

Baseline commit: c5c94e8264a34f6fa885c315123a34efd2ef3df3.
Worktree: /workspace/scratch/942faac06ec6/em-floatformer-transcendental.
Lean:4.24.0, commit797c613eb9b6d4ec95db23e3e00af9ac6657f24b.
Mathlib: f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
Python:3.12.14. No third-party Python packages are needed by these scripts.
The successful full build log includes the entire Mathlib dependency manifest.

Actual shell entry points, from the worktree root:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/transcendental_query/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4 > research/transcendental_query/evidence/lean-final.log 2>&1
python3 research/transcendental_query/make_certificates.py --check > research/transcendental_query/evidence/exp-certificates.json
python3 research/transcendental_query/check_translated_codec.py > research/transcendental_query/evidence/translated-codec.json
python3 research/transcendental_query/check_rational_codec.py > research/transcendental_query/evidence/rational-codec.json
```

The scripts use a temporary compilation root and the pinned Mathlib toolchain.
No old worktree, existing Lean source or package version is overwritten.
The cache command fetches compiled dependencies if needed. Compilation
fails the script if any file errors or any printed axiom list has sorryAx.
All new theorem declarations print their complete transitive axiom lists.
`evidence/AXIOMS.txt` is an exact extraction, not a hand-edited summary.

Successful build exit status:0. There are66 theorem declarations in this
directory plus14 inherited declarations,80 complete printed axiom lists,
using only propext, Classical.choice and Quot.sound. No sorryAx occurs in
the successful log.

## Executed formal coverage

- `Approximation.lean`: actual-query perturbation identity and gap transfer,
  exact-zero projection counterexample, field guard and output-bias distinction.
- `PolynomialAddresses.lean`: transcendental polynomial evaluation injectivity
  with explicit transcendence hypothesis; multiplication shift; true collision;
  raw-box endpoint hole; finite physical packing/growth reduction with explicit
  external-growth hypothesis; scoped budget inequalities.
- `RationalFiber.lean`: integer Bezout determinant certificate, all bounded
  denominators gap, signed floor residues with offsets, actual nonlinear F
  fiber collapse, arbitrary D, actual Gaussian density reflection and nuisance
  integral, success-mass/count algebra. It uses inherited Curvature.lean.
- `ZExpCertificates.lean`: actual Real.exp1 Taylor interval; query in[0,1];
  exact certificates at r=2^-32,2^-64,2^-128,2^-256; actual continuous-source
  fiber conclusion at each scale with NO oracle gap hypothesis. Each certificate
  covers ALL bounded integer denominators, not an enumerated sample of pairs.
- `TranslationCover.lean`: translation multiplicity, greedy average and finite
  greedy-cover existence with explicit geometric cutoff; exponential cutoff;
  scalar rounding, exact projection clusters, separation and nearest-cluster
  guard; remote block separation uniformly for t in[0,1]; risk arithmetic;
  fixed-degree rate,55/56 witness, and degree-after-limsup squeeze algebra.

The new formal finite-cover theorem handles whole finite point groups and a
single common translation. Its incidence hypothesis is not merely pairwise
separability. No Mahler, Cohn, Conlon--Lim, Fourier, coding or limit theorem
has been introduced as an unproved Lean axiom.

## Written or external steps NOT formalized here

1. Mahler's e-specific transcendence measure and the shifted-polynomial
   height deduction. The verified primary source is in SOURCES.md. Our
   all-height premise is used in the written construction, not a Lean axiom.
2. The polynomial pattern cardinal/height bookkeeping for all four queries,
   full rectangle incidence instantiation, Borel encoder/decoder assembly,
   and cardinal asymptotics after choosing floors of real powers. Generic
   finite covering and decoding kernels are formalized; their entire wiring
   to the Gaussian original-source operational theorem is not.
3. Reusing the coarse tangent code, the standard Gaussian tail, clipping,
   and integration of the statewise error in the full protocol. Risk algebra
   and guards are checked. The complete probability-space protocol is not.
4. Passage to all-scale asymptotic limsup, fixed-degree then degree limit,
   and matching with the inherited endpoint Fourier lower bound. The degree
   squeeze inequality is checked; the optimal-bit function and its limsup
   have not been defined and connected in Lean here. The inherited lower
   bound's Fourier and operational proof remain written, as at baseline.
5. For the rational-family converse: Cohn's CF identity, all-scale recurrence
   and denominator-growth argument, Tonelli/change of source coordinates,
   measurable fiber selection and global success-mass integration. The
   four actual-exp certificates are finite-scale, not a replacement for the
   separate written all-scale proof. Measurable source cells can be replaced
   by Borel representatives modulo source-null sets for the integral argument.
6. Conlon--Lim sumset growth and translating its consequence to the specified
   raw separate-field budget. These are family obstructions, not universal
   lower bounds. The new translated-pattern construction evades them.

No end-to-end claim, uniform-in-degree O(log log) remainder, or practical
runtime bound is made. The Liouville/general finite real-query conjecture
is open. This task did not rerun historical RF recordings, train weights,
or change any empirical waveform result; those are outside this milestone.

## Finite reproducibility evidence

`check_translated_codec.py`:
- A deterministic nonwrapping cover of all1225 integer rectangle points,
  each with16 eligible pattern translations, uses139 selected translates
  (the proved bound is1406). All cover incidences and all greedy steps checked.
-780 actual original-interface cases: r=2^-128,2^-192,2^-256; continuous
  states including source/anchor/block boundaries; four ACTUAL queries;
  noise at -U,-1,0,1,U. All errors at most3Delta. Largest observed error
  is about1.116Delta. Decoder receives only(message,t,Y), and chooses
  the nearest block algebraically without a hidden source argument.
- This interface fixture uses fixed N=2 and a lazy cover based on a subset
  of the pattern. It validates the mechanism, not the asymptotic optimal
  greedy-table rate. Decimal150 arithmetic is numerical evidence only.

`check_rational_codec.py`:
- The inherited rational quotient route is independently exercised with
  actual true-query decoding and feasible aliases at three precisions.
  All288 rational-query outputs pass the r/4 check;53 of72 e-2 outputs
  exceed r. These samples do not establish an arbitrary-reader converse.
  The continuous-source family proof is separate.

`make_certificates.py --check` uses exact integers/Fractions, checks that
regenerated Lean is byte-identical and prints the rational certificates.
Lean independently checks the actual exponential remainder and applies
each certificate to all relevant integer pairs.

## Failed attempts and provenance

Logs named `lean-attempt*`, `lean-stage1.log`, and
`lean-positive-attempt*` are retained failed compiler attempts. They may
contain sorryAx from Lean error recovery (and malformed statements can
produce other temporary axiom output). They are NOT proof evidence.
Only `lean-final.log`, with exit status0 and no error/sorryAx, is the
successful result. The final source contains no sorry, admit or new axiom.
See the machine-readable manifest for counts, hashes and recorded status.
