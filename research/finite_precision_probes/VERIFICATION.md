# Reproduction and verification boundary

Fixed baseline 802b9ea3e34f0f433cbeb0c99989f2fe8b7cd996. Isolated worktree
/workspace/scratch/942faac06ec6/em-floatformer-finite-precision, branch
research/phase2-finite-precision-probes. Earlier worktrees are untouched.

## Actual entry points

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/finite_precision_probes/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4
python3 research/finite_precision_probes/check_precision.py --cert-only
python3 research/finite_precision_probes/check_precision.py
python3 research/finite_precision_probes/check_precision.py --case 3 --dps 80 --mp-risk --audit-coefficients
python3 research/finite_precision_probes/check_precision.py --case 3 --unrounded-risk
```

Lean 4.24.0, Lean commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b;
Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The checker pins the
Mathlib commit, builds copied sources in a fresh directory, records the
full manifest, emits all requested axiom outputs, and rejects errors and
sorryAx. KEEP_STAGE=1 preserves a failed development build for isolated
new-file debugging; it does not label it successful. Final accepted log,
source hashes, output counts and failures are recorded in evidence.

## Numerical representation and finite-word execution

Python 3.12.14; NumPy 2.3.5; SciPy 1.17.0; mpmath 1.3.0. At r=2^-14,
public interpolation cap n=32768 and b=36 give at most 44 signed bits per
coefficient. The factorial interpolation inequality, Gaussian moment
condition and an exponential tail bound were checked with exact Python
integers; full operands are identified by bit length and SHA256. These
are integer certificates, not Lean proofs of those huge numeral instances.

The pipeline is the ORIGINAL four-index encode -> reveal query ->
generate physical-Y dyadic coefficient array -> ONE World.observe ->
raw polynomial / separately flagged machine evaluator. Reader generation
never receives the source or observed Y. All nine source/query cases
passed. Every normalized Hermite energy through the actual polynomial
degree is included in the Gaussian MSE. There is no Gaussian truncation,
Monte Carlo risk estimate or omitted high-degree energy. The largest
observed MSE/r^2 is about 0.0560328661. These are finite source points;
the continuous-source all-small-r assertion is the written proof.

The independent 80-decimal-digit case-3 audit evaluates ALL 32768
interpolation coefficients by an MP FFT. Maximum dyadic error was
0.4996999891 grid units; maximum discrepancy of the fast DCT from the
MP coefficient was about 3.73921e-15. Its full raw Gaussian risk/r^2 was
0.011090937317713840092286580139625; longdouble gave
0.011090937317715435191472750592. This is numerical agreement, not an
outward-rounded interval certificate for transcendental coefficient
construction. The written generation algorithm instead requests a fixed
absolute approximation error before rounding, so exact ties need not be
decided. No unverified float implementation is declared a verified compiler.

For the same case, the unrounded numerical interpolant was also evaluated
using ALL 32768 Hermite energies. Its MSE/r^2 was
0.01109120061142993118158651392. The rounded polynomial used 2054 energies
because its remaining coefficients were exactly zero. Both respect the
same public degree cap and unchanged cache; this finite difference is not
an asymptotic advantage claim. The high-precision audit took about 73 s;
the complete unrounded comparison about 27 s in this environment.

The integer interface used F=73, signed W=128, and 256-bit products.
Every register operation was range-checked. Tests include protected-noise
boundary samples, both central endpoints +/-8, and explicit out-of-range
samples +/-9. The out-of-range answer is zero and is labeled an ENGINEERING
branch, not a raw polynomial. Its risk bound pays for that event. No
physical ADC or CPU instruction-level binary was tested; input precision
and overflow-flag behavior are explicit interface assumptions.

## Limits

The theorem controls exact evaluation of the dyadic raw polynomial on all
real Y. The finite-word theorem is a separate engineering bound. Neither
implies constant workspace, a fixed 128-bit implementation at every
precision, fast coefficient generation, neural-host transfer or RF replay.
FORMAL_COVERAGE.md identifies written approximation/probability assembly
and actually compiled mathematical pieces. Full Fourier formalization
from the inherited degree lower bound remains open and is not redone here.

## Accepted representation build

lean-representation.log exited 0 in a fresh directory. It contains 154
complete axiom outputs: 21 new (16 Precision, 5 Machine) and 133 inherited.
Only propext, Classical.choice and Quot.sound occur; no sorryAx or errors.
AXIOMS-representation.txt is the complete extracted list. The source and
all 12 generated olean hashes are in representation-build.json.
lean-attempt1/2.log are rejected attempts; their error/sorryAx output is
kept as failure evidence and is not counted as a proof. New-file debug
runs passed before the final fresh build; the final source removed a
noisy conversion tactic, with no weakening of the mathematical claim.

## Probe experiment entry point

```bash
python3 research/finite_precision_probes/check_tree_probes.py
```

The final entry point uses seed 2026112909, exhaustively checks every
internal-node subset through N=16 plus 100 seeded N=32 designs, and checks
an explicit N=4 pair with a one-probe separation. There are 33,006 design
regressions, an exact rational noiseless risk 823/1024 at the chosen large
design, and 4,000 Gaussian trials at N=1024. Both controllers make 100
calls, with an explicit counter: 800,000 trial calls total. The adaptive
patch loss mean is 0.018 (SE 0.002987), the same-10-bit preselected MAP
control 1.98 (SE 0.003147), and the more powerful unbudgeted posterior
oracle 0.998706 (SE 0.0000545). The latter is openly a relaxed control.
The all-design converse and continuous source-risk statement are the
separate written proof; Monte Carlo is not used to prove either bound.

The calibration Gaussian oracle is a new explicitly modeled feedback
channel, not an additional hidden deployment sensor read. The finite-word
ADC/Clenshaw interface from stage one does not purport to implement this
calibration oracle. No universal host-transfer, arbitrary-probe or fixed-
dimensional adaptive lower bound is inferred.

The final emulator additionally range-checks every individual shift and
addition/subtraction (not only the completed recurrence step), and records
separate ordinary-register and double-width-product peaks. The numerical
source risk and coefficients are unchanged. precision-registers-final.json
is the final nine-case rerun of that exact code. The earlier representation
receipt refers to the already published first-stage source; final-build.json
records the final source hashes after this audit refinement.

## Final combined accepted build

lean-final.log exited 0 in a fresh directory, with 171 complete axiom
outputs: 133 inherited and 38 new (16 Precision, 5 Machine, 17 Probe).
Only propext, Classical.choice and Quot.sound occur. AXIOMS-final.txt
contains the complete list; final-build.json records all 13 olean hashes,
pinned source hashes, exact command and rejected development logs.
There is no sorryAx or error in the accepted log. Probe debug attempts
1, 2 and 4 failed and are retained as failures, not proofs; debug 5
passed before the fresh final combined build.

The final nine-case machine rerun passed every individual integer range
check. Peak magnitudes used 78 register bits and 151 product bits, below
the declared signed 128/256-bit interface. These are observed peaks, not
replacements for the written uniform overflow envelope.
