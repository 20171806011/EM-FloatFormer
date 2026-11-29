# What the Lean kernel checked, and what it did not

The reproducible entry point is check.sh. Read the accepted build receipt
and complete axiom log in evidence; rejected attempt logs are retained and
are never counted as proofs. Every reported theorem below is compiled
without sorry/sorryAx. The imported sources are pinned and copied into a
fresh directory, rather than silently trusting another worktree's olean.

## New declarations in this stage

| Source | Mathematical content actually compiled | Explicit boundary |
|---|---|---|
| JointDegree.lean, 13 declarations | Actual cache-tuple same-block invariance; centered sensor-mean geometry; changed uncut-tail and shifted degree inequalities; exact block/count/frontier slack arithmetic | Operational block mass and probability estimates are hypotheses where stated; full counting and encoder construction are written |
| TiltedCapacity.lean, 14 declarations | Actual 2x2 shear determinant, derivative chain and Lipschitz estimate; genuine two-dimensional component Lebesgue area; polynomial level degree; product-measure carrier/Fubini inequality; capacity and exponent arithmetic | Root-piece assembly over each tilted parameter, density change of variables and whole protocol/seed assembly are written |
| UniversalDegree.lean, 14 declarations | Actual FTC variation bound on each monotonic polynomial piece; actual Lebesgue bound for shifts crossing finitely many endpoints; weighted kernel-moment integral assembly; genuine L1/Linfinity-to-L2 integrability and inequality; low-frequency phase gap for original exp(s); curvature bound; finite-message sum and degree consequences | The specialized phase-shift defect, kernel moments, Fourier identity and Plancherel application are explicit inputs where used, not newly proved Fourier facts |

The first milestone checks 13 new and 92 inherited declarations. The full
stage adds 28, giving 41 new and 92 inherited, 133 outputs altogether.
The accepted universal-attempt4.log exited 0 and confirms these counts.
A theorem name printed after a failed elaboration is not an accepted result.

The inherited 92 include actual Gaussian Stein/projection identities,
polynomial root bounds, MVT/IVT, signed-floor translations and positive
box volumes from the previous pinned sources. These are rerun but are
not claimed as new formalization.

## Important conditional statements

`JointDegree.offband_from_defect` is a REAL integral inequality.
It derives an L2 consequence from integrable nonnegative g with an L1
bound and a supplied Plancherel comparison. It does NOT by itself prove
that the specialized polynomial-phase function satisfies those inputs.

`UniversalDegree` is the file name; its theorem namespace is `JointDegree`.
`JointDegree.kernel_moment_assembly` genuinely integrates a shift-defect
majorant against a kernel and applies supplied scaled moment identities.
It does NOT establish the specialized U4 phase-shift estimate merely by
assuming it, nor does it prove the explicit kernel's Fourier transform.

`JointDegree.universal_mass_sum` proves the finite sum implication when
each actual message's capacity bound is supplied. The operational U8
capacity theorem is established in the written proof, not hidden in an
axiom or represented as a fully checked Lean protocol theorem.

## Still written in the new universal proof

1. The explicit rectangle/six-uniform convolution Fourier identity,
   low-pass reproduction, integrable kernel moments and their scaling.
2. The global polynomial low-slope interval decomposition and variation
   count from roots, including constant and zero-level degeneracies.
   A monotonic piece's actual FTC inequality is compiled.
3. The complex exponential phase remainder, gap-crossing partition,
   Tonelli triangular-weight estimate U4 and specialized integrability.
   Actual endpoint union volume and kernel integral assembly are compiled.
4. Fourier convolution/Plancherel assembly yielding the off-band bound U5.
5. Positive cell enlargement and z integration for the continuous source;
   scalar Gaussian Fourier expansion; v correlation and absolute Fubini;
   first/second derivative oscillatory integral estimates; improper
   integral evaluations and complete U8 message capacity.
6. Markov, independent seed averaging and the limiting exponent argument
   for arbitrary finite measurable encoders. The exact finite algebraic
   implications are compiled, but not this operational packaging.

UNIVERSAL_DEGREE.md supplies proofs of these steps. The absence of an
end-to-end kernel proof is a remaining verification boundary, not numerical
evidence for them. The FFT exercise is a finite falsification diagnostic,
not a substitute for any item above. No external approximation theorem,
physical coefficient precision, neural-host transfer or RF experiment is
claimed to have been newly formalized or replayed.
