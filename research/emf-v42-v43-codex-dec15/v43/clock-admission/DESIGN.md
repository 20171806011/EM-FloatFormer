# Read-only cognitive aperture acceptance instrument, pre-lock

Not V39/V43, a source-model adequacy check on the earlier explicit
counterfactual. No prior outcomes loaded to fit anything. No training, model,
GPU, external data, publication, or repeated holdout. The scorer can be called
on an authorized length-768 complex trace, reads it once, mutates nothing and
returns an observed-evidence decision. It must not declare an arbitrary
physical distribution equal from one vector.

## Frozen model and two priors

Three clocks 6,8,12, equal clock prior. Full 768 samples, defined burst origin
index zero. Unit envelope, known 15-degree alternating within-symbol dither
q=[1,0,-1,0], reset every symbol. Reference prior comparison on the same x:
- IID: one QPSK quadrant per nominal symbol, independent uniform; penalty
  N_p ln4, N_p = 768/p.
- CO: one QPSK quadrant per common 24 samples, independent uniform, same
  prior and payload length for **all three** clocks including P6; N=32.
  The readout still uses each clock's different q reset waveform.

Unknown one common initial phase, any continuous value. Unknown affine
carrier slope belongs to the original 24-grid of slopes k/24 cycles/sample,
same for every clock, no per-case fields. Additional samplewise phase bias
bounded by epsilon=pi/60 (3 degrees) including non-grid drift or periodic
distortion inside the envelope. Input envelope tolerance 1e-10; phase-fit
floating tolerance 1e-10. No AWGN draws. Optional explicit theoretical
AWGN near-identity sanity values only, fixed z=delta/sigma in {0,1/4,1}.

Fixed evidence: conditional circular likelihood proportional to
exp(kappa cos angular_error), kappa=epsilon^-2, a fixed scoring model not
the actual diagnostic perturbation law. Marginalize each group's four
equally likely symbols (log-sum-exp minus ln4), then sum independent
groups. Marginalize uniform slope over all 24 values and unknown global
phase by 192-node equispaced quadrature over [0,pi/2), exploiting exact
quarter-turn gauge equivalence. Candidate probabilities are normalized
before reporting. Evaluating a wrong period must keep its finite score;
no artificial zero-prior screen. Approximation is only initial-phase
quadrature; source penalty and finite symbol/slope summations are exact.
The likelihood gap IID 12-versus-8 is expected to be approx 32 ln4
when shape matches perfectly, not a new decision threshold.

Absolute adequacy veto: for each slope and pulse template, reduce residual
phase modulo pi/2. The circular shortest enclosing arc gives existence of
a shared carrier phase within epsilon when half-width <= epsilon.
Unwrap relative to its midpoint, require the resulting nearest-Q labels
to be constant inside each source block. Under the <pi/4 residual bound,
the relative quadrant labels are unique up to a common rotation. Thus the
absolute gate does not depend on the phase integration grid, and a common
clock model cannot claim equality on out-of-model data simply because
its own two predictions are identical. Absolute gate does not tune κ.
If CO adequate set is exactly {8,12} and their log evidence gap <=1e-10,
return EQUAL_8_12_EXCLUDES_6, meaning compatibility under the stated
exactly equal conditional laws. If CO adequate set {6}, return P6_SUPPORTED.
If no CO but some IID model is adequate, return NOT_COMMON (do not assert
distributional equality). Otherwise return UNRESOLVED. No selection from
relative rank can rescue an absolute lack of fit.

## Frozen fixtures and evidence reporting

8 common-clock paired reconstructions (same QPSK independent supercells,
same global phase, slope and perturbation, separately render 8 and 12):
three clean, five bounded. A1's original phase-reset construction exactly
matches zero-noise cases, no historical stimuli imported.
4 common P6 controls with same independent supercell source (two clean,
two bounded). 6 deliberately noncommon single-nominal-symbol alternatives:
exactly two for each clock, also control one clean and one bounded. The
alteration turns same supercell's one nominal symbol by one quarter turn,
not a new message prior for the primary arms. Two large phase-outlier
fixtures are diagnosed out-of-model, one isolated and one scattered.
Cases generated once from independent per-case/per-role SHA256-seeded
PCG64 streams using an immutable namespace. Model constants, fixtures,
scorer and verifier hashed before data. Report every case, even any failed
fixture, no retune/no extension. Observational claims conditioned on model
and fixture coverage; not incidence or experimental population statistics.
