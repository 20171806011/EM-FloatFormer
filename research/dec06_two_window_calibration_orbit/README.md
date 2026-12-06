# A complete two-window comparison after stable calibration cancels

Removing calibration effects need not mean using only phase curvature.
Two nonzero, equally spaced tone vectors admit an exact separation between
changes that can be explained by stable frequency response, scalar gain
and phase ramp, and changes that cannot. A natural single cross-product
score is still blind to a real amplitude tilt. Retain the amplitude
ratios and phase closures separately instead.

This is a noiseless classification plus a deterministic perturbation bound,
not a RF detection or energy result. It follows the
[DICHASUS phase-only replay](../dec06_dichasus_phase_closure/README.md);
the phase-ramp motivation is the
[official calibration tutorial](https://dichasus.github.io/tutorials/tutorial/calibration/).
The arbitrary shared per-tone response is an assumption of this model,
not something established by that dataset.

## Exact classification

For n >= 2 nonzero consecutive equally spaced tones, write R[j] = Y[j]/X[j],
L[j] = log |R[j]|, and u[j] = R[j]/|R[j]|. The coordinates are

    d[j] = L[j+1] - L[j],                 j = 0,...,n-2
    q[j] = u[j] u[j+2] conjugate(u[j+1])², j = 0,...,n-3.

The model permits each tone to be multiplied by an arbitrary nonzero C[j]
shared between X and Y, and permits each window independently to be multiplied
by g * w^j for a nonzero complex g and a unit-modulus complex w.
The shared response cancels in R; the independent window factors turn R
into h * v^j R, for nonzero h and unit v. This leaves every d and q unchanged.

Conversely, if two pairs give the same signature, their ratio vectors differ
by h * v^j. In fact their difference of log magnitudes has zero first
differences, so is constant. The quotient of their phase vectors has every
closure equal to 1. If this quotient is t, then
t[j+2]/t[j+1] = t[j+1]/t[j]; induction gives t[j] = t[0] v^j, with
v = t[1]/t[0]. This avoids choosing an unwrapped angle. Finally choose the
shared response C[j] = X'[j]/X[j] to map the first windows and use h * v^j
on the second to map the second windows. Thus signature equality holds
**if and only if** the full pairs are equivalent under the declared nuisances.
A canonical representative can be reconstructed from d and q with its first
magnitude set to one and its first two phases set to zero. There is no claim
about quantized cache size or sufficiency for unknown future tasks.

## Two exact counterexamples

- X = (1,1,1), Y = (1-i,2,1+i): phase closure alone is zero (unit phasor 1).
  The complex cross products A = Y[0]Y[2]X[1]^2 and
  B = Y[1]^2 X[0]X[2] give A = 2, B = 4, hence normalized difference
  |A-B|/(|A|+|B|) = 1/3. This Y is an equal-magnitude two-path example: Y[j] = 1 - i*i^j.
- X = (1,1,1), Y = (1,2,4): both phase closure and the entire cross-product
  score are unchanged (A = B = 4). Yet the two d coordinates both equal log 2.
  This amplitude tilt cannot come from scalar gain and a phase ramp.
  The cross product tests amplitude curvature, not amplitude slope.

## Bounded errors and attribution

If each complex input is perturbed by at most epsilon times its true
magnitude, for 0 <= epsilon < 1, its log magnitude moves by at most
-log(1-epsilon); its angle moves by at most arcsin(epsilon), from the
tangent to the radius-epsilon disk centered at 1. Each d involves four
log terms, so its absolute error is at most -4 log(1-epsilon).
Each q compares two closure phases, each with coefficients 1,-2,1; its
geodesic angular error is at most min(pi,8 arcsin(epsilon)). These are
deterministic conditional bounds, not a procedure for estimating epsilon
from the observed magnitudes. Zero or ungated weak tones are outside the
result. If receiver frequency response may change arbitrarily between
windows, these coordinates cannot attribute a change to propagation:
a changing per-tone receiver response can reproduce any nonzero ratio.

## Reproduction

    LEAN=/path/to/lean ./verify.sh

Python standard-library replay checks 5,000 generated cases for nuisance
invariance, canonical reconstruction and the two perturbation bounds.
Lean 4.19.0 at trust zero checks five integer lemmas: gain recurrence,
lifted phase recurrence and cancellation, and arithmetic for the two
examples. The unit-circle reconstruction, log/disk bounds and floating
tests are not checked by Lean. See lean-axioms.txt for exact dependencies.
No real recordings are used here.
