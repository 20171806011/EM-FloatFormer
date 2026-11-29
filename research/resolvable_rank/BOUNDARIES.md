# Which hypotheses can actually change the conclusion?

These are separate results, not extra assumptions hidden in the main theorem.
The main complete-experiment comparison was already published as 77f99464.

## 1. Any one fixed finite smoothness order is insufficient

For each prescribed integer s>=0, fix m=s+1 ONCE. Keep the baseline's fixed
point-sampling action interval [0,1] and fixed product source

    x uniform on [1/4,3/4],
    b uniform on [-1,-1/2] union [1/2,1],
    h uniform on [0,H0], H0=1/16.

The target is sign(b). Initial cache is the same empty/constant message for
both policies; both have arbitrary readout/workspace, and the adaptive output
is a single sign bit. All continuous actions remain legal. Let g be the same
fixed C-infinity plateau profile from noise_geometry/Locality.lean. Replace
only the amplitude in that stage's sensor by a(h)=h^m for h>0:

    F_m(t,x,b,h)=x+b h^m g((t-x)/h),  h>0,
    F_m(t,x,b,h)=x,                  h<=0.

This is one FIXED sensor, not a family rewritten with accuracy. Its source is
also fixed throughout the following all-scale comparison.

**Regularity.** On h>0, every mixed derivative of total order k in (t,x,b,h)
is a finite sum of terms bounded by C_(k,m) h^(m-k), supported where |t-x|<=h;
the background x is already smooth. Factors (t-x)/h remain bounded on the
support, including derivatives of the profile. For k<=s=m-1 these terms tend
uniformly to zero as h approaches zero. Inductively extending derivatives by
zero gives C^s across h=0: the normal difference quotient for an order-(k-1)
term is O(h^(m-k)) and tends to zero. Away from h=0 it is smooth.
It is NOT jointly C^m: some g^(m)(u) is nonzero (otherwise the compactly
supported plateau would be a polynomial). The m-th t derivative on
(t-x)=u h does not approach its value zero at h=0. For order m+1 its action
derivatives are unbounded as h shrinks. In particular it fails the uniform
all-orders hypothesis of PROOF.md. This gluing and nonregularity argument is
written, not claimed fully formalized in Boundary.lean.

Use bounded loss ell(w,b)=(w-sign(b))^2/4, w in [-1,1]. Projection into this
interval never increases squared loss. The preselected lower even permits
arbitrary such real outputs; the adaptive rule outputs +/-1.

For 0<eta<=1/32 define

    h_eta=eta/128,  a_eta=(eta/128)^m,
    L=ln(32/eta),  nu(eta)=a_eta/(16 sqrt L).

The SAME nu is given to both policies. Since h^m<=h on [0,1] and a is
nondecreasing, the exact baseline two-read guard applies: read at t=0 to
estimate x, then read at its clipped estimate; output the sign of the difference.
For h>=h_eta and both errors <=a_eta/8, the second point is in the plateau,
and |b|a(h)>=a_eta/2 dominates the error difference <=a_eta/4.
No unknown h or |b| is read for free. The full Gaussian union tail is
4 exp(-a_eta^2/(128nu^2))=4 exp(-2L), not a truncated-noise risk.
Discarded source mass is eta/8. Thus raw squared risk <=eta/2+eta^2/64,
and the bounded normalized risk is <=eta/4. Two calls suffice.

For any K preselected calls (randomization allowed), conditional on x,h,|b|
the observations have identical laws for both signs whenever all actions miss
the bump. Even revealing these three values for free AFTER all reads cannot
reduce that conditional raw squared risk below one. Each point covers at most
4h of the uniform x prior. Integrating the miss bound over h gives raw risk
>=2/K for K>=4, hence normalized risk >=1/(2K). For K<4 normalized risk>=1/8.
Thus achieving normalized risk eta<=1/32 requires K>=1/(2eta).
The length/conditioning/integration details are inherited from LOCALITY.md,
with no change to the point-action dictionary or source.

**This time the noise has a polynomial floor.** For eta<=1/32,

    0<ln(32/eta), sqrt(ln(32/eta))<=1/eta,
    nu >= eta^(m+1)/(16*128^m).

If also eta<=1/(16*128^m), then nu>=eta^(m+2). The constants and integer powers
are explicit and checked in Boundary.lean. Therefore any fixed C^s assumption
alone permits a constant-versus-inverse-risk sample-order gap under a polynomial
noise floor. This does not contradict the finite-s upper in PROOF.md: s, the
noise exponent c=m+2, and the overhead exponent are linked; s is not high
enough to make that upper arbitrarily small.

This counterexample shows why simply replacing C-infinity by an arbitrary
fixed C^s in the EVERY-rho theorem is false. Full C-infinity is not necessary
for one specified rho, and no optimal finite-s tradeoff is asserted.

## 2. The polynomial noise floor cannot simply be removed

The previous stage's original flat amplitude exp(-1/h^2) has a fixed jointly
C-infinity sensor and this same uniform source, but its super-polynomial noise
curve gives two adaptive calls versus at least 2/eta preselected calls for raw
squared risk. Normalizing the loss only changes constants. We inherit that
result; we do not redo or count it as new here. It provides an actual sensing
counterexample to deleting the noise-floor condition.

## 3. TV does not by itself transfer arbitrary unbounded loss

Let P be a point mass at 0, and Q_e=(1-e)P+e delta_(1/e), 0<e<=1. Their total
variation is e. For the SAME fixed nonnegative loss ell(x)=max(x,0), the
expectation gap equals one. Boundary.lean checks the exact two-atom variation
and expectation arithmetic. This is a counterexample to an inference from TV
alone, not a claim that every Gaussian sensing problem with unbounded loss
has an adaptive sample exponent gap.

Literal boundedness is not indispensable. If a nonnegative loss has a uniform
p-th moment upper M under BOTH compared output laws, p>1, truncation at T gives

    |E_P ell-E_Q ell| <= T TV(P,Q)+2 M/T^(p-1).

Indeed the truncated loss has range [0,T], and ell 1_(ell>T)<=ell^p/T^(p-1).
Choose T to make the second term <=eta/2, then request TV<=eta/(2T).
A fixed p>1 and polynomial M yield a polynomial target TV, so increasing the
fixed Taylor order retains every positive overhead rho. This is a conditional
extension: no moment bound on the replay output is silently assumed. The
truncation inequality is written; the two-term budget is checked in Lean.

## 4. Open refinements

The d^2 replay cost is sufficient, not claimed optimal. The leverage/design
route suggested in the task could reduce it and sharpen finite-s exponents;
it is not needed to remove a fixed power gap under all-order smoothness.
Neither the main result nor these boundary examples bound arithmetic cost,
finite precision, or physical finite-width-probe energy. These remain different
resource constraints from the number of legal ideal point measurements.
