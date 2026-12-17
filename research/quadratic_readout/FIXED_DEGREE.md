# How much polynomial degree is needed to use an address?

This follow-up starts AFTER the independently published quadratic milestone
be17be51b1f21782fbb939d94caac947f28a0bf3. It does not replace that checkpoint.
The model and every information/seed qualification are exactly those in
QUADRATIC_THEOREM.md. Only the raw reader is enlarged to any real polynomial
p(Y) of degree at most d>=1, with arbitrary pre-read coefficients. Constants
are included. The degree bound is uniform over messages, questions and seeds;
d may grow with accuracy. No bound on the coefficients is used.

## Result and explicit dependence on d

For every such protocol of endpoint MSE at most r^2, sigma>=16r and
0<=delta<=1, with N messages and L=ln 2,

    N (4d-3) r^2 >= 3/(8192 L).                     (D1)

In particular

    b >= log2(1/epsilon)-log2(4d-3)-O(1), epsilon=r^2,
    N d epsilon >= 3/(32768 L).                    (D2)

The constants are uniform in d, actions, coefficients and delta. A constant
reader storing two target coordinates gives the matching coefficient 1
for every fixed d. This is a complete WRITTEN proof with the kernel scope
specified below; it is not one end-to-end Lean operational theorem.

If b <= (7/8+o(1)) log2(1/epsilon), any raw-polynomial realization must have

    log2 d >= (1/8-o(1)) log2(1/epsilon).            (D3)

For a cache budget (7/8)log2(1/epsilon)+C log2 log(1/epsilon)+C', the stronger
explicit necessary bound is c epsilon^(-1/8)/(log(1/epsilon))^C. These are
necessary degree bounds, not polynomial constructions or claims that the
exponent 1/8 is optimal. They apply already to fixed finite query sets
containing endpoints, where inherited unrestricted 7/8 codes actually exist.
For unrestricted continuous queries the interval [7/8,1] is unchanged.

## 1. Gaussian smoothing and the first Hermite coefficient

Let q(x)=E p(x+sigma Z). Finite binomial expansion and finiteness of every
Gaussian moment show q is a polynomial of degree <=d and
q'(x)=E p'(x+sigma Z). There is no interchange of an infinite series or a
nonuniform derivative limit here. Polynomial coefficients can be arbitrarily
large; at every fixed message/seed they remain finite.

For a polynomial R(z), the actual standard Gaussian density phi satisfies
phi'=-z phi. The products R phi, R' phi and z R phi are integrable. Integration
by parts over the real line, or the integrable-product version of that
identity, gives

    E[Z R(Z)] = E[R'(Z)].                           (D4)

Apply this to R(z)=p(mu+sigma z). For f(z)=p(mu+sigma z)-T,
A=E f=q(mu)-T and B=E[Z f]=sigma q'(mu). Orthogonal projection onto 1,Z yields

    E[(f-A-BZ)^2] = E[f^2]-A^2-B^2 >=0,
    E[(p(mu+sigma Z)-T)^2]
      >= (q(mu)-T)^2+sigma^2 q'(mu)^2.               (D5)

DegreeCost.lean proves actual polynomial Gaussian integrability, the density
conversion and derivative, actual polynomial Stein identity (D4), and the
actual Gaussian projection identity/inequality. It does not postulate moment
or Stein axioms. The specific finite-binomial construction of q and its
coefficientwise derivative remains written assembly.

As in the quadratic proof, the two endpoint risk promises and Markov give
a good source/seed event of probability >=3/4:

    |q_i(v-a_i s)-T_i|<=4r,
    |q_i'(v-a_i s)|<=1/4, i=0,1.                    (D6)

The same sigma>=16r suffices, independently of d. This is a necessary
condition only. Discarding the higher Hermite energies enlarges the good
set and is legitimate for a lower bound.

## 2. Why the quadratic shortcut cannot simply be reused

The cubic q(x)=x^3-(3/16)x has q'(-1/4)=q'(1/4)=0, but
q(-1/4)-q(1/4)=1/16. Thus two small endpoint slopes do NOT imply the
quadratic secant bound at higher degrees. This is an exact kernel-checked
counterexample to a proof step, not a coding counterexample on an axis.
It really can be a smoothed reader: raw p(x)=x^3-(3/16+3sigma^2)x has this q.
The two means +/-1/4 lie in the original feasible sensor range. None of
these facts substitutes for positive-volume message capacity.

## 3. Finite root partitions restore actual source capacity

Fix a complete message and the pre-noise seeds. Fix v in [0,L]. Each
polynomial

    q_i'(v-a_i s)-1/4, q_i'(v-a_i s)+1/4             (D7)

has degree <=d-1. The four nonzero level polynomials together have at most
4(d-1) distinct real roots. If a level polynomial is identically zero,
its corresponding derivative is the constant +/-1/4 and that inequality
holds identically; it contributes NO cuts. A nonzero constant has no roots
and a fixed inequality truth value. The formal root bound does not pretend
that the zero polynomial has finitely many zeros.

Cut [0,L] at those roots. There are at most J=4d-3 open interval pieces,
plus finitely many cut points. On each open piece each inequality in (D6)
has a constant truth value by continuity and the intermediate value theorem.
If a slope constraint fails, that interval contributes no good states. If
both hold, put f_i(s)=q_i(v-a_i s). Throughout that interval,

    |f_i'(s)|=|a_i q_i'(v-a_i s)|<=1/4.

The mean value theorem therefore gives |f_i(s)-f_i(s')|<=|s-s'|/4 for any
two s,s' in the same interval. Now the SAME demand expansion and four
mean-error bands used for the quadratic case give

    |s-s'|<=32r, |z-z'|<=16r.                        (D8)

This compares any two ACTUAL good states within the interval, even when
the assigned cell has holes or irregular density. Each interval contributes
at most 512r^2 actual two-dimensional Lebesgue area by the projection-diameter
rectangle. The finitely many cut s-values have two-dimensional measure zero,
including when entire z-fibres are assigned there. No positive source mass
can hide in them under the stated original density.

Hence for EACH v the good area is <=512 J r^2. The entire good set defined
by (D6) is measurable (continuous functions with fixed polynomial
coefficients). Fubini integrates this bound for v in [0,L], whether or not
one chooses a jointly measurable root ordering in v. Multiplying the
original density bound 4 gives <=2048 L J r^2 good probability per message.
Sum messages and then average seeds; the >=3/4 event gives (D1).

No interval hypothesis was imposed on actual message cells. Intervals are
only a covering of a polynomial slope-valid region used to upper-bound
those cells. No action gap, lattice, few-holes condition, balanced occupancy,
source discretization or source-known decoder was introduced.

## 4. Precise formal/written boundary

DegreeCost.lean checks the actual Gaussian integrals in Section 1; the
specific four-level polynomial degree and root-count bounds including the
zero-polynomial dichotomy; the mean-value secant lemma on any convex
slope-valid component; the resulting good-state coordinate diameters, actual per-component
Lebesgue area and actual finite-union area bounds; the
N,J arithmetic; and the cubic shortcut counterexample. Every declaration
is actually compiled and has its full axiom output in the final receipt.

Remaining written steps: polynomial smoothing/coefficient differentiation;
construction, coverage and sign-constancy of the root-complement intervals;
null cut fibres and the integration of the per-v union bound; the Markov/source-density/
message/seed operational assembly; log and asymptotic translation. The
quadratic checkpoint separately kernel-checks actual 2D/3D capacity.
We do not describe the general-degree area assembly as already a single
formalized measure theorem, nor count the written full protocol as Lean.

## 5. Interpretation and next falsifiable fork

The information can still be present in a short cache plus a new observation,
yet a fixed-degree polynomial reader cannot use it. The obstruction is not
that quadratic features were too small: arbitrary coefficients and actions
are already allowed. A reader needs increasing oscillatory/branch structure
to distinguish alternatives while maintaining low local noise sensitivity.

Polynomial degree is NOT operation count, network width, circuit depth or
hardware cost. A shared floor/nearest-lattice operation used by a rational
address decoder can have a short fixed description while no fixed-degree
polynomial replaces it at all accuracies. It is an operator, not extra
sample memory. Every sample-dependent coefficient or local weight patch
must still be recoverable from the counted message.

Bold conjecture for the next stage, NOT a theorem: on the already solved
three-query set {0,1/2,1}, the minimal degree of a raw polynomial reader
with a 7/8 cache budget has an accuracy exponent strictly greater than the
necessary 1/8 proved here. Gaussian smoothing may charge more for sharp
alias selection than simply counting its possible low-slope intervals.
NEXT_TASK.md specifies a first test and a stopping rule. It also permits
a construction near exponent 1/8 to refute this bold conjecture directly.
