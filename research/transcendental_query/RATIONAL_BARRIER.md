# A full-scale obstruction to precision-dependent rational modular caches

## Result and exact scope

For Q={0,1/2,1,e-2}, sigma=sqrt(r), epsilon=r^2, the family below has
optimal leading cache coefficient1. This is a NEW family theorem, not an
unrestricted four-query converse. It allows arbitrary precision-dependent
integer denominators, arbitrary new labels or joint repacking, arbitrary
one-read actions chosen from COMPLETE messages, arbitrary measurable
nonlinear readers, and independent seeds. No lower action separation is
assumed. The new scalar coordinates are z and F(s), not the previous fixed
z/2,(z-F(s))/2 residues.

A complete message m must determine an s-interval of diameter at most
h=sqrt(sigma)/2 and parameters Delta,H,K,D,theta_z,theta_f and residue values,
such that throughout its source cell

    0<Delta<=r/8, H=K Delta>=sigma, K,D positive integers,
    floor((z+theta_z)/Delta) mod K = fixed,
    floor((F(s)+theta_f)/Delta) mod (DK) = fixed.          (1)

Parameters may change with precision and even with the complete message;
they must be common to the WHOLE cell. Extra state information is unrestricted.
The W field is NOT required. The cells need not be connected or rectangular.
The interval need not be an old anchor cell. This definition includes the
rational-field asymmetric quotient code for any choice of approximating
p/q and D divisible by2q, after matching floor/midpoint offsets. Refinements
of that code are included. Arbitrary varying rational coordinate matrices,
non-rational address systems, and cells that do not satisfy (1) are not.

On the original continuous source, every such successful code needs

    N >= 7/(320r^2),       b >= log2(1/epsilon)-O(1)       (2)

for all sufficiently small r. Direct fine storage with one anchor-parity
bit gives the matching coefficient within this family. Thus merely changing
rational denominators cannot attain a strictly smaller coefficient here.
The unrestricted problem is now settled at coefficient7/8 by the distinct
finite-translation construction in TRANSLATED_PATTERN_PROOF.md. That new
encoder does not determine the rational residues required in(1).

## 1. A bounded-denominator certificate, rather than an empirical approximation

Let tau=e-2. For any M>0, suppose integers p,q,u,v satisfy

    q>M, up+vq=1,       |q tau-p|<=1/(2M).               (3)

For every integer k and integer 1<=n<=M,

    |k-tau n|>=1/(2q).                                  (4)

Indeed pn-kq is a nonzero integer: equality and the Bezout identity would
make n a nonzero multiple of q, contradicting 0<n<q. Its absolute value
is at least1, whereas

    |pn-kq| <= q|k-tau n|+n|q tau-p|
             <=q|k-tau n|+1/2.

RationalFiber.certified_gap checks this statement for ALL such integers,
not a scan of finitely many sample numerators. Auxiliary p,q certify a
property of tau; they are not the encoder's denominator D, which is arbitrary.

## 2. The certificate exists at every sufficiently small precision

Cohn's proof gives e=[2;1,2,1,1,4,1,1,6,...]. The usual convergent recurrence
implies coprimality and |q_j e-p_j|<1/q_{j+1}. Choose the FIRST denominator
q_j>2M. The preceding denominator is at most2M. Since every partial quotient
is at least1, q_{j+2}>=2q_j, and the explicit partial quotients obey
 a_j<=2(j+1). Thus j=O(log(2+M)) and

    2M<q_j<=C M log(2+M).                               (5)

Subtract2q_j from p_j. Conditions (3) now hold, at EVERY M large enough.
This is not an inference from infinitely many good approximants. The upper
bound on the next denominator bridges every gap between their scales.
The continued-fraction identity and this asymptotic bridge are written
mathematics using the cited primary source; they are not yet formalized
in Lean in this directory.

For the critical experiment choose M=4h/sigma=2/sqrt(sigma). Equations
(4),(5) and sqrt(sigma)log(1/sigma)->0 imply, uniformly over H>=sigma and
Delta<=r/8=sigma^2/8,

    4h<=HM,            2Delta<H/(2q).                   (6)

This is where the all-scale statement is proved. It is specific to the
available quantitative approximation of e; irrationality alone would not
establish (5). The general determinant certificate itself applies to any
real tau satisfying (3).

## 3. Fix a message and an EXACT true target

Take two states with the same complete message and target T_tau=T, and
order s<=s'. Put d=F(s')-F(s). The original F(s)=s+exp(s) gives

    0<=d<=3h,             s'-s<=d.

The signed floor residues (1), including arbitrary common offsets, imply
integers k,l and errors ez,ef of magnitude at most Delta such that

    tau d=Hk+ez,          d=Hl+ef,                        (7)

where l is a multiple of D. Using only l in Z makes the conclusion UNIFORM
in D. Since d>=0 and Delta<H, l>=0. If l>0, then Hl<=3h+Delta<=4h, hence
l<=M. The exact-target relation in (7) gives

    H|k-tau l|=|tau ef-ez|<=2Delta.

This contradicts (4),(6). Therefore l=0, d<=Delta, and s'-s<=Delta.
Every exact-target fiber of every message thus has s-diameter<=Delta.
This is a statement about continuous positive-mass source cells, not an
isolated pair or a discretized replacement of the source. The actual F,
actual floor residues and target equality are used in the checked theorem
RationalFiber.ordered_target_fiber.

## 4. Turn fiber width into a one-message success bound

The experiment is unchanged: L=ln2, (s,v,z) in[0,L]^2 x[0,1], density
exp(s+v)<=4, exact-state cache BEFORE query/noise, one action a(m,t) in[0,1],
Y=v-a s+sigma Z, fresh standard Gaussian, per-query source/noise MSE.
Condition on independent seeds and a complete message m. Its action and
reader f are now fixed. On |Z|<=4 the observation lies in
J=[-L-4sigma,L+4sigma], of length<=10. Change z to T=z-tau F(s), with
Jacobian1. Discard extra message restrictions inside a nonnegative integral.
The exact-target s set has measure at most Delta, and the target success
band |f(y)-T|<=4r has length8r. Bound the source density by4 INSIDE its
original support, then enlarge only the v integral to R. The actual Gaussian
identity is

    integral_R phi_sigma(y-v+a s) dv=1.

Therefore each message contributes at most

    |J| *4*Delta*(8r)<=40r^2                              (8)

to the success event. No common action is imposed across different messages.
This also explains why arbitrary appended labels and nonlinear decoders
cannot evade the bound by splitting a favorable finite pair.

If MSE at tau is at most r^2, Markov and E[Z^2]=1 imply joint success
probability at least7/8. Sum (8) over all messages and average seeds to
obtain (2). The Gaussian nuisance integral and budget algebra were run in
Lean. Tonelli, the source change of variables, measurable fiber assembly,
and global coding-risk implication remain written, as explicitly listed
in VERIFICATION.md.

## 5. A matching code within the family

Set Delta=r/8. Store the FULL integers floor(z/Delta), floor(F(s)/Delta)
and floor(s/h) mod2. There are O(r^-2) messages. A common F-bin confines s
to an interval of diameter at most Delta<h, so its possible anchor indices
are adjacent; their parity recovers the exact anchor. The full integers
recover residues for any prescribed K,D (with H=KDelta>=sigma).
Output the corresponding quantized z-tF for each t, ignoring the permitted
sensor read. Error is at most2Delta=r/4. This establishes matching leading
coefficient1 for the stated family, not just a lower bound on one decoder.

## 6. Actual exp(1), finite-scale kernel certificates

make_certificates.py produces exact rational Taylor intervals and Bezout
identities at r=2^-32,2^-64,2^-128,2^-256. ZExpCertificates.lean proves the
bounds against ACTUAL Real.exp1 using Mathlib's exponential remainder,
then applies (3)--(4) simultaneously to all 1<=n<=M. It checks (6) for all
H>=sigma,Delta<=r/8, not merely for the encoded denominator used by a test.
These finite certificates are stronger than numerical scans, but are NOT
the all-scale proof. The all-scale justification is separately in section2.

## Relation to the approximation suggestion

Using true tau avoids an artificial answer bias. It does not remove the
exact-target fibers in (7). In particular, perturbation estimates that
protect NONZERO approximant projections say nothing about the projections
that were equal before perturbation. APPROXIMATION_AUDIT.md records the
valid gap lemma, the missing zero case, denominator/conjugate costs, and
the distinction between subsequence and full-scale guarantees.
