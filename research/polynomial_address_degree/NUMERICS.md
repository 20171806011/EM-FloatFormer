# What the full-Gaussian computation actually evaluates

The deployed code path in check_reader.py is
encode(s,v,z) -> Message(anchor,w_index,residue_a,residue_b) -> reveal t ->
Reader(Message,t,Public) -> ONE World.observe(a,Z) -> Reader(y).
Reader never receives a true state or a true alias number. It fixes all
frequencies, phases and polynomial coefficients before y; its evaluation
is a finite Horner polynomial. The trigonometric reference is a separate
function and is not the deployed answer. No clipping occurs.

## Exact degree certificate

For the diagnostic r=2^(-k), k even, put D=2^k, sigma^2=1/D. Since
1/2<=ln 2<=1,

    floor(sqrt(7+2k)) <= U <= ceil(sqrt(2(7+2k))).

The code uses u0=floor(sqrt(7+2k)), and u1=floor(sqrt(2(7+2k)))+1
(a harmless strict upper bound even at a square). Hbar=4(sigma+r)+12sigma u1
is a rational upper bound on the ORIGINAL H, not a replacement cache period.
It selects J with 2Hbar(2J+1)2^(-J)<=r/16. Because pi<4 and c<=3,
all actual observation frequencies obey lambda<=Omega=ceil(2J/(sigma u0)).
A0=ceil(1+2Hbar J) bounds the amplitude sum with slack.

Let M_j=E(1+sigma Z)^j. The actual Gaussian recurrence is
M_(j+2)=M_(j+1)+(j+1)M_j/D, M0=M1=1. Write
M_j=a_j/D^floor(j/2). Its exact INTEGER recursion is

    a_(2n)=D a_(2n-1)+(2n-1)a_(2n-2),
    a_(2n+1)=a_(2n)+2n a_(2n-1).

For the first tested multiple n of 32 satisfying

    256 A0^2 D^2 Omega^(2n) a_(2n) <= D^n (n!)^2,          (N1)

the global Taylor L2 error is at most r/(16 A0). All quantities in (N1)
are arbitrary-precision Python integers; the comparison involves no
floating tolerance, sampled noise or truncated quadrature. Bit lengths and
SHA-256 of both integer sides are recorded for independent regeneration.
The integer comparison is executed Python, not a giant Lean numeral proof.
The recurrence is separately checked against the actual Lean Gaussian law.

At k=14, J=25, Omega=1280, A0=45, n=4192 and degree=4191. These are
sufficient construction parameters; no finite-scale degree optimality is
claimed. Hbar=3585/4096<=1 verifies the analytic tail condition exactly.
The cache itself still uses its inherited real H and K=ceil(8H/r).

## Full Gaussian polynomial risk, without a tail cutoff

For each diagnostic source point the analyst knows mu=v-ts and T. This
knowledge is used ONLY to evaluate risk, not by Reader. For the raw
polynomial p, expand p(mu+sigma Z)-T in probabilists' Hermite polynomials:

    p(mu+sigma Z)-T = sum[j=0..n-1] h_j He_j(Z),
    MSE = sum[j=0..n-1] j! h_j^2.                          (N2)

The implemented coefficients use

    h_j=E[(d/dZ)^j(p(mu+sigma Z)-T)]/j!.

For a truncated exponential, let
S_l(lambda)=sum[k=0..l] (i lambda)^k E[(mu+sigma Z)^k]/k!.
Its jth Hermite coefficient is
(i lambda sigma)^j S_(n-1-j)(lambda)/j!. Each shifted moment is computed
by the exact-law recurrence (evaluated numerically at high MP precision).
The linear part contributes A+c mu-T to h0 and c sigma to h1. All n=4192
energies are summed. There is NO integration interval, tail cutoff,
Monte Carlo or dropped high-order energy.

For completeness, the finite identity follows from
E[exp(sZ-s^2/2)exp(tZ-t^2/2)]=exp(st): coefficient comparison gives
E He_j He_l=j! times the Kronecker delta. Repeated Gaussian integration
by parts gives E[p He_j]=E[p^(j)]. Applied to finite polynomials this
requires only finite Gaussian moments. This Hermite basis assembly is a
written identity, not yet compiled here; the moment recurrence and the
inherited single-step Stein theorem are actual kernel results.
check_moment_identity.py independently compares the complete raw-moment
quadratic form with the complete Hermite sum using exact rational arithmetic
on 160 cases of degrees 0,1,2,3,5,8,12,16. This is a regression, not a proof
for all degrees.

## Observed result and limits

At r=2^-14, nine source/query cases (boundary and interior states, all
three queries) and 27 actual single-read evaluations passed at 900 decimal
digits. The largest complete-Gaussian conditional MSE/epsilon was
0.05603288885204667132859776186486817799981. The large-mean boundary case
was rerun at 1100 digits, agreeing in all 40 reported risk digits. This
checks catastrophic-cancellation sensitivity in the numerical calculation;
it is not an interval-arithmetic certificate for every displayed decimal.
The exact degree certificate plus the uniform written risk bound supplies
the all-source guarantee, not extrapolation from these nine cases.

No real RF recording, learned host, hardware timing, finite-precision weight
storage or minimal arithmetic-operation count is tested. Polynomial degree
is the sole new reader complexity budget in this stage.

## Repeated-cache orbit regression (lower-bound follow-up)

check_orbits.py imports the actual encode and World implementations, fixes
(s,W) in the proof's positive-volume box and enumerates the admissible
z-translations by 2H. At r=2^-32 and 2^-40, 36 distinct orbit examples
contained 37,152 aliases; every complete message was unchanged. Five
actions, including both endpoints, gave 185,760 separate one-read runs.
At 100 decimal digits the largest sensor-difference residual was about
6.26e-102, with all tested signed-floor coordinates away from ties.
Each test world is a separate protocol run; the reader is not given five
observations. No polynomial or risk is estimated in this diagnostic.

These finite high-precision checks target formula/sign/endpoint errors.
They do not establish positive source mass or the degree lower bound;
the three-dimensional integral and root argument are in ORBIT_LOWER.md,
with the compiled-core boundary stated there and in VERIFICATION.md.
