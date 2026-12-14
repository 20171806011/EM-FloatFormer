# From a yes/no memory threshold to a uniform quantitative invariant

Written extension of ACTIVE.md. This is a separate derivation, **not**
a Lean claim. Use the same old-task alphabet, query, two independent
conditional observations, expected extra-read cap per record and query,
finite continuation register, and 0<ρ<1. Let

    ψρ(t) = max_{|h|≤1} (2th−ρh²)
          = t²/ρ if |t|≤ρ, else 2|t|−ρ,
    Hρ,K  = max_P min_{q,π} E_{u~π,M~P}[ψρ(E[x|M])].

Here x=q(u), π ranges over all priors on the finite old-record alphabet
with q fixed, and P is a single K-label old encoder. Zero-mass labels
contribute zero. This invariant involves neither the live policy nor
the live resource cap. For each P,q the equivalent score is

    max_{|g(m)|≤1} min_u E[2x g(M)−ρ g(M)² | u].

Indeed, finite-dimensional convex-concave minimax exchanges the prior
and the bounded cue, then maximization is pointwise by label. Optimize
a different cue for each revealed q but the same P for all q. Continuity
and compactness give attainment.

**Theorem.** Uniformly over all K, finite tasks, 0<ρ<1, r≥1 and 0≤b≤1,

    Hρ,K / 36   ≤   V − R*_K   ≤   2 Hρ,K.

Thus the gain over the best sensing-only *binary* benchmark V has the
same order as a clipped quadratic separation, including its dependence
on the sensing slope. This is a two-sided bound, not an exact optimizer
for arbitrary K. It sharpens the potential margin-square versus linear
gap. V is defined even if every predicate is constant.

## Attainment side

Take a maximizing old code and cues g. At each (u,q) write z0=x E g,
w0=E g². Then 2z0−ρw0≥Hρ,K≥0, in particular z0≥0. In ACTIVE.md (4)
choose t=g/2 when s≤1/2. The expected continuation s(1−ρz0/2)
is feasible, and the gain is ≥(3z0−ρw0)/16≥Hρ,K/16. When s>1/2,
in (5) take t_j=g(1−μ_j²)/2. The gain is

    s(A z0/4−ρ B w0/16) ≥ s B (2z0−ρw0)/8 ≥ Hρ,K/36,

where A≥B≥4/9 as there. No prior or true record enters a live decision.

## Converse: stability of priced sensing under a signed prior

Fix any old encoder. Pick a minimizing q and prior. Condition on a label of
positive mass; denote θ=E[x|M]. Let Cθ be conditional error plus λ times
(conditional request probability minus b), with λ from ACTIVE.md. We show
for **every** live policy

    V−Cθ ≤ 2 ψρ(θ).                                              (6)

Then average over the labels. The prior-averaged request cost is ≤b by
the per-record constraints, so the prior error ≥ E Cθ ≥ V−2 Hρ,K.
The worst-case error is at least that much.

If |θ|≥ρ, compare the *same policy* with its fair-prior cost ≥V.
The gain is at most (1+λ)|θ|/2≤|θ|≤ψρ(θ) since each truth costs at
most 1+λ before subtracting λb. For 1/2<|θ|<ρ the crude V+λb≤1/2
suffices. It remains to prove V−Cθ ≤ 2θ²/ρ for |θ|≤1/2.

Replace each second response by its optimal threshold of uniform mean h,
which does not increase either truth's error. At first receipt y a port
with terminal mean h and charge k=λ for a live port, k=0 for a stop,
has twice-reward line A+ρ y B, i.e.

    A=θ h + ρ(1−h²)/2 − 2k,
    B=h + θρ(1−h²)/2 − 2θk.

Integrate its selected line against dy/2; Cθ is one half of one minus
that integral, less λb. **The slope price is necessary:** asymmetric
stopping changes the request probability under a tilted prior.
The two immediate actions have h=±1. Among live ports B is increasing in h.

If B>1 for a live port, then θ<0 and δ=1−h<2|θ|λ. Its advantage over
the positive stop is maximized at y=1 and there equals

    −δ(θ+ρ)+(1+θρ)ρ(1−h²)/2−2λ(1+θρ)
    ≤ |θ|(1−ρ²)δ−2λ(1−|θ|ρ) ≤ 0.

Here |θ|≤1/2. The opposite extreme follows by sign reversal. Replace
such ports by stops. At fixed new masses sort the lines by B, putting the
negative and positive stops first and last (ties arbitrary). This improves
the priced objective by rearrangement; it need not preserve the original
read cap, which is why the argument uses a price. The sorted live order
is by h; removed zero-mass ports can be padded back.

For this sorted rule use the symbols of ACTIVE.md: middle mass z, center
c, cell means μ_j, masses t_j, and terminal means h_j. Write α=1−z,
D=1−s, a=s/r≤D, a≤1/2. Decompose (2) into

    L=X+Y+Z+J,
    X=α c²,                        Y=Σt_j(h_j−μ_j)²,
    Z=(z−s)²(D−(z−s)/3),          J=Σ(t_j−a)²(t_j+2a)/3.

Integrating the lines gives the exact identity

    Cθ−V=ρ L/4−θ T/2,
    T=−c+Σ t_j[h_j+ρ² μ_j(1−h_j²)/2]−2λρ z c.

Claim T²≤8L. First, replacing h_j by μ_j changes T by at most
2√Y by Cauchy and the derivative bound 2. Second, integration of y³
over the middle band yields Σt_j μ_j³=z c³+z³c−Σ t_j³μ_j.
Using λ=ρ(D²−a²)/4 the remaining expression is

    U = −α c + ρ² z c [1−c²−z²+2a²−D²]/2,
    plus W = (ρ²/2) Σ t_j μ_j(t_j²−a²).

Since |c|≤α and 0≤1−c²−z²≤2α, the portion before 2a²−D² in U has
absolute value at most α|c|. Also |2a²−D²|≤D². Thus

    |U| ≤ α|c| + D² |c|/2
        ≤ (3/2)√X + √(3/8)√Z,

using D≤α+|z−s| and Z≥(2/3)D(z−s)². Cauchy gives

    W² ≤ (3J/4) Σ t_j² μ_j² (t_j+a)²/(t_j+2a) ≤ J,

with 0/0 terms set to zero. The last ratio is t_j+a²/(t_j+2a)
≤t_j+a/2≤5/4, and Σ t_j²≤1. A final Cauchy inequality gives
T²≤(9/4+3/8+1+4)L<8L for L>0 and equality at zero when L=0.
Completing the square in √L now gives V−Cθ≤2θ²/ρ. All replacements
could only have helped the tilted controller, proving (6).

## Replay and limits

Use 'python3 -B hub.py | diff -u hub.json -' with Python 3.11+.
The seeded rational arithmetic checks 4,608 mixtures, including 532
price-dominated port occurrences, the slope ordering, cubic identity and
inequalities. This is a falsification check, not an inference from sampled
cases. The proof relies on the specific affine pair and the two-receipt
contract; it does not assert these constants for arbitrary channels or
unlimited stopping. Quantized controllers with arbitrary slopes require
the slack or comparator accounting in TRANSFER.md.
