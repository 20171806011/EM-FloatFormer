# Matching degree exponent for this preserved cache

This follow-up starts after the published upper-bound milestone
7d33f8454083c996d727430b4202b43741ec0e8c. It concerns EXACTLY the inherited
tau=1/2 tangent plus two-residue cache, without refinements or relabelled
subcells carrying new source information. The encoder itself is not
optimized in this theorem. Actions and raw polynomial coefficients may
still be chosen arbitrarily from each COMPLETE message, query and allowed
independent pre-read seed. They need not use the upper construction's a=t. As in the inherited model,
actions and coefficients are measurable functions of the available message,
query and independent pre-read seeds; the degree bound is uniform.

## Result, precise scope, and changed interpretation

For sufficiently small r at sigma=sqrt(r), any such reader of uniformly
bounded degree d>=1 and original source MSE <=r^2 must satisfy

    d >= 1/(48 H), H=4(sigma+r)+12sigma sqrt(2ln(128/r^2)). (L1)

Together with UPPER_BOUND.md this yields, for the minimum feasible degree
D_cache(epsilon) of this FIXED cache and the three questions,

    c epsilon^(-1/4)/sqrt(log(1/epsilon))
      <= D_cache(epsilon)
      <= C epsilon^(-1/4)sqrt(log(1/epsilon)),              (L2)
    lim log D_cache(epsilon)/log(1/epsilon) = 1/4.          (L3)

Existence of some finite degree follows from the explicit upper construction;
well-ordering then makes the minimum well-defined. The squeeze proves the
limit, rather than treating one-sided bounds as proof of its existence.
The logarithmic factors have NOT been matched.

New fact: this original address code saves cache bits but forces a reader
to traverse an increasing number of flat answer regions. Excluded: its
polynomial degree can attain the general-encoder exponent 1/8. Still open:
can a jointly redesigned 7/8 cache and reader lower that exponent? The
previous general-encoder lower bound remains 1/8, not 1/4. This is NOT a
new lower bound for every encoder, all nonlinear readers or continuum cost.

## 1. Positive-volume source coordinates and exact cache orbits

For each s and its existing anchor, write c=1+exp(s0) in [2,3]. Change
coordinates from (s,v,z) to (s,w,z) with w=z-cv. At fixed s the affine
Jacobian is 1/c, so the original density becomes

    rho(s,w,z)=exp(s+(z-w)/c)/c.

Use the genuine three-dimensional box

    E: 0<=s<=L, -1/4<=w<=0, 1/4<=z<=3/4, L=ln 2.

Throughout E, v=(z-w)/c lies in [1/12,1/2], hence inside [0,L]. The
transformed density satisfies 1/3<=rho<=2. The actual box volume is L/8,
so its original source probability is at least L/24. This is not a
single-orbit or measure-zero-axis argument. Anchor boundaries are finitely
many s-values at every precision; alternatively perform the affine v-change
for each fixed s, which needs no joint differentiability of c(s).

For fixed s,w, the translation

    z' = z+2H j, v'=v+2H j/c, j integer,                 (L4)

preserves the exact w and anchor. The quantized half-coordinates A=z/2,
B=(z-F(s))/2 both increase by H j. Since Delta=H/K with integer K,
their signed floor indices increase by K j and both residues are unchanged.
The quantized W label is unchanged as well. Thus every admissible member
of (L4) has the SAME COMPLETE cached message. No new tag, alternate action
per state, or missing fine digit is allowed on this orbit.

For ANY action a picked for this message at question t=0,

    mu_j=v_j-a s,  mu_j-mu_i=(z_j-z_i)/c.                (L5)

The action cancels from the differences, even for a=0, a=1, equal actions
or precision-dependent choices. The target T0=z changes by the full z-gap.
Independent pre-read seeds are fixed while taking this orbit argument and
averaged afterward. No seed is assumed to satisfy the original risk promise.

## 2. Low source risk forces many good orbit points

For the raw polynomial p selected at t=0, q(mu)=E p(mu+sigma Z) has degree
<=d. The inherited actual Gaussian Stein/projection inequality gives

    conditional risk >= (q(mu)-z)^2+sigma^2 q'(mu)^2.

Define good states by |q(mu)-z|<=H/4 and |q'(mu)|<=1/4. Markov under the
original source and allowed seeds gives global bad probability at most

    16r^2/H^2+16r^2/sigma^2 <=32r,                       (L6)

because H>=sigma and sigma^2=r. For 32r<=L/48, the good source/seed mass
inside E is therefore at least L/48. This event does not require the
stronger O(r) bias cutoff; the scale H is precisely what the repeated cache
structure supplies. It is a necessary event, not a sufficient risk test.

## 3. One actual polynomial can serve at most d good points on an orbit

Fix s,w, the residue phase and seeds; the message is then fixed. List any
n_good distinct good orbit points in increasing z (equivalently mu).
Between any consecutive selected points x<y, their z gap is >=2H.
Writing z_y-z_x=c(y-x), the two H/4 bias errors imply

    q(y)-q(x) >= c(y-x)-H/2 >=(3/2)(y-x).                (L7)

The mean value theorem gives a point inside (x,y) with q'>=3/2.
At x, goodness implies q'(x)<=1/4. By continuity, the polynomial
q'-1/2 has a root STRICTLY inside (x,y). These gap intervals are disjoint,
so n_good-1 distinct roots are obtained. The level polynomial is nonzero
whenever there is a good point, since q'(x)<=1/4. Its degree is at most
d-1; thus n_good<=d. This works for an arbitrary subset of good aliases,
not only adjacent integer indices or balanced occupied boxes.

OrbitLower.lean checks the ACTUAL mean-value and intermediate-value
construction of the roots, their strict ordering and polynomial root count.
It does not merely assume a bound on the number of flat regions. Cache
translation, signed-floor residues, positive box volume, transformed-density
bounds and the secant arithmetic are also checked.

## 4. Integrate the orbit bound under the original continuous source

Write z=1/4+rho+2H j with 0<=rho<2H and retain the finitely many j>=0
whose z belongs to [1/4,3/4]. Ordinary decomposition of Lebesgue integration
into translates gives

    integral_E 1_good ds dw dz
      = integral_(s,w,rho) number_of_good_aliases ds dw drho
      <= d * L*(1/4)*(2H).

The endpoint tie sets have measure zero. There is no pairing counted many
times: every z has a unique half-open phase and integer index. The actual
assignment cannot break the orbit because it is precisely the FIXED cache
whose invariance was checked in (L4). Multiplying by rho(s,w,z)<=2,

    good source mass in E <= L H d.                     (L8)

Integrate seeds, combine L/48<=good mass with (L8), and cancel L>0.
This proves (L1). It uses the SINGLE common query t=0 for positive source
mass, not a different difficult query for each message. Neither a regular
cell shape, balanced masses, positive action gap nor an extra read appears.

## 5. Formal and written boundary

The full theorem is a written original-source proof with actually compiled
core lemmas. Formal coverage includes the signed cache-translation algebra,
source-coordinate bounds and actual box volume, actual MVT/IVT root creation,
finite ordered good-point count, and the final risk/mass arithmetic.
The inherited actual Gaussian Stein law was already checked and is reused.

Still written: polynomial smoothing/derivative assembly (inherited);
the complete encoder tuple's invariance assembled from the checked coordinate
and floor lemmas; the per-s affine source change of variables; Markov;
measurable half-open phase disintegration with finite alias sum; seed
averaging; and the asymptotic limit. No compiled lemma with an assumed
mass bound is described as proving the operational mass bound itself.
The original source remains continuous; finite orbit diagnostics are
regressions, not substitutes for Section 4.

## 6. Failure modes kept distinct

A constant reader with a larger direct-target cache is no counterexample:
it changes the fixed cache and its bit budget. A clipped polynomial or
Y-dependent coefficient changes the reader class. A cache refinement that
splits the orbit invalidates (L4) and must count those extra labels. A
completely different 7/8 encoder is OUTSIDE this lower bound even if it
has the same message count. These are useful directions, not prohibited
possibilities. The next task should test joint cache/reader design, not
claim this one code has settled it.
