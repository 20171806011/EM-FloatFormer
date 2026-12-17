# A genuinely non-number-field route, and its metric obstruction

After the varying-rational-denominator route, we tested polynomial addresses
in the REAL query tau=e-2. This changes the address coordinates themselves;
it does not keep the old rational residues. It has exact multiplication
closure by shifting coefficients, despite having no finite number field.
The construction is a known additive-combinatorial example; our contribution
here is the explicit audit against covering, Gaussian spacing and cache
accounting, with checked kernels. This RAW single-pattern recipe fails.
The successful finite-translation repair is in TRANSLATED_PATTERN_PROOF.md.

## 1. Exact collisions are possible for a transcendental query

For integers B>=2,m>=1, let

    A={sum_{i=0}^{m-1} a_i tau^i : 0<=a_i<B, a_i integers}.

Transcendence gives |A|=B^m. Projection by tau shifts the coefficient vector,
so |A-tau A|<=(2B-1)^(m+1). With B=2^m this is only a factor
exp(O(sqrt(log|A|))) above |A|. See Conlon--Lim, section1, for the known
construction and matching sumset-growth order. The algebraic shift and
injectivity at a transcendental number were checked in PolynomialAddresses.
This is symbolic cardinality, not a Gaussian distance guarantee.

For example, (z,f)=(tau,1) and(0,0) have the same actual projection0.
Thus "transcendental implies every address pair has a different answer"
is FALSE for genuinely real addresses. Injectivity would require the
address differences to live in an algebraic field, an extra restriction.
The previous number-field argument cannot simply be extrapolated to these
polynomial modules; there is no bounded integer norm over all degrees.

## 2. A broad constant-distortion address proposal is impossible

Consider ANY finite scalar address set A in[0,1] that covers the interval
within w. Let g be a minimum spacing between DISTINCT values of A-tau A.
Coverage gives |A|>=1/(2w); physical packing gives |A-tau A|<=1+2/g.
Conlon--Lim's theorem for the transcendental dilate -tau gives

    |A-tau A|>=|A| exp(c sqrt(log|A|)).

Hence for small w and g<=1,

    w/g >= (1/6) exp(c sqrt(log(1/(2w)))).                (1)

A uniform O(w)-offset, Omega(w)-spaced Cartesian scalar-address construction
therefore cannot work at a fixed transcendental query. This includes
arbitrary non-lattice address sets, not merely our polynomial boxes.
The projection set in this statement is the FULL Cartesian set A-tau A;
message-feasible subsets, clusters of answer diameter O(r), local address
windows, different source-coordinate address sets and non-Cartesian cells
are outside the conclusion. The external sumset theorem is cited, not
pretended to have been re-proved in Lean. Our finite packing/growth reduction
is checked with its growth hypothesis explicit.

Crucially, (1) only forces subpower distortion. Its logarithm is of order
sqrt(log(1/w)), not a positive multiple of log(1/w). It does NOT refute a
leading coefficient7/8 with a larger sublogarithmic correction. It does
rule out copying the fixed-field constant-distortion proof unchanged.

## 3. The raw normalized polynomial boxes are badly distributed

Normalize the full positive box A by its diameter

    R=(B-1)*(1+tau+...+tau^(m-1)),   Abar=A/R subset[0,1].

Its smallest positive point is tau^(m-1)/R. There is a literal empty
interval next to zero, so its covering radius satisfies

    w >= tau^(m-1)/(2R) >= c_tau*(tau/2)^m  (B=2^m).      (2)

On the other hand, the projected set contains Abar and has bounded span,
so its minimum separation is at most

    g <= C/(|A|-1) <= C' 2^(-m^2).                       (3)

These statements concern REAL positions, not just a formal coefficient
box. The endpoint-hole and spacing-sum ingredients were run in Lean.
They explain why small symbolic sumset growth is insufficient here.

For the standard separately packed offset recipe, allow the coarse tangent
scale rho to vary as well. Its full coarse-field budget is at least
(3/2)log2(1/rho)-O(1), and two uniformly quantized offset fields cost at least
2log2(w/r)-O(1). A global nearest-projection guard of that recipe needs
rho<=C g and sigma U<=C g. Combining(2),(3) yields

    b >= log2(1/epsilon)+(3/2)m^2-2c_tau' m-C_tau
      >= log2(1/epsilon)-C_tau''.                        (4)

The completed-square inequality in(4) is checked. Thus the RAW normalized
positive boxes with the global spacing guard and separately packed fields
do not certify a coefficient below1, even when m and the tangent scale
change with precision. This is a budget/guard obstruction for that explicit
recipe. It is not a lower bound for all decoders using polynomial information,
or for entropy-compressed, central-window or clustered variants.

The first-gap argument applies when that raw normalized box is used over
the entire scalar interval, as stated. Moving the bad edge outside the
source and keeping only a central window changes the construction; that
is not a case silently covered by(4). Finite translated windows now provide
a successful, fully counted repair; see the next section.

## 4. The successful repair counts many finite translations

TRANSLATED_PATTERN_PROOF.md resolves the e-2 case with a different use of
polynomial patterns. Each pattern occupies a LOCAL h-scale window and can
have large holes. A finite greedy list of translations covers all local
source grid points; its index is paid for in the message. Projection
collisions form O(r)-wide answer clusters after rounding; the reader need
only recover the cluster, not the two addresses. A three-colour z-block
label prevents remote blocks from creating new near collisions.

This changes the prediction: raw-box global coverage and constant distortion
were unnecessarily strong design requirements. The new code has coefficient
7/8 despite the two obstacles above. The all-scale argument uses a verified
e-specific polynomial measure, not a numerical extrapolation. Neither the
raw-box obstruction nor Conlon--Lim proves a universal cache lower bound.
