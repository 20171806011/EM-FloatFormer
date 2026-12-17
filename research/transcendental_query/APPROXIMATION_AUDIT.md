# True-query decoding: what approximation proves and what it misses

We followed the suggestion to use the actual t for both action and answer.
Replacing t by q in the OUTPUT would introduce the separate bias
(t-q)F(s), normally requiring O(r) accuracy. That extra bias is unnecessary
when actual t is used. It is not used in our negative theorem.

## The valid perturbation lemma

For candidate differences x=Delta zq, y=Delta fq, and approximant alpha,

    |(x-t y)-(x-alpha y)|=|t-alpha| |y|.

If the approximant projection is nonzero and has gap at least g0, and
|y|<=A, the TRUE projection has gap at least g0-eta A, eta=|t-alpha|.
Thus its Gaussian guard only needs eta A<g0-2E, not eta A<=r/8.
For a field code, g0=H/P, E is the tangent deterministic error plus the
Gaussian guard and quantization error. Within a known anchor, A can be
O(h), rather than the full target range O(1). The correct inequality is

    H/P > 2E+eta A.                                     (1)

These exact identities and inequalities were run in Approximation.lean.

## The essential zero-projection case

If x=alpha y, (1) says nothing: the true difference is (alpha-t)y. It can
lie between2r and the noise scale even if EVERY nonzero approximant gap
passes (1). A two-candidate algebraic counterexample is checked in Lean;
it is only a logical counterexample to the gap implication, not a claim
about continuous-source risk. RATIONAL_BARRIER.md supplies the actual
continuous-source argument, allowing arbitrary actions and readers.

A valid extension must either prove there are no such collisions in the
FEASIBLE message cell, keep their true target diameter O(r), resolve them
with another counted label, or analyze a decoder that exploits further
cell information. Declaring all equal approximant projections identical
answers is invalid once t changes. This is why using real t, by itself,
does not repair the rational quotient experiment.

## Denominator and nonprimary embeddings

For a fixed number field K of degree d, an approximant alpha in K with
D alpha integral and nonprimary product

    P=max over queries product_{j!=0}(1+|alpha_j|)^(w_j)

has the previous asymmetric quotient alphabet upper bound

    C_K D^d (H/r)^2 sigma^(-3/2).

Its unperturbed separation is H/P. Choosing H on the order of sigma U P
therefore costs d log2 D+2 log2 P, in addition to the7/8 term and logarithmic
noise guard. Approximation must be assessed AFTER that amplification. For
changing K, the integral-basis covering constants C_K also change and may
carry a precision exponent; fixed-degree alone does not make them free.
Complex embeddings have weight2. H remains an external scale and is never
conjugated. This audit does not assert a converse for general field
approximants; it identifies the information a positive construction needs.

For rational alpha=p/q, there are no nonprimary embeddings (P=1,d=1),
and D divisible by2q supports0,1/2,1,alpha. Distinct unperturbed projections
are H-spaced, but a source-feasible alias with Delta fq=DHn,
Delta zq=DpHn/q has zero alpha projection and true target change
(alpha-t)DHn. Its local span can be O(eta h). The family theorem shows
that all choices of D and refinements retaining these varying modular
coordinates still have coefficient1 for e-2. It does not require an
optimality claim about the chosen rational approximants.

## Subsequence versus every scale

Infinitely many accurate approximants alone would only support a precision
subsequence, unless both adjacent denominator growth AND all code constants
are controlled. The finite numerical runs at r=2^-64,2^-96,2^-128 establish
neither type of asymptotic upper theorem. Likewise, the four exact Lean
exp certificates are finite-scale statements, not a density-of-scales claim.

The ALL-SCALE rational-family converse has a separate justification:
the first e-convergent denominator above2M is O(M log M). That supplies
certificates for every M, hence every sufficiently small r. The separate finite-translation construction in TRANSLATED_PATTERN_PROOF.md
now gives the unrestricted all-scale coefficient7/8; it uses actual e-2
polynomial patterns and does not depend on rational approximants.

## Actual diagnostic entry point

check_rational_codec.py encodes the original continuous source first, then
reveals one of0,1/2,1,p/q,e-2, performs exactly one action a=t and decodes
using the actual t. It enumerates only anchor-feasible F aliases and chooses
the best z alias for each, so an absent common period is NOT treated as a
failure criterion. At r powers64,96,128 it uses p/q=5/7,28/39,51/71.
All288 rational-query outputs had absolute error below r/4. Of72 actual
transcendental-query outputs,53 exceeded r. These are diagnostic failures
of this explicit nearest reader, not estimates of the best possible MSE.
The arbitrary-reader conclusion rests on the family proof. The conservative
fixed-bit upper counts140,199,256 do not certify a finite-scale saving
against128,192,256; no empirical slope is fitted from them.
