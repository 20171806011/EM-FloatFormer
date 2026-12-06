# Missing tones can hide exponentially many phase patterns from local closures

Using the nearest three surviving tones, even with the correct unequal-gap
weights, is not enough to compare phases after removing a common offset and
phase ramp. With tones **0, 1, 3, 4**, phases **(1, 1, 1, -1)** appear unchanged
to both local closures, but cannot be explained by any affine phase ramp.
The missing tone creates an exact ambiguity even without measurement noise.

This note computes how many aliases are missed and gives a complete global
comparison. It extends the [two-window comparison](../dec06_two_window_calibration_orbit/README.md)
to a common, fixed subset of nonzero tones. It uses the standard integer
kernel/torus invariant framework, not a claim of new general invariant theory;
see [Bürgisser et al., Polynomial Time Algorithms in Invariant Theory for
Torus Actions](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2021.32).

## Setup and witness

Retain n ordered tones t[0] < ... < t[n-1] on an integer frequency grid.
Compare unit phase ratios u from two windows on those tones after their
stable shared frequency response cancels. Receiver offset and delay act
as u[j] -> a v^t[j] u[j], where a,v have modulus one. Amplitude comparison
still uses adjacent differences of the log magnitudes of Y/X on the retained
tones: a common gain is the only amplitude nuisance in this model.

Write m=n-1, g[i]=t[i]-t[i-1] for i=1,...,m, and w[i]=u[i]/u[i-1].
Eliminating a leaves w[i] -> v^g[i] w[i]. Each local triple gives the
primitive closure w[i]^(g[i+1]/h[i]) / w[i+1]^(g[i]/h[i]), with
h[i]=gcd(g[i],g[i+1]). For the witness, w=(1,1,-1), g=(1,2,1).
Both local closures equal one, but the global closure u[0]u[3]/(u[1]u[2])
is minus one. Its four indices sum with those signs to zero.
In fact knowing u[0]=u[1]=1 already forces a=v=1 for an affine ramp,
so u[3]=-1 directly contradicts that explanation.

## Exact alias count

For m>=2, the integer rows of the local closures have rank m-1.
Their span as a lattice L may be smaller than K={z in Z^m : z dot g=0}.
The number of ramp-inequivalent patterns yielding all local closures one
is the finite index [K:L]:

    gcd(g[1],...,g[m]) * product_{i=2}^{m-1} g[i]
    ------------------------------------------------
              product_{i=1}^{m-1} gcd(g[i],g[i+1])

To see the alias interpretation, interpret w as a character of Z^m.
Having all local closures one means it annihilates L. Two such w differing
by a ramp restrict to the same character of K. Conversely the characters
on K/L extend to such w because K is a primitive sublattice of Z^m and
therefore a direct summand. Characters trivial on K are exactly ramps:
Z^m/K is identified with Z using g divided by its gcd, and every unit
phase has a root of that gcd degree. Thus local aliases modulo the ramp
are precisely characters of K/L, whose number equals [K:L].

For the formula, the row matrix has just two nonzero entries per row.
Deleting column k leaves two triangular blocks. The absolute minor is
the product of g[i+1]/h[i] for i<k times the product of g[i]/h[i] for i>=k,
i.e. g[k] times the common interior product divided by the product of h.
The gcd of these maximal minors is the index in the saturation by Smith
normal form; here that saturation is K. This yields the stated formula.
For gaps 1,k,1,k,...,k,1 with b occurrences of k, it yields k^b exact
aliases. More local checks do not necessarily reduce the ambiguity.

## Complete comparison without phase unwrapping

Set d[j]=t[j]-t[0] for j>=1, D=gcd(d), and choose Bezout integers c[j]
with sum c[j] d[j]=D using the extended Euclidean algorithm. Put r[j]=u[j]/u[0]
and z=product r[j]^c[j]. The signature is the vector r[j]/z^(d[j]/D).
A ramp multiplies z by v^D and leaves the signature fixed. Conversely,
if two signatures agree, their relative r phase is (z'/z)^(d[j]/D).
Any D-th unit root v of z'/z reconstructs the ramp. The first tone then
fixes a. This is an if-and-only-if result, including sparse irregular grids.

A redundant alternative is **all primitive triples anchored at t[0]**.
In r coordinates these rows are the pairwise primitive relations among d[j].
Divide d by D. For any prime p choose a coordinate of this primitive vector
nonzero modulo p. The m-1 pairwise relations from that coordinate to all
others are independent modulo p, by projecting onto the other coordinates:
each has its own nonzero diagonal entry (the pair gcd is not divisible by p).
Thus for every prime some maximal minor is nonzero modulo p. Their gcd
is one, so the anchored relation lattice is saturated and hence complete.

Completeness does not ensure numerical robustness. A phase product with
integer coefficient vector b may amplify bounded angle errors by up to
the sum of |b[j]| times the coordinate error bound. Neither the Bezout
algorithm nor the anchored option is claimed to minimize noise amplification.
Choose the common tone mask without inspecting the answer; using two different
masks changes the comparison. No performance is asserted on unmeasured tones.

## Reproduction and scope

    LEAN=/path/to/lean ./verify.sh

Python standard library: 800 exact minor/gcd comparisons, 800 numerical
ramp invariance checks, 80 exact anchored-saturation cases, and the explicit
four-tone and alternating-gap checks. Lean 4.19.0 at trust 0 verifies seven
integer statements for the counterexample and the three-gap minor algebra;
the general Smith-form argument, circle root step and robustness discussion
are written mathematics, not Lean-checked. No real replay, RF performance,
quantized cache, or energy result is claimed.
