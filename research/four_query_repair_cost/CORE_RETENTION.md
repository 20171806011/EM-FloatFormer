# A stronger result: rewriting W alone cannot beat coefficient one

## New fact, excluded intuition, next fork

After the appended-label milestone was published, the converse was extended
to any complete message that determines only the old anchor and two fine
residues. The W field may be discarded, coarsened, replaced or jointly
encoded with arbitrary other state information. The message can still
choose any one action and measurable reader. This broader class obeys

    b_core(epsilon)=log2(1/epsilon)+O(1)                  (C1)

for the four questions, on the original critical path. The upper code
below actually serves all real questions. This is again a written
operational theorem with checked kernels, not an end-to-end Lean theorem.

Excluded: savings come solely from rewriting the W field while retaining
the same anchor and residue information. Any successful encoder below
coefficient one must stop determining at least one part of that core.
This remains a restricted encoder theorem, not the all-code conjecture.

## 1. Retention means recoverability, not separate bit fields

Define R(x)=(floor(s/h), floor(A/Delta) mod K, floor(Bcoord/Delta) mod K)
with exactly the parameters in REPAIR_COST_PROOF.md. Consider any finite
message E(x) for which some deterministic map recovers R(x) from E(x).
It need not explicitly concatenate these fields. Arbitrary measurable
partitions, lossless compression, new v information and independent seeds
are allowed. For each fixed seed, the recoverability requirement holds
and each message determines one core value. Every full old-cache refinement
is a special case, but W is no longer required.

## 2. Integrate the nuisance coordinate instead of bounding its bin

Fix a complete message e, its action a, readout f(y), and core value.
For each exact target T, the feasible s set still has diameter <=4Delta
by the new target-fiber theorem. No property of W was used there.
The one-message success integral is bounded as follows:

1. Restrict y to J=[-L-4sigma,L+4sigma] on |Z|<=4.
2. Replace the original density exp(s+v) by its upper bound 4 INSIDE the
   original compact source. Discard the extra complete-message constraints.
3. Only AFTER that density bound, enlarge the v integration to all real v.
   For each fixed s,y,a the actual Gaussian identity is

       integral_R phi_sigma(y-v+a s) dv = 1.             (C2)

   This is a nonnegative upper bound on an integral, not a change of source
   model. Extending exp(s+v) itself beyond the source would be invalid.
4. The target band has length 8r; the s set at each T has length <=4Delta.

Consequently every complete message contributes at most

    |J| *4*(4Delta)*(8r) <=160r^2.                       (C3)

Its own action stays fixed throughout its integral; distinct messages may
choose different actions. The same 7/8 global success event as before gives
N>=7/(1280r^2), proving b>=2log2(1/r)-C. Randomized protocols follow by
seed averaging with the recoverability condition imposed seedwise.

ZCoreRetention.lean checks the actual reflected Gaussian PDF identity,
its full nuisance-coordinate integral equal to one, and the probability
budget algebra. Fubini, density domination, the complete source-integral
assembly and global risk implication remain written.

## 3. A matching O(1)-accurate upper bound that retains the core

Store the FULL two integers jA=floor(A/Delta), jB=floor(Bcoord/Delta),
and one additional bit floor(s/h) mod 2. This ignores v and the observation.
Since K=ceil(8H/r) and H>=r,

    r/9<=Delta<=r/8.

Both target coordinates have bounded ranges, so the two full integers
have O(r^-2) possible pairs. The parity multiplies that by at most two.
The residues are directly recoverable modulo K. Why is the old anchor
also recoverable exactly, despite the quantization?

Two states with the same jA,jB have |F(s')-F(s)|<=4Delta and hence
|s'-s|<=4Delta<=h. Their anchor indices differ by at most one. Equal
parity therefore forces the anchor indices to coincide. This proves that
the stored message determines the core, including boundary cases; it is
not an assumption that rounding determines s exactly. The exact floor,
expansion and integer-parity argument is kernel checked.

For every real t in [0,1], output

    2(1-t)Delta*jA +2t Delta*jB.

Its absolute error is <=2Delta<=r/4 by the already checked convex
quantization inequality. Thus this core-retaining code uses
2log2(1/r)+O(1) bits with risk <=r^2/16, proving the upper half of (C1).
The one-reading protocol may simply ignore its allowed observation.

## 4. Consequences for the next encoder search

The exact appended coefficient 1/8 is not just a limitation of choosing
an anchor-refinement label. Even repacking all W-related information cannot
beat total coefficient one if this core remains recoverable. The next
useful construction must merge states with different old anchors or
residues, or use different coordinates/periods so the present target-fiber
bound no longer follows. A different cache can still defeat the unrestricted
four-question coefficient-1 conjecture; no reduction from all encoders
to this core-retaining class has been shown.
