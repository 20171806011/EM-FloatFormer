# M6: three shared linear controls cannot rescue a systematic ten-slot bank

**Exact class exclusion.** Store the seven original source bits (systematically) in seven physical slots, and three more binary summaries in the other slots before learning an arbitrary exact parity query. Allow an arbitrary adaptive reader with at most three addressed bit reads and free computation. If all three summaries jointly factor through a common rank-at-most-three affine projection of the source, **no** encoding answers every query. The summary map after this projection is completely arbitrary. In particular, encrypting or otherwise nonlinearly relabeling three linear checks with an arbitrary 3→3 Boolean map cannot help. Viable systematic codes, if any, must jointly depend on at least four linear controls. This is not a lower bound on arbitrary ten-slot codes, nor is joint control dimension the number of nonlinear output correction directions.

The [linear ten-slot obstruction](https://github.com/20171806011/EM-FloatFormer/commit/d634e6fd85b48f9e7a5bb0902322cbb165c46665) already rules out purely affine summaries; the [global half-agreement test](https://github.com/20171806011/EM-FloatFormer/commit/c72b9e6771f456e8d7c84f28c53aa647b762fb76) already rules out every encoder with an affine hyperplane restriction. Neither excludes all encoders in the class considered here. For example, let the common controls be three independent phase bits and interpret them as `u ∈ GF(8)`. The map `u ↦ u³` is injective and its difference in any nonzero direction a is `a u²+a²u+a³`. This derivative takes distinct values on the four direction-a pairs: equality of two derivative values implies `a(u+v)(u+v+a)=0`, so the underlying pairs are the same. Thus the control map is not affine on any plane. Every five control points contain an affine plane (any fixed nonzero difference partitions the eight points into four pairs, and the ten unordered differences of five points cannot all be distinct among seven nonzero directions); hence no affine fit matches it on more than four control points. Fixing the other four source coordinates proves that this systematic bank passes the prior global cap. The new theorem excludes even such a map, independently of which three linear controls are used.

## A. All surviving lanes are non-affine on the control cube

If the shared projection has rank ≤2, fix a source hyperplane on which it has rank ≤1. Every Boolean function on one bit is affine, so the whole cache is affine there. An affine comparator can match those 64 source words and one on the other side by freely choosing the normal coefficient, contradicting the prior global half-agreement bound.

For rank three denote the controls by c∈F₂³ and the three summary bits by F(c). If their restriction to any control plane is affine, the preimage of the plane is a source hyperplane and the same argument excludes it. A Boolean vector map on a plane is affine iff its four output words XOR to zero. Thus for each nonzero control direction d the four distinct unordered pairs {c,c+d} must have **four different** output differences: two equal differences would give a plane whose total XOR is zero.

If one summary lane were affine, its derivative in this direction would be constant. The other two lanes must then enumerate all four two-bit outputs on the four pairs, so in particular one of those other scalar Boolean functions would have a balanced derivative in **all seven** nonzero directions. This is impossible on three bits: `Profiles.unbalanced3` kernel-checks all 256 possible tables, and `Profiles.balanced4` kernel-checks the four-different-values pigeonhole. (Equivalently, vanishing nonzero autocorrelations would make every unnormalized Walsh square equal eight, not an integer square.)

## B. Find a high query with one or zero candidate raw pairs

Let W be the four-dimensional kernel of the control projection, and restrict all seven raw bit coordinate forms to W. These form a rank-four seven-column dictionary in W*. The finite claim is: **every** such labeled dictionary has a projection p∈W* satisfying three requirements:

1. p is neither zero nor the restriction of any single raw slot;
2. p is the restriction of at most one **unordered pair** of raw slots;
3. at least one full-space lift q of p has raw mask weight ≥4.

To check it, select four independent columns, permute the raw slots and pick a basis in W* so they become 1,2,4,8. The three extras assign each basis coordinate one of eight three-bit row types. Permuting basis axes together with their matching systematic slots preserves XOR membership, physical pair counts, and the full query weight. Sorting the four types leaves C(11,4)=**330** configurations. Enumerate the 128 raw masks for each, count projected doubles by distinct address pairs, and find a weight-at-least-four full witness. Every shape satisfies the claim. Two examples are useful: the projection [1,2,4,8,0,0,0] has a high lift with no raw pair; many full two-read cover dictionaries still have a high lift with a unique raw pair.

## C. Why adaptability cannot evade a necessary raw pair

Take q from B. Every feasible path must read at least one summary: if it read at most three raw bits only, flip an unread active coordinate of q to preserve the entire transcript and reverse the required parity. On any fixed control fiber all summaries are constant, and any reachable path must have a raw address set whose projected linear forms span p. Otherwise translate within W by a vector annihilating those read forms but not p; this preserves the transcript and reverses the answer. Since at most two raw probes remain and p is not zero or a singleton, every path must read exactly the unique raw pair and one summary. If there is no pair, the contradiction is immediate.

The two projected raw forms of the pair are independent (otherwise their XOR could not satisfy B1). Thus the two raw bits can be fixed to zero **while allowing all eight controls**. Before reading a summary, a reader on this patch sees only known zeros; its first summary address is fixed, regardless of c. Its later raw reads, if any, are also fixed zeros. So its output on the patch is a Boolean function of a **single fixed** summary bit. Meanwhile q differs from the parity of the two fixed raw bits by a nonzero linear functional of the controls: their restrictions on W agree, but q has weight at least four. On the patch q therefore equals a nonconstant affine control function. A function of one bit producing a nonconstant output must be that bit or its complement. This forces the designated summary lane to be affine, contradicting A.

## Verification and scope

- `Probe.lean` kernel-checks that matching an addressed transcript leaves the answer unchanged, that a one-summary reader on a patch with fixed raw observations uses the same summary address for every control, that any violating raw path yields a contradiction via a transcript-preserving separator, and that the final nonconstant one-bit output must be a literal of that summary. The affine separation witnesses in W and construction of the control-surjective patch are given in writing. The preceding-round `AffineRadius.lean` is included unchanged as the Lean definitions dependency.
- `Profiles.lean` checks the 256 truth tables and distinct-four-value balance in the kernel and separately **executes** the full 330-profile dictionary enumeration. `verify.py` independently uses explicit raw submask XOR combinations; output counts for the first found witness distinguish 123 shapes with a zero-pair witness and 207 with a one-pair witness (some shapes can have both, so do not interpret these as exclusive intrinsic types). The joint theorem’s case reductions are written, not an end-to-end Lean claim. No `native_decide` or custom axioms are used.
- This result excludes one entire small-control search space, not three arbitrary summaries or the full ten-slot candidate family. It asserts nothing about timings, write costs, analog hardware, energy, or physical receiver performance.

~~~sh
set -euo pipefail
lean --trust=0 -DwarningAsError=true -o AffineRadius.olean AffineRadius.lean >/dev/null
LEAN_PATH=. lean --trust=0 -DwarningAsError=true Probe.lean | cmp - lean-probe-axioms.txt
lean --trust=0 -DwarningAsError=true --run Profiles.lean | cmp - lean-profile-check.txt
python3 -B verify.py | cmp - exact-check.txt
sha256sum -c SHA256SUMS
~~~
