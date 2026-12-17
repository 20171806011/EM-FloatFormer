# A late affine recalibration may need the *union* of missing reference digits

**Decision.** For a finite modular sensor register, retaining all old inter-channel contrasts can be sufficient for any shared affine update and for a gain about a co-moving pivot. It can fail for an externally referenced gain on only some channels. In the model below, even with a new reference observation at query time, the exact extra alphabet is determined by the **union** of the digit intervals the different update modes can request. It is not in general the largest individual interval. This is a scoped zero-error result about retained information, not a measured receiver or energy saving.

## What is known and when

Let p be an odd prime, k>=1, Q=p^k, n>=2. Independent register values x_0,...,x_(n-1) range over the full product of Z/QZ; "independent" here means no constraints on inputs, not a probabilistic assumption. Addition, subtraction and multiplication below are modular. Treat these as phase/offset registers or a finite-algebra instrument model, not a saturating amplitude ADC. The encoder sees x once and returns one deterministic fixed-alphabet message, before learning the question. There is no shared scratchpad of old readings.

* An old query requests the signed contrast between any two channels with **no** further side information. Thus the message must identify the complete shape D=(x_j-x_0) for j=1,...,n-1. The fixed-alphabet cost of that alone is Q^(n-1) symbols. A single user need not ask for all contrasts at once.
* Each mode t specifies integers 0<=a_t<=b_t<=k; a named channel h_t for the side reading; a nonempty proper group G_t; a known common intercept C_t on that group; and one signed contrast from a corrected channel i in G_t to an uncorrected one j outside. More such contrast queries in the same mode do not alter the result. The mode and its coefficients are revealed **after** encoding. Its one side read is z=x_(h_t) mod p^a_t: a further trusted, exact *wrapped residue of the old state*. This discloses least-significant digits; it is not a rounded coarse magnitude, nor an independent new physical trajectory. The decoder gets only this actual mode and this value, never a set of would-be anchors from other modes.
* The corrected channels now use x'_i=(1+p^(k-b_t))x_i+C_t; the rest stay unchanged. The new query asks x'_i-x'_j mod Q. The slope is a unit for this odd p, including b_t=k. No unknown unrevealed physical correction is being estimated; unknown here means unknown *when encoding*. Duplicate modes, overlaps, holes, empty intervals a=b and varying h,G,C are allowed.

**Exact message alphabet** (actual bits are the ceiling of its base-2 logarithm):

    Q^(n-1) * p^|U|,      U = union over t of {a_t,...,b_t-1}.

At Q=27, n=2, use modes (0,1),(1,2),(2,3). In isolation, each requires three extra reference states per shape. Prepared before knowing which one arrives, the encoder needs **27** per shape. The whole old-only/one-mode/three-mode alphabets are 27/81/729, i.e. 5/7/10 fixed-length bits. Conversely identical windows cost just once, and two disjoint one-digit windows with a hole cost exactly two trits, not the highest prefix length. Gains about a pivot below need *no* extra digits. A prefix ending at 0 is empty.

## Derivation and nonlinear converse

Write u=x_0 and D_0=0, so x_i=u+D_i. Given D, z reveals exactly u modulo p^a_t by subtracting D_h. The requested contrast equals

    D_i - D_j + C_t + p^(k-b_t)*(u+D_i)   (mod Q).

The last term has the same value on two u precisely when their difference is a multiple of p^b_t. Therefore, given D, the requested number is equivalent in **both** directions to the first b_t low-order digits of u. This holds with wraparound; a decoder can subtract the known constants and divide the canonical multiple of p^(k-b_t) by this factor to recover u mod p^b_t. In particular the synthetic construction is not the claim that every gain change requires an absolute channel value.

For achievability, save D and only the digits indexed by U. For any one mode, stitch together its actual side prefix and the missing digits from the message. The frame origin u need not be stored or reconstructed in full unless U is the whole register.

For the converse, any different shapes must have distinct messages because some original no-side contrast differs. For each shape fix all unused origin digits to zero and vary every digit in U independently. For two different such origins let j be the *lowest* digit where they differ. Since j belongs to U, at least one mode satisfies a_t<=j<b_t. Its single actual side receipt can be identical in the two worlds (same h, same D, same u mod p^a_t); its corrected contrasts must differ. The two origins cannot share a message. This is a clique of size p^|U| for each D, and every pair of different shapes also conflicts. This lower bound is for arbitrary nonlinear encoders and does not pretend the decoder can chain observations across modes. It does not assert that every optimal code assigns messages according to the canonical digit-subvector on all inputs: side information can support other encoders. Removing the old no-side questions, introducing tolerances, changing what the anchor reveals, or restricting feasible x can change the optimum.

**Control.** If all channels undergo the same affine correction, differences simply rescale. If only G is changed but each correction uses x'_i=x_i+p^(k-b_t)(x_i-x_h)+C_t about a named *co-moving raw pivot*, even the cross-group contrasts are functions of D alone: a uniform translation c translates all corrected outputs by c. Under the absolute-origin rule the same translation changes a cross-group answer by p^(k-b_t)c. Rotating the reference in software does not manufacture an external physical reference.

## What is new here, what is standard

The finite register makes the retained shape, exact late residue, and external-vs-co-moving origin operationally different. Once reduced to prefix digits the clique argument is a simple acyclic-side-information/index-coding converse, not a claim of a new general coding bound. See [Bar-Yossef, Birk, Jayram and Kol, *Index Coding with Side Information*](https://research.ibm.com/publications/index-coding-with-side-information). In this repository, [stable-response two-window orbits](https://github.com/20171806011/EM-FloatFormer/tree/research/dec06-two-window-calibration-orbit/research/dec06_two_window_calibration_orbit) concern invariants of two measurements; [late calibration cuts](https://github.com/20171806011/EM-FloatFormer/tree/research/dec08-late-calibration-cut/research/dec08_late_calibration_cut) concern sparse faults and connectivity. Neither problem has this specific late residue/gain menu. No exhaustive literature novelty claim.

## Reproduction and limits

    python3 verify.py > fresh-exact.txt && diff -u EXACT.txt fresh-exact.txt
    lean --version   # Lean 4.19.0, x86_64 Linux
    lean --trust=0 AffineWindows.lean > fresh-lean.txt && diff -u LEAN.txt fresh-lean.txt
    sha256sum -c SHA256SUMS

The eight printed Lean theorems cover digit-window decoding, canonical-code safety, the all-modes collision argument and slice injection for an arbitrary message, multiplication/congruence reduction for all k,b, and the three affine shift identities. The abstract message and shape types are not restricted to linear maps. No sorry, new axioms, or native_decide. The named-anchor reduction to the abstract digit relation, counting finite functions/shapes and turning alphabet sizes into bits are written steps rather than one end-to-end finite-cardinality Lean statement.

The independent CPU fixture starts from actual modular two-channel readings and the actual one receipt for each mode, not the claimed prefix equivalence. It builds all raw same-shape conflict graphs (different shapes conflict by an old query), verifies an exact maximum clique independently of the digit proof, tests a matching explicit coloring/decoder, and checks both controls. Full raw phase pairs: 81, 729 and 625 for the three parameter settings. All 8/64/8 submenus of strictly positive-length windows tested, including the empty menu; 669,120 same-shape pair comparisons and 148,440 one-receipt decoding checks. Abstract theorem also allows zero-length windows. No RF samples, device power, noisy reads, average-case performance, or empirical host interpretation.

