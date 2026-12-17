# When repeated clock references buy accuracy, and when only old memory helps

Can repeated noisy measurements substitute for a finer cache of an old phase? At generous circle size, bounded bridge error subtracts exactly its radius from the coding tolerance; repeating a common bias does not remove it. At a sharp wraparound boundary there is a different phenomenon. A strict majority of good reports can leave **three** clock offsets possible, and it matters which end gets the larger message. This is a worst-case theorem about a receiver and an independent clock reference, not a measurement of hardware noise.

## Model

Old phase x and later bridge offset y vary freely in the integer circle Z/M. The old encoder sees only x and sends one of C messages. The bridge encoder sees only the tuple z of q≥1 later phase readings and sends one of D messages. At least q−f readings have circular distance at most e from y; the other f can be arbitrary. There is no independence assumption on the errors, genuine or corrupted. Encoders are deterministic, separate, noninteractive and have no additional input. The decoder must estimate x+y to within r integer ticks for **every** allowed triple (x,y,z). C,D≥1 and e,r≥0 are integers; unused messages are allowed. For a tuple z, V(z) is the set of offsets compatible with its reports; tuples with empty V impose no constraint.

The [earlier exact separate-encoder theorem](https://github.com/20171806011/EM-FloatFormer/blob/cf7591b333aeb7924f198411aa960bba2678c790/research/dec09_clock_bits/README.md) is for a bridge which observes y exactly.

## 1. Exact bridge reduction and the robust regime

Suppose 2r+1<M. If either **q>2f and M>6e**, or **q>3f and M>4e**, a protocol exists if and only if

    r ≥ e   and   ceil(M/C) + ceil(M/D) ≤ 2(r−e)+2.

If 2r+1≥M the whole circle is accepted and C=D=1 suffices, irrespective of the parameters.

**Necessity, without any majority assumption.** Limit the adversary to diagonal tuples (z,…,z). Every true y=z+v with −e≤v≤e is possible. Therefore, for every pair x,z, the entire interval x+z+[-e,e] must fit into the fixed decoder answer arc. Eroding a proper arc of 2r+1 ticks by this interval leaves no center if r<e, and otherwise the concentric radius-(r−e) arc. To see this even near wrap, translate the arc to [0,2r] and reduce the center to 0≤u<M. The zero shift requires u≤2r. If u<e, the permitted shift −u−1 reaches M−1; if u>2r−e, the permitted shift 2r+1−u reaches 2r+1. Both are excluded. Conversely every center e≤u≤2r−e survives all shifts. Hence the original encoders on x and the diagonal z give an exact-input protocol of tolerance r−e. The earlier theorem supplies the stated ceiling lower bound. In particular repeated identical, correlated bias creates a floor which even unlimited memory cannot remove.

**A sufficient condition.** If each nonempty V fits in some radius-e ball, the bridge computes its center t (use the smallest valid representative to break ties). It encodes t using the old exact-input protocol at tolerance r−e. The triangle inequality gives the desired r. The estimator uses neither the true y nor the old x.

**Why the condition holds.** With q>2f, any two feasible centers have one good report in common, so their circular distance is ≤2e. Anchor the lifted coordinates at one center, 0. For M>4e all have unique short lifts in [-2e,2e]; let the extreme lifts be a≤0≤b. If M>6e then b−a≤4e<M−2e; since a,b have circular distance ≤2e, necessarily b−a≤2e. If instead q>3f, the three centers 0,a,b share one good report by counting the union of their bad indices. Lift this report t within e of 0. Each difference a−t,b−t is ≤3e in absolute value and is circularly within e. Since M>4e, neither can obtain that bound via the long way around. Thus a,b both lie within e of t. In either case the entire feasible set has a center at integer precision, for example the residue of a+e in the anchored coordinates.

At M=256, r=4, q=3, f=1, a noiseless bridge admits minimum 12-bit allocations (5,7), (6,6), (7,5) in (old,bridge) order. At e=1 only (6,6) remains at that same total.

## 2. Sharp majority obstruction and its entire message frontier at the error floor

Let e≥1, **M=6e** and **2f<q≤3f**. With unlimited messages, the optimal worst-case error is **2e**. At that exact tolerance r=2e, the full finite-message frontier is

    (C ≥ 6e and D ≥ 2e)   or   (C ≥ 4e and D ≥ 6e).

This is an alphabet-size statement, not a bit-count formula without rounding. For e=1 it says (C,D)=(6,2) works but (2,6) does not: the two ends of the reference are not interchangeable. If one more reading raises q from 3 to 4 at fixed f=e=1 and M=6, the optimal unlimited-message error drops from two ticks to one. No improvement with repeat count is claimed for independent stochastic noise, which is a different model.

**What V can look like.** Any feasible set has pairwise distances ≤2e. Anchor at zero and lift as above. A span exceeding 2e must be at least 4e for its extremal pair to be close around the back of the circle. Since 4e is the maximum span, both −2e and 2e occur. The intersection of the radius-2e balls around 0, 2e and 4e consists of just these three residues. Thus every V either fits a radius-e ball (regular) or is a three-point coset T_u={u,u+2e,u+4e} (exceptional). Each exceptional coset is actually possible: at u+e,u+3e,u+5e put groups of f,f,q−2f reports. Each candidate in T_u rejects only one group of size at most f, so all three qualify and no fourth is possible. Their shortest enclosing arc has span 4e, hence any estimate needs radius at least 2e for some truth; choosing any feasible member is always accurate to 2e. This proves the exact floor.

**Necessary old and bridge messages.** A radius-2e arc [s,s+4e] can contain T_u only when s≡u (mod 2e): measured from s, the first point of T_u is v with 0≤v<2e and the last is v+4e. Therefore, at fixed old x, one decoder arc accommodates only one of the 2e exceptional cosets; D≥2e. Similarly, if one old cell contains anchors with different residues mod 2e, the same exceptional bridge tuple would force one output arc to contain two different translated cosets. So each old cell lies in a single three-point residue class. It cannot contain all three points, since adding the diagonal feasible ball [z−e,z+e] to that full coset covers the whole circle. Consequently each of the 2e classes needs at least two labels, C≥4e.

If C<6e some old cell contains two points, necessarily of the form {a,a+2e} after orienting the pair. On constant tuples (z,…,z), its possible sums fill the entire arc [a+z−e,a+z+3e], length 4e+1. The only permissible decoder arc is that exact arc; different z's shift it differently. Thus D≥6e whenever the old state is not encoded exactly (in particular when C<6e).

**Sufficient when C≥4e, D≥6e.** Partition every old residue class into one oriented pair {a,a+2e} and the remaining singleton (for a singleton, use a equal to its value). Encode a regular V with one radius-e center z. Encode an exceptional T_u with any z≡u+e (mod 2e). In both cases the decoder accepts [a+z−e,a+z+3e]. A regular set fits by construction; for an exceptional set the arc starts at a+u mod 2e and contains the whole translated triple, regardless of which member of the old pair occurred.

**Sufficient when C≥6e, D≥2e.** Send x exactly. Preselect 2e arcs [s,s+4e], one start per residue class mod 2e. Make the maximum cyclic gap between selected starts at most 2e+1. At e=1 choose 0,3. For e≥2 start with 0,2e+1,4e+2; their three cyclic gaps are 2e+1,2e+1,2e−2, and they have distinct residues 0,1,2 mod 2e. Add any representatives of the remaining classes. These arcs cover every exceptional T_u by alignment. They also contain every radius-e ball: an arc with start s can serve ball centers in the integer interval [s+e,s+3e], and those intervals cover the circle by the gap bound. The bridge sends an arc containing V, the decoder translates it by the known x and returns its midpoint.

The boundary theorem characterizes every C,D at the stated floor, not all intermediate tolerances r>2e or all M/e. Bounded adversarial errors, one scalar target, exact old observation, and independent domains are essential assumptions; nothing here estimates a real receiver's error radius or assumes an oracle knows which observations are bad.

## Checks, proof boundary, reproduction

    python3 -B verify.py | cmp - exact-check.txt
    (lean --trust=0 -DwarningAsError=true NoisyBridge.lean && lean --trust=0 -DwarningAsError=true Six.lean) | cmp - lean-axioms.txt

Lean 4.19.0 checked 26 declarations: the two- and three-inlier counting principle; lifted geometry in each regime; integer centering; cyclic erosion; the complete reduction on arbitrary separate encoder alphabets **conditional on** an estimator and diagonal ambiguity; sharp extremal geometry, incidence and group counts; and finite six-tick lower/upper certificate checks. The only axioms reported were propext, Classical.choice and Quot.sound. No proof uses sorry or native_decide. The general assembly of cyclic lifts from V, the earlier noiseless cardinality theorem, and the full all-e boundary coding frontier are written proofs, not one end-to-end Lean declaration.

The independent Python checker uses exact integer enumeration and an unrestricted communication oracle on small circles: enumerate every old partition, form all possible bridge-message unions of feasible truth sets, and solve the minimum cover. There is no contiguous-bin or truth-estimator restriction in that oracle. It enumerated 390,852 symmetry-reduced input/parameter cases (147,361 nonempty feasible sets), and checked 10,032 old partitions across 24 parameter settings. The oracle independently recovered the asymmetric e=1 frontier. All actual counts and the 256-tick example are in exact-check.txt. No RF recording or simulation is needed for these claims.

A second independent construction audit, `python -B check_corner.py | cmp - independent-check.txt`, checked all feasible unordered q=3 f=1 transcripts for e=1…6, both explicit codebook constructions, and the distinct constant-transcript constraint: 17,556 transcripts and 360,080 old-cell/transcript checks.
