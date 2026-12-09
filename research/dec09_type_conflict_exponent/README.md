# Three-way phase ambiguity sets the reliability of a noisy clock reference

A good approximate phase answer does not need to identify the true phase exactly. This changes the statistical rate: it is the smallest group of hypotheses with **no shared permissible answer**, not the hardest pair to classify, that determines the error exponent. A six-phase model with full-support iid noise has incompatible pairs, yet a triple is strictly harder: the pairs-only prediction is **0.784 nats/read**, while the actual exponent is **0.215**. In the same model, reducing the bridge from six message labels to five costs a further drop to **0.170**.

This is a finite-report follow-up to the [iid quotient frontier](https://github.com/20171806011/EM-FloatFormer/blob/cc0d008cdda3e899f40847b36d59987844595045/research/dec09_iid_clock_reference/README.md). It assumes known laws, not an empirical threshold or a receiver-noise fit.

## 1. Fixed old cache and fixed bridge answer labels

Let X,Y be nonempty finite sets of old inputs and new phase hypotheses, all pairs allowed. Let a(x) be the **fixed deterministic old encoder**. Each of D bridge labels d indexes a fixed deterministic answer vector, with response g(a(x),d) to old cache a(x). For each x,y specify an arbitrary set of acceptable answers (e.g. a circular radius-r arc around x+y). Under hypothesis y, the bridge observes q iid report symbols with known finite-alphabet distribution P_y. The bridge sends one label; its rule for the full report tuple is optimized. If that rule has been frozen as well, the theorem is a bound/benchmark, not a guarantee that that particular rule achieves the optimum.

Define B_y to contain exactly the bridge labels d whose answer is acceptable **for every old input x** at y. Define the conflict family by the groups F⊆Y for which the intersection of B_y, y∈F, is empty. One need only use inclusion-minimal such groups. A hypothesis that has no admissible bridge label is a singleton conflict.

Write ε_q for the smallest worst-case failure probability over x,y. Let D_KL denote relative entropy with natural logarithms, +∞ if the first distribution assigns mass outside the second's support. Then, in nats per read,

    E = lim_q −log(ε_q)/q
      = min_{minimal conflict F}  min_{report law Q}  max_{y∈F} D_KL(Q || P_y).

An empty minimum is +∞. More precisely, restrict Q to empirical q-types to define E_q. With k report symbols, for q≥1,

    exp(−q E_q) / (|X| |Y| (q+1)^k)  ≤  ε_q  ≤  min(1, (q+1)^k exp(−q E_q)).

The upper bound uses a deterministic bridge; allowing private bridge randomness cannot improve the exponent. If every minimal conflict is a pair, the formula reduces to ordinary pairwise Chernoff radii. A pair may still control when larger groups are present, but that requires a comparison.

### Proof

For a type Q, define c(Q)=max_d min_{y:d∉B_y} D_KL(Q||P_y), with min empty equal to +∞. Any conflict F meets the rejecting set of every d, so c(Q) is at most the maximum divergence on F. If c(Q) is finite, for each d take a rejecting y attaining the minimum in that row. Their union is a conflict with maximum divergence at most c(Q). If c(Q) is infinite, some d has only infinitely costly rejecting hypotheses (or no rejecting hypothesis), so every conflict has infinitely costly maximum. This proves the min–max identity at each Q, including zeros. Removing elements from a conflict until it is minimal cannot increase the maximum divergence, and minimizations over Q and F commute.

For a q-type Q, its probability under y lies between (q+1)^(-k) exp(−qD_KL(Q||P_y)) and exp(−qD_KL(Q||P_y)). Both sides vanish if the support is forbidden. To verify the bound, all strings in a type have identical probability; under law Q their type has probability at most one and at least the reciprocal of the number of types. Indeed counts qQ are a mode under Q: compare any count t with them by the factorial ratio, and each coordinate increasing from qQ_i contributes factors qQ_i/(qQ_i+j)≤1, while each coordinate decreasing contributes factors (qQ_i−j)/qQ_i≤1. A positive count in a zero-mass coordinate has probability zero. Multiplying this type probability by the likelihood ratio between P_y and Q gives the stated bounds.

For the protocol upper bound, for each observed type send a label attaining the maximum in c(Q). If the sent label fails at y for even one old input, then that type has divergence at least c(Q)≥E_q. Sum the type upper bounds. For the lower bound, use a type attaining E_q when it is finite. Conditional on the type, the ordering of the report string is identically uniform under all hypothesis laws assigning it positive probability. Thus every ordering-dependent rule (including randomized rules) induces the same label probabilities for every relevant hypothesis. Each label rejects some hypothesis with divergence at most E_q, so summed over all hypotheses the unconditional probability of choosing a globally bad label on this type is at least (q+1)^(-k) exp(−qE_q). That probability is at most the sum over all x,y of the corresponding failure probabilities, by the union bound over old inputs. This proves the lower bound stated for the original worst-x,y loss.

For a conflict F with common report support, its maximal divergence is continuous on that support simplex, attains a minimum there, and can be approximated by q-types on that support for every sufficiently large q. Hence E_q→E. If no conflict has nonempty common report support, every type that can occur has a shared acceptable label for all hypotheses still possible, so zero-error decoding is possible already at every q≥1. Conversely, if some conflict has common support, repeating one symbol of that support gives strictly positive risk at every finite q. If the conflict has identical laws, its entropy radius is zero; this forces no positive exponent. More generally, for finite alphabets in this setting E>0 (including +∞) iff every identical-law class has a common acceptable label. For deterministic fixed g this follows also by estimating the identifiable class first.

**Optional label and cache optimization.** For each fixed old encoder and response table, the displayed formula applies to its particular B_y. With alphabet budgets instead of fixed tables, take the maximum exponent over the finitely many deterministic old encoders and response tables, optimizing the bridge rule as above. If the finite answer alphabet and budgets are fixed, any sequence of such tables is bounded above in exponent by this maximum. Randomization of any stage cannot improve the budget-optimized exponent: for each q the protocol is a mixture of deterministic protocols (fix random tapes), one of which has uniform-average risk no greater than the randomized risk. Its worst-case risk is at most |X||Y| times that uniform average. This does not identify exact finite-q minimax risk for general randomized protocols. A prescribed index of the true phase need not be the label one should send: two different labels may both be acceptable at the same phase, and preserving that choice is what produces the conflict family.

## 2. Full-support six-phase separation: pairs predict the wrong exponent

Let X=Y=Z/6, and let the old phase x be exactly stored. The target is x+y at circular radius 1. The new observation is y+E, with additive noise weights, in residue order,

    P_E = (60, 2, 15, 2, 15, 2)/96.

The bridge can use any center 0,…,5; the decoder adds x. A center accepts three consecutive possible y values. The complete set of minimal conflicts is the three antipodal pairs {0,3}, {1,4}, {2,5}, and the parity triples {0,2,4}, {1,3,5}. In particular, every pair in a parity triple has a shared answer, but the full triple does not. For a proof of completeness, a set without antipodes has at most one element from each antipodal pair. If it contains three elements, the eight possible sets are the six consecutive triples and the two parity triples. Smaller sets without antipodes always fit. The exhaustive check is also kernel-verified.

For a set F, let G(z) be the geometric mean of {P_y(z) : y∈F}. The average KL to its members equals D_KL(Q||G/sum G)−log(sum G). If a permutation group of the report symbols acts transitively on those member laws, G/sum G gives the same divergence to each law and realizes the lower bound from that average. For a parity triple, rotations by 2 act transitively. The summed geometric mean is

    A₃ = (15/16) 2^(−1/3) + 1/16.

For an antipodal pair, rotation by 3 swaps its two laws. Their affinity is sqrt(30)/12, giving the pair-only prediction log(12/sqrt(30)). Even for any mixed-parity group, its radius is at least that of a mixed-parity pair it contains, and that pair's affinity is at most sqrt(15)/8 by aggregating even and odd report probabilities and applying Cauchy–Schwarz. Because sqrt(15)/8 < 3/4 < A₃, no mixed group controls the exponent. Thus the true exponent is −log A₃ = **0.214934534**, rather than the incompatible-pairs-only **0.784307959**. This separation uses no zero masses, tiny-sample artifacts, or restriction of the six true phases.

**Exactly how many bridge labels does the triple gain cost?** With exact old phase:

- **D=1:** exponent zero. For any fixed x one center cannot cover all six states.
- **2≤D≤5:** exponent log(32/27) = **0.169899037**. For any fixed old phase x the old-specific response vector provides at most five centers. Every same-parity pair has precisely one shared center, and the six such pairs require six distinct centers. Thus some same-parity pair conflicts. The KL radius of any same-parity pair is log(32/27), from its affinity 27/32; a reflection (even shift followed by inversion) swaps the two laws. For achievability, two opposite centers serve every phase individually. All resulting conflicts contain at least two states, and any pair (same or mixed parity) has radius at least log(32/27).
- **D≥6:** the exponent −log A₃ is achieved. It cannot be exceeded with more labels, since no center at any fixed old phase covers a parity triple.

Because the phase model is symmetric by rotation, the full-six-center uniform Bayes risk is also the exact finite-q minimax risk with private bridge tie randomness. Choose an acceptance arc maximizing the posterior mass and randomize uniformly over ties. The rule rotates with the reports; statewise failure is therefore constant. The exact error after one read is 19/96, after two 353/3072, after three 7651/98304; the exact checker gives more counts. No assertion is made that the limiting exponent is numerically reached by these small q values.

## 3. Reproduction and checked scope

    python3 -B verify.py | cmp - exact-check.txt
    lean --trust=0 -DwarningAsError=true TypeConflict.lean | cmp - lean-axioms.txt

Lean 4.19.0 checked nine declarations: the abstract threshold and witness-group equivalences, complete/minimal obstruction masks, missing-center bound, two-center cover, exact integer affinity inputs and strict inequalities before normalization. No sorry or native_decide. The type-class probability proof and continuous relative-entropy minimization are written, not end-to-end formalized. The exact Python independently evaluated 45,927 decision-threshold checks over all 63 center menus, summed masses over 159,263 types, and separately summed every ordered report tuple for q≤4. All numerical claims here are from the specified distribution, not captured RF.
