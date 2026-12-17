# M6: four shared control bits cannot support universal exact parity access

**Result.** Freeze the seven raw binary source slots and three additional binary slots. If all three additional bits are arbitrary functions of the *same affine projection of rank at most four*, no exact adaptive three-read decoder can answer every late parity of the seven-bit source. A source can be any of the 128 words. All addresses and computations are free; repeated addresses and early leaves are allowed. This does not rule out ten unrestricted slots or settle even the systematic model with more than four common controls. The previously exhibited eleven-slot code still works. No physical measurements, energy claims or training.

The earlier [rank-four collision result](https://github.com/20171806011/EM-FloatFormer/tree/2aaceb90ea195ab606246c1c67dfb1b568fe11e4/research/dec10_m6_four_control_proof) showed that a universal code would have to pair the 16 controls into eight doubleton label classes; it **derived** this rather than assuming balance. We give a shorter closure which *does not need this prior necessary condition*. Its only imported impossibility is [nine affine slots plus one arbitrary slot](https://github.com/20171806011/EM-FloatFormer/tree/c72b9e6771f456e8d7c84f28c53aa647b762fb76/research/dec10_m6_affine_radius). That theorem applies to arbitrary adaptive addressing. Its reduction to a same-width affine dictionary is Lean-checked under its published coverage; the seven-source ten-slot affine covering obstruction there is a written/reproducible finite instantiation, not silently treated here as a Lean axiom.

## 1. A high-weight parity forces a *physical* affine slot

Absorb any affine offset into the three control functions. A rank below four can always be extended to a rank-four projection by appending independent linear forms and ignoring those extra control bits. Thus use a three-dimensional kernel W and control space C = F₂⁷/W (16 points). Write P(q) for the restriction of a raw parity mask q to W. A high-weight query is **hard** here only if wt(q)≥4 and P(q) is neither zero nor the restriction of any one of the seven raw coordinates.

Consider any deterministic correct decision tree for this q. On every reached leaf:

* Some stored summary must be read: at most three raw coordinates cannot prevent flipping an unread coordinate in the support of q.
* At least two raw restrictions on W must be independent. Otherwise P(q) lies outside their span; there exists a kernel move keeping them and every summary fixed but reversing q. With just three reads in total, there are precisely two raw reads and one summary. The same argument puts P(q) in their span. As it is neither zero nor a singleton, P(q)=P(eᵢ+eⱼ). Thus h=q+eᵢ+eⱼ is a **nonzero** normal on C.

Fix any reached node performing the *first* summary read and let its physical slot be s. The beforehand raw-only prefix can be realized at **every** control: take a reached leaf through this node; its entire pair of raw forms is independent on W and includes that prefix. In every fiber any two prescribed raw values are simultaneously attainable by a shift within W. This works even if the first raw answer chose the slot address.

Take one nonempty value class s=b. Its controls reach the node, so choose one reached leaf on its b side. At *any* control with s=b we can impose the same two raw answers as on this leaf, again by independence on W. All three answers are now identical; adaptivity does not alter the leaf. Since the output q and eᵢ+eⱼ are each fixed on this path, the whole control class s=b lies in one affine hyperplane of the nonzero normal h, containing just eight points. A constant slot would force 16 into eight. Both sides are nonempty, and together comprise all 16 controls; each is therefore exactly its enclosing hyperplane. In particular this **same physical summary** is h up to an additive constant (the complement of one level of h must be the other). This reasoning did not permute physical labels between queries and did not assume balanced three-bit labels.

Consequently some actual physical affine summary normal belongs to the menu

    M(q) = { q XOR r : wt(r)≤2, P(r)=P(q) }.

Every representative here has weight exactly two. An empty menu forbids even this one task. Disjoint menus for two hard queries force distinct physical summary slots, both affine on the source. Together with seven raw slots this leaves nine affine slots and at most one arbitrary slot, excluded by the pinned theorem. This last step concerns *all* queries and cannot be applied to an arbitrary partial query family.

## 2. Small, checkable exhaustive reduction

Move three independent raw restrictions to positions 0,1,2 and choose their dual kernel coordinates as basis. Three spanning source rows of W then have masks (1+8a,2+8b,4+8c), with 0≤a,b,c<16. Permute the three pivot coordinates and kernel-basis labels together to sort a≤b≤c; the upper four raw coordinates remain fixed. This preserves weights, raw addresses up to relabeling, adaptive budgets and universality. These 816 multisets cover every W, without a uniqueness-of-orbit claim. Control points have unique representatives 8d (low three bits zero). For each u<16 the corresponding annihilator normal has source mask n(u)=8u+P(8u), where P(q) is a three-bit syndrome. All 16 annihilating masks occur exactly once: the three low bits cancel the three dot products with the chosen rows.

The primary independent census, with **no** preliminary direction or balance test, finds:

| W profiles | What makes universality impossible |
|---:|---|
| 51 | A hard query has an empty menu. |
| 761 | Two hard queries have disjoint, nonempty menus; nine affine slots are forced. |
| 4 | There are no hard queries; a direct same-summary collision rules these out. |

For the first 812 the kernel certificate uses only the weaker common rule “two hard queries have disjoint menus,” also valid if one is empty. The four residual sorted triples are (7,11,13), (7,11,14), (7,13,14), (11,13,14). Here every nonzero raw restriction is distinct: the seven raw restrictions run through all nonzero three-bit vectors. There is no nonzero raw mask of weight ≤2 with zero syndrome. The high-weight masks in W⊥ separate every pair of controls, as the direct finite certificate verifies.

In detail, two distinct controls must have the same complete three-bit summary label. Pick a high-weight annihilating q separating them; q is constant on each of these two fibers and takes opposite values. A reached path through the first fiber must still query a summary (high weight), so prescribes at most two raw answers. For two different raw coordinates their restrictions to W are independent; for a single raw coordinate the restriction is nonzero; repetitions carry the same answer. Thus the *same* reached raw path can also be realized in the other fiber. All summaries are identical by assumption. The decoder produces the same answer, contradiction. No matching or balanced labels were assumed. Exact randomized zero-error readers do not help on this finite cube if required correct on every input with probability one: one can fix a seed correct on all finitely many inputs for that query. Average error and variable worst-case budgets are outside the theorem.

## 3. Four queries, three physical slots: the quantifier matters

Take W spanned by (9,10,12). Queries 51,83,99,115 have distinct respective two-element menus {48,63}, {80,95}, {96,111}, {112,127} (decimal source masks). Solving all four needs four physical affine summaries, not just four XOR combinations of stored bits, by §1. Conversely, for each triple one can **choose its own** bank of three independent affine summary bits. Table entries give their stored source masks; each desired q is the corresponding physical summary XOR two raw bits. For the indicated triple the fiber-label matching is translation by the listed nonzero four-bit control direction.

| Queries | Stored masks | Raw masks to XOR | Matching direction |
|---|---|---|---:|
|51,83,99|48,80,111|3,3,12|14|
|51,83,115|48,80,112|3,3,3|1|
|51,99,115|48,96,112|3,3,3|1|
|83,99,115|80,96,112|3,3,3|1|

This is **not** one fixed matching at which every triple can be solved just by relabeling edges. For any fixed matching, every eligible affine normal annihilates every edge difference. Three distinct affine physical normals used to give a bijective 3-bit labeling of eight edges must be independent. For each of 15 possible nonzero differences d, the exact checker finds some triple for which no independent representatives from its three menus annihilate d. Thus no *single matching* admits all four triple-specific labelings, even without requiring one labeling to work for all four triples. The universal four-task obstruction itself needs no matching hypothesis at all.

## 4. Cross-check against the earlier balance/direction route

Separately apply the necessary direction filter from the pinned collision paper. For every high q the collision direction d needs a wt≤2 raw mask r with P(r)=P(q) and (q XOR r)·(8d)=0. Among the 816 profiles, 187 have no allowed direction; among the other 629 (4,504 allowed profile/direction instances), exhaustive recursive minimum hitting-set gives 172 with minimum 2, 187 with minimum 4, 270 with minimum 5. The 457 with more than three normals fail outright; on the other 172 at least two physical affine summaries are necessary. The counts are profile counts, not probabilities and not matching counts. This corroborating route is not needed for the primary proof.

For a precise breakdown of the actual formalization, software and commands, see [COVERAGE.md](COVERAGE.md).
