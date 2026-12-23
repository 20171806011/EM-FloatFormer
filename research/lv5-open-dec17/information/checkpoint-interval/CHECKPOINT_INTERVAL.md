# R44: Exact one-checkpoint rollback width with unequal future reliability

## Contract

At a fixed public checkpoint t some symbols have arrived. Future allowed first-recovery dates are a₁<…<aₙ, with a₁≥t, known in advance. At date a_j restore the latest L records from trusted nonerased entries in that window and the recorder state; at most r_j entries may be erased (0≤r_j≤L). Older data are not available through a side channel. No earlier recovery outputs are visible. Only one recovery will actually occur. The r_j profile is known and independent of payload. As in R36–R43, count all payload-bearing state immediately after commitment; control metadata and transient arithmetic have separately stated costs.

For each already-arrived symbol that is relevant to at least one date, group it by its **last** eligible deadline a_i; let group i have size g_i. Old groups with i≥j are all in the window at date a_j, because their records already arrived by t and survive at least to a_i; groups i<j are expired at a_j. Any old symbol never in a supported recovery window is irrelevant. Set G=Σ g_i. The target in this result is state at t, not total persistent peak through later appends. New unknown arrivals after t are separately charged; the sufficiency below keeps them raw until recovery. No frozen future payload is assumed on actual runs.

## Exact result

Let d₀=0 and define the following integers for h=1,…,n:

    d_h = max( d_(h−1), max_(1≤j≤h) [ d_(j−1) + min(r_j, Σ_(i=j..h) g_i) ] ).
    B = d_n.

Then the minimum persistent state at checkpoint t is B field symbols (Q^B distinguishable states) over a sufficiently large finite field. The lower bound is valid for arbitrary nonlinear encoders over every field. The upper is linear and valid when Q>B n 2^G (a generous sufficient cardinality, not a smallest-field claim). If G=0 or B=0, the empty state suffices. With visible group sizes/thresholds, the value can be computed in O(n²) elementary arithmetic using prefix sums; a brute generic matrix search is not claimed equally efficient. This computational statement does not assert efficient discovery of hidden deadline supports (R41).

## Lower: disjoint interval packing, not individually budgeting dates

A consecutive group interval [j,h] has weight min(r_j, Σ_(i=j..h) g_i). The recurrence above is precisely the maximum sum of weights of pairwise disjoint intervals ending no later than h: skip h, or pick a last interval ending at h after an optimal preceding prefix ending before j.

Fix a maximizing packing. For each included interval [j,h], designate as variable exactly its weight of old symbols anywhere in those groups. Fix all other old payloads and all subsequently appended payloads to known constants. Given the state M_t, reconstruct the selected intervals in **descending** order:
- Simulate from M_t along a timeline with first recovery at a_j, using the fixed future appended constants.
- Erase exactly the designated symbols of the current interval [j,h], all alive at a_j. Count ≤r_j.
- Designated symbols in older intervals (ending before j) are expired at a_j. Values in later intervals were already recovered in the proof. Any remaining symbols were fixed and can be provided as normal nonerased values where relevant.
- Exact correctness forces recovery of the current interval's designated symbols.

Different candidate intervals correspond to different counterfactual runs with one recovery each. The actual recorder is not assumed to see these different outcomes, and the future constants are not ordinary readback. The induction determines B free field symbols from M_t, so distinct assignments need distinct states. Independent coins do not evade a zero-error bound for these finitely many cases: fix an independent tape in the joint probability-one success set. Any payload-bearing part of a private seed is counted. The bound is about necessary information, not the availability of a decoder for original expired inputs.

## Upper: nested suffix rows provide exactly the needed interval capacities

Set w_i=d_i−d_(i−1)≥0. Install w_i parity rows supported only on old groups i,i+1,…,n, with each permitted matrix entry a separate independent variable. Their total is B. Store the B resulting row sums at t (if these are the only future recovery requirements, the known sums may be accumulated online before t). At recovery date a_j, discard rows starting at i<j (possible expired contributions); all rows starting at i≥j are clean functions of old symbols inside that window. The known nonerased old symbols can be subtracted. Future appended values are handled by the separately budgeted raw store and are **not** encoded in the old row sums.

Fix any erased old subset U at date j with |U|≤r_j. A column in group h≥j can use every row with start i in [j,h], and no other retained row. These neighbor sets are nested as h increases. Necessarily and sufficiently for distinct-row matching, every prefix through group h can be assigned to enough rows beginning in [j,h]; here the number of erased columns in that prefix is at most

    min(r_j, Σ_(i=j..h)g_i) ≤ d_h − d_(j−1) = Σ_(i=j..h)w_i.

Sufficiency directly follows by processing those erased columns in nondecreasing group index, choosing any unused row from their nested eligible row sets. There is no guessed alignment or uncaptured older dependency in this matching. For each nonempty pair (j,U), choose the square minor on the matched rows. Its determinant polynomial is nonzero: set matched entries to 1, all other allowed entries in the minor to 0. The product of all these minors is nonzero, with total degree at most B n 2^G. The basic finite-field root bound implies a joint assignment of permitted entries where this product does not vanish if field cardinality exceeds that degree (apply the univariate root bound iteratively). Fix any such matrix. This certifies full-column-rank recovery on every erased old subset using retained rows and trusted old side values.

For a later run with unknown new appends, a sufficient implementation stores those appends raw until release; it may drop an appended record when it is no longer in any possible future latest window. Conservatively budget all raw appends separately and ignore them in B. No global optimal dynamic width, no minimization of that combined budget, and no claim about what merely knowing the maximum r across dates costs is made here. Different checkpoints can require incompatible row layouts.

## Examples

- **Two dates:** g₁=Δ and g₂=L−Δ. The interval [1,2] weight r₁ and the two singleton weights give exactly max(r₁,min(r₁,Δ)+min(r₂,L−Δ)), the earlier-date part of R43. The exact two-date *whole-run* continuation improvement is in R43, not obtained automatically by the raw-append argument here.
- **Constant r:** for every interval, min(r,Σg_i)≤Σ min(r,g_i), so singletons reach the optimal packing and recover R36's checkpoint width.
- **Unequal profile genuinely uses a nonlocal interval:** length L=7 at t=7, first possible recoveries at ticks 7,8,11. Group sizes (1,3,3) and thresholds (3,1,2). Summing singletons gives only 4; grouping [1,2] and [3,3] yields interval packing 3+2=5. Holding all old data would use 7. The recurrence differences are (1,2,2). An explicit GF(11) matrix: first row all ones; two rows on columns 2,…,7 with entries x and x², respectively, at distinct nonzero x equal to the column index; two last rows on columns 5,…,7 with entries 1 and x. Before earliest release, any erased triplet lies in columns 2…7 and is solved by the first three Vandermonde rows, or includes column 1 and then at most two other columns, solved using pivot row one and rows with x,x². At tick 8 every relevant column has a nonzero x entry. At tick 11 the two last rows are a Vandermonde pair. Appended symbols are retained separately; they are not provided for free in this example's decoder. This smaller field for one example does not imply the generic product-degree bound is close to sharp.

## Replay

Run python3 audit.py and compare to audit.json. It independently enumerates disjoint interval packings and feasible row counts for small profiles; verifies all prefix Hall witnesses; and checks actual complete-window restoration for all valid masks of the three-date unequal example including erasures on separately charged appended symbols. Only exact finite arithmetic; no hardware, model or outside data.
