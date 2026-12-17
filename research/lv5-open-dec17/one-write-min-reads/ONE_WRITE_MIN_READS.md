# R52: Exact prior-register reads with minimum state and one clocked write

## Model and theorem

One aligned block of L field symbols arrives one per tick; at the known endpoint reconstruct any ≤r erased symbols given the other L−r or more trusted values. No raw replay, external scratch used as persistent memory or uncharged control flag depending on payload. Use **exactly r physical payload-register slots**, initialized to known constants (subtract these constants; take zero below), and one clock-scheduled written slot per arrival. Its update is a deterministic linear function of the new symbol and the old register values, with coefficients fixed by the clock, not by the payload. Between ticks nothing else with input information persists. A read is a read of a previous physical payload-register value needed to implement the update. A known-zero not-yet-written slot can be used as a compile-time constant, not a paid read. Count compulsory linear-update reads, not optional suppression/comparison, arithmetic, terminal side reads, program memory, total measured time, or energy. Fixed affine offsets do not affect the result. No constraint on final decoder being linear is needed for the rank converse; the construction is linear throughout.

For r≥2 and any field supporting a rank-r MDS parity matrix with L columns:

    exact minimum prior-register reads = r(L−r),
    with r persistent registers and L scheduled writes.

For r=1 the exact minimum is L−1 (there is one accumulator). The theorem includes r=L (raw write once, no prior read). In particular r=2 gives 2L−4, attainable over every field where rank-two recovery is feasible, including L=q+1 over F_q. This closes the stated linear, clocked joint price; the read lower bound is not asserted for arbitrary nonlinear or payload-dependent programs.

## Lower bound: uncharged register changes cannot separate emitted directions

Let a write at tick t use slot s_t and let A_t be its linear map on old registers, an identity matrix except for the written row. The incoming x_t enters in direction c_t e_(s_t) with c_t≠0; otherwise output cannot depend on x_t in a possible lone erasure. At the endpoint let H be the linear coefficient matrix of all arrivals. Any r columns of H must be independent: otherwise an erased set has distinct values with the same final state and same known side. In particular the mapping from any arrived prefix of length t to its t-commit state has rank min(t,r): final prefix columns have that rank and future linear maps cannot increase it.

Thus the **first r writes must use distinct slots**: using fewer physical slots leaves too few free coordinates for that prefix rank. At those early times the previously touched coordinates vary independently. At t>r the old state runs over all F_q^r, and A_t must be invertible to preserve independent earlier columns. So its own-slot coefficient is nonzero, requiring one old own-slot read for each of those L−r writes. At the first r writes we may complete the written slot's linear map with own coefficient 1 for the analysis, replacing any coefficient on its old known-zero state without effect or read. All analyzed A_t are then invertible. Affine offsets, if present, can be fixed/subtracted and do not change these ranks.

Now scan time **backwards**. Just before backwards processing t, the prospective final direction of register i is D_i=A_L…A_(t+1)e_i. Tick t emits column c_t D_(s_t) into H. On passing the same update backwards, the writer's prospective direction is scaled by its own coefficient; each other direction D_o changes only if that register was a cross input in the forward update, and then only by a multiple of the just-emitted writer direction. An untouched direction carries forward (in reverse scan) unchanged. Since physical old values before t are independent on their occupied coordinates, no nonzero cross use of an occupied coordinate can be inferred for free from the other registers.

Consider two consecutive reverse-time emissions of the **same slot**. Between them the slot is not a writer. Its second direction belongs to the span of its previous emitted direction and each emitted direction whose update used that slot as a cross input. If fewer than r−1 such cross reads occur, these two emitted columns and the intermediate contributors give a dependent set of at most r distinct H columns, a contradiction. There are L−r repeat intervals across all slots, disjoint within each slot. One cross read is charged to at most one such interval, so at least (r−1)(L−r) cross reads are necessary. No contribution can be assigned to an uninitialized slot in one of these repeat intervals: its earlier chronological emission already wrote it. Add L−r own reads for the result. For r=1 direction-counting adds nothing; the invertible updates after the first already force L−1 reads.

This argument prices the physical fixed register interface. A free logical relabeling driven by the clock does not rewrite/rotate the physical vector. A payload-carrying flag, data-dependent conditional address program, or a retained previous-read cache excluded from the r slots changes the model. Optional same-value-write suppression does not make the exact fixed linear coefficients disappear; if charging conditional execution or comparison reads, specify that different contract.

## Matching construction by backward target interpolation

For r≥2 choose any desired MDS columns h₁,…,h_L and the cyclic writer s_t=t modulo r (use any consistent 0/1 indexing). Change target coordinates so the last r h columns are the standard basis in their cyclic-slot order. These columns are independent, so a single invertible basis transform suffices. Assign scale g_t=1 on those final r positions. For every t≤L−r, the next occurrence of its slot is t+r. Express

    h_t = λ_(t,t+r) h_(t+r) + Σ_(t<u<t+r) λ_(t,u) h_u.

The r neighbors form a basis, and every λ is nonzero, since omission of any one neighbor would place h_t in the span of r−1 other distinct MDS columns. Define g_t=g_(t+r)/λ_(t,t+r) backwards down to t=1. For each intermediate u between t and t+r, use a cross input from physical slot s_t in the update at u with coefficient

    b_(u,s_t) = g_t λ_(t,u) / g_u.

Take own coefficient 1, input coefficient 1; do not mix any other pairs. For t≤r the own slot was never written, so use its known-zero value without a read. At every scheduled cross use u, slot s_t was physically initialized no later than t. Distinct intervals for the same slot do not overlap, and any intermediate writer is a different slot. This is a valid clocked implementation with no free source registers and only one target write at a time. Read all indicated values before overwriting.

**Why the final columns are the scaled targets g_t h_t.** In reverse time, every slot's first emission in the last r ticks is unchanged from its terminal axis until that emission (we never mix into it before that first emission). Inductively assume emissions at positions u>t already have their target directions. For a repeated slot, at reverse emission t+r it had scaled direction g_(t+r) h_(t+r). That update does not change its own prospective direction since its own coefficient is 1. Each intervening emission adds exactly b_(u,s_t) g_u h_u. Their sum is g_t h_t by the expansion and scaling. Thus the endpoint matrix is the target H with harmless nonzero column rescaling. The trusted-erasure decoder can use this fixed actual matrix. The extra r−1 cross reads occur once per same-slot interval, exactly (r−1)(L−r); own reads occur exactly L−r. For r=1 use ordinary parity accumulation.

Synthesis solves known r-by-r systems and stores coefficient/route tables; there are no unknown old values in the schedule. At arrival, operations can run in O(r) or fewer arithmetic steps with constant scalar scratch and a new input register external to the persistent store. This is fewer reads than the simple R51 moving-basis dot product worst bound by r(r−1)/2 for an aligned block with L≥r, under the same convention of ignoring unused startup slot values. The storage and write conclusions are complementary to R50’s fixed-matrix accumulator lower; this update family allows clock-dependent cross inputs.

## Replay

Run python3 audit.py and compare to audit.json. Finite independent search enumerates every relevant binary/ternary r=2 clocked linear schedule in small fixtures, including chosen write slots, coefficients and own-row scaling. Numeric construction uses the projective extra column when L=q+1 and checks every erased set on several profiles up to r=6, after verifying the final matrix by chronological unit-impulse response. Arithmetic costs are count proxies only. No physical measurement, existing models, or external actions.
