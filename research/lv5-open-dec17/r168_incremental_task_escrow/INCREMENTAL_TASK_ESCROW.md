# Minimal reversible patch for one new task direction (R168)

One trusted same-root read can let an old compact seal serve a new task, without being enough to migrate permanently. This separation is sharp in a binary addition to the R167 projected-task model.

## Interface and causal order

The old seal encodes precisely the old exact quotient, and no other production payload. For example, with fixed known A_H, that quotient holds X and W_H=U_H+A_HᵀV; the fair raw U_H,V are independent and W_H is independent of V. The source may additionally have an independent new coordinate U_new. The first cold patch is chosen **before** the old source is erased, at an explicitly charged budget of B extra binary cells, with arbitrary nonlinear encoding of the then available payload. Old answers and all B escrow bits can be read to compute a given task; price those reads separately. A future trusted task label supplies y∈F₂^p, not the source values. A later optional sensor can return only one chosen coordinate of the remaining physical record for the very same source root; it cannot evaluate an arbitrary predicate of it, and no hidden label or stale root is a substitute. The experiment stipulates that this coordinate interface is available for the claimed source class before the late measurement deadline. Under a completely inaccessible source it is not.

Two cases (modulo subtracting a known old answer):
1. **Add an outside context** while old task quotient and law stay valid. The new answer contains U_new plus y·V, with the same old X available. Define W=(U_new,V), n=p+1, and the set of required linear forms F={e₀+(0,y): all y}. Conditional on a fixed old seal, W is unconstrained uniform.
2. **Change relevant projection on an old context**, reusing its old known answer. The difference can be any y·V on V alone, n=p. Thus F is the full linear family, with 0 harmless. Drift leaving the projected task graph unchanged requires no patch. If old projection itself changes and the particular y is known before old sealing, a one-contrast patch can suffice; that is not this all-future-mode contract.

Exact deterministic service is required for all W and all named legal y. Randomized zero-error does not improve the result: finite jointly correct tapes can be fixed. Architectural overhead (next-context metadata, address labels, concurrent old format, scratch, source receipts) is separate. The proof grants full access to the B-bit escrow and the old seal: imposing a narrower escrow-read deadline changes the upper scope.

## Sharp one-read patch

In either case the minimum extra escrow with at most one trusted raw-coordinate response per **named** contrast is
\[
 B_{\min}=n-\lfloor\log_2(n+1)\rfloor .
\]
With no matched raw read the exact price is n bits, because jointly evaluating all required contrasts identifies W. This latter statement assumes the all-mode menu, not a single known functional.

**Converse.** With the old seal fixed, take any fiber S of the escrow. Its pair differences span a linear K. The restriction map to K sends physical coordinate i to functional v_i∈K*. A target answer realizable from one raw bit on S must be constant or a physical coordinate (possibly complemented), since its request and archive are fixed before the only read. Constants cancel on differences; a linear function constant on S holds on all of K after subtracting its offset. Therefore the restricted family lies in {0,v₁,…,v_n}.

In the full linear family, all 2^dim K functionals occur. In the outside affine case set U=span of all non-leading v_i. If v₀ belongs to U, restrictions again fill K*. If not, the affine coset v₀+U is disjoint from U and can contain only v₀ from the allowed list, so U=0 and dim K=1. In all cases |S|≤2^dim K≤2^floor(log₂(n+1)). All 2^n possible W must be distributed among the 2^B fibers, proving the lower even for arbitrary nonlinear patches.

**Construction.** Put k=floor(log₂(n+1)). Choose k-dimensional K using all nonzero k-bit columns g_i among n physical coordinates, padding with zeros if needed. In primal form each kernel word is (g_i·z)_i. This contains k independent coordinate columns, so represent the old-erasure patch by the coset of W mod K, exactly n−k bits; one implementation stores each nonpivot W_i XOR its prescribed combination of k pivot bits. Given the late target and patch, its restriction to K is a k-bit coefficient. If it is zero, no raw call is needed; otherwise choose a predeclared physical coordinate having that exact coefficient, read it once, and use the known coset offsets to form the answer. No adaptive second read, oracle in a transformed basis, or hidden raw rewind is assumed. The executed audit uses fixed identity column representatives, a k-bit coefficient scratch, and XOR sums; it reads at most all B escrow cells plus appropriate old bits and one raw cell. A compiled table that could reduce these escrow reads is not free.

## Temporary service vs irreversible migration

A migration that forever answers the whole expanded menu **with zero original-source reads thereafter** must fully determine W from the old seal, escrow, and any matching transaction reads. For fixed old state, each escrow value permits at most 2^R read transcripts under adaptive R single-coordinate reads (addresses are derivable from previous values); these must distinguish all W. So B+R≥n. At the minimal patch, permanent migration needs at least k fresh coordinate reads. It attains k by choosing the k independent pivot columns, then writing a legitimately complete new state before deleting any old format. One can carry forward the n coordinate values (or compile the entire expanded task table under another declared read deadline); these final storage costs are separate. In particular a single new task can be served on time without reopening a whole block, yet a one-read opportunity is generally insufficient for an irrevocable full upgrade. Explicitly keeping both formats isn't free; the escrow is a real additional durable commitment and the final footprint can increase.

An assay that returns only the true label y, instead of any missing record coordinate, cannot distinguish two W in an escrow fiber. A stale independent fair root can return individually identical bit marginals but no record information: on the seven-bit construction, with uniform y and all non-leading columns spanning K*, a missing pivot occurs with probability 7/8 and blindly substituting an independent fair stale bit has pooled exact error 7/16. That is a fault-control for the declared readout, not an assertion about real receivers. Matched root identity and access support must be independently verified and any exhausted read cap should be reported as no coverage, not a migrate success.

## Reproduction
Run python3 audit.py | cmp - audit.json. Exact small-fiber exhaustion verifies arbitrary nonlinear-fiber geometry for n≤3; the operational audit separately enumerates all words, allowed late contrasts, and certified temporary/permanent read paths for both seven- and six-bit fixtures. No real capture, hardware, model inference, or external action was used.
