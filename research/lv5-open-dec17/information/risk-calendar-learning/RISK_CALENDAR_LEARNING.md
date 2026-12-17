# R40: Paid noisy timing hints with an explicit abstention budget

## Protocol

Draw actual release V uniformly from the L possible dates L,…,2L−1, independently of payloads and protocol coins. Before the **first** record, pay for a fixed b independent uses of a binary-answer timing channel. Each true answer is a yes/no predicate of V, which can be selected adaptively over prior response history. Channel outcomes and prior public/private query coins may be used to choose and publicly commit a date list D before any payload. The physical recorder may use at most W field symbols of payload-bearing state during a run. If V∈D, exactly restore the latest L committed records for **every** erasure pattern of ≤r positions; if V∉D, explicitly abstain. No guessed or approximate reconstruction is counted. Paid questions, independent coins and list metadata do not observe or encode payload; no raw record older than the released window can reappear. The same exact inside-list requirement applies to every supported query transcript and committed list. No controller can wait for a few payloads and then retrospectively name a cheaper list for them.

Questions cost channel attempts; list/control state, any stored seed, and field-symbol capacity are separate resources. Allowed operation keeps the recorder ready on the committed calendar until release or abstention, under R38/R39 semantics. A date impossible given the query transcript can be removed from D without changing success. Average success here means the probability of **not abstaining**, over the stipulated prior, channel and coins. It is not worst-date success, and not an average fidelity allowance within the recovered payload.

For r=1, R39 says every nonempty date set requires exactly its cardinality in peak payload symbols, regardless of geometry. Thus allowed committed lists are exactly those with size ≤W (cap by L), not just equally likely candidate lists. More generally R39 implies for any r:
    
    k(W,r) = 0 if W<r; W−r+1 if r≤W<L; L if W≥L
    
is an upper on the number of eligible dates per committed list. A consecutive list of that size always fits, but an arbitrary list of that same size need not fit for r>1. Q≥L for the general recovery construction; for r=1 any field works. Values of W are integer symbol counts, not binary capacities.

## Exact finite answer for a binary erasure channel

Let L=2^m, known independent erasure probability p, correct answers on non-erasures, and N~Binomial(b,1−p). The maximal probability of exact valid recovery with optional abstention is

    E[min(1, k(W,r)·2^min(N,m)/L)].

**Converse:** condition on the independent erasure pattern and session coins. Adaptive questions branch at most twice per successful response and do not branch in date at an erased response. Thus the dates fall in at most 2^N deterministic transcript cells. A leaf's committed list can cover only k(W,r) dates in that cell, so at most min(L,k(W,r)·2^N) dates are covered. Average using uniform V and then over flags and coins. This holds for arbitrary adaptive predicates.

**Attainment:** query chronological binary digits of the date index, repeating a digit until delivered. If all m digits are known, any remaining paid slots may be dummy. For every fixed erasure pattern the distinct cells are balanced, contiguous intervals of L/2^min(N,m) dates. Pick a contiguous subinterval of min(k(W,r), cell size) in each. R39's calendar code guarantees exact payload recovery for every allowed erasure pattern in that subinterval. Outside it explicitly abstain, even on a transcript that makes one alternative tempting. Taking the expected covered fraction proves equality for every r, not merely r=1.

At finite b and p>0, all attempts can be erased; without abstention the hard requirement from R39 remains L. The expected conditional peak from R39 is a different objective (one never abstains but uses a variable amount of memory). Here W is hard fixed and one permits abstention on some date/response pairs. In both settings there is no silent wrong-payload outcome. With W<L, even optimal success is <1 for nonzero all-erasure probability, but can be high by paying for attempts.

## Binary flips: exact finite list bound, attained in a nontrivial adaptive class

Take r=1, 0<p≤1/2, and let K=min(W,L), an integer. At each slot the answer is flipped independently with probability p. Let P be the actual joint law of (V, query-control coins, response bits). Compare Q_ref with the same V and coins and independent fair response bits at all slots. Even under adaptive predicates, given V and the response history, the true uncensored answer is prescribed by the same strategy in both laws. Define J to count discrepancies between the observed responses and these true answers on the realized path. Under P, J~Binomial(b,p); under Q_ref, J~Binomial(b,1/2), because each fresh discrepancy is conditionally a fresh fair bit in the reference experiment. The likelihood ratio P/Q_ref is exactly

    (2(1−p))^(b−J) (2p)^J.

Under Q_ref, given the observed transcript/control coins, V is still uniform; a final committed list of size ≤K gives reference success event mass ≤ρ=K/L. The maximal P-mass of an event of Q_ref-mass ≤ρ is bounded by its Neyman–Pearson ordering: fill reference mass ρ from lowest J (largest ratio), fractionally fill the last shell if necessary. Explicitly, let q_j=Pr[Binomial(b,1/2)=j], p_j=Pr[Binomial(b,p)=j]; for 0<ρ<1 choose u with ∑_{j<u}q_j≤ρ≤∑_{j≤u}q_j and write θ=(ρ−∑_{j<u}q_j)/q_u. Success ≤∑_{j<u}p_j+θ p_u. For ρ=0 or1 the obvious bounds apply. Fractional shell use is a converse, not an assumption the actual output may be fractional. At p=1/2 all likelihood ratios equal one; the formula gives ρ. For p>1/2 invert outcomes and use 1−p.

**Exact attainment if L=2^m and b≤m.** Ask b distinct true binary date digits, then list K dates whose digits are closest to the noisy answer, breaking a shell tie arbitrarily. In each response, every independent error pattern corresponds to precisely L/2^b dates, so reference mass per response of a fully included discrepancy shell is q_j. The integer K list implements exactly the required fractional last shell: a shell has integer size binom(b,j)(L/2^b), and likelihood is constant on each of its entries. No adaptive interrogation policy improves this finite uniform-prior optimum. Example L=16, b=3, p=.1, W=3: include both distance-zero dates and one of six distance-one dates. Exact success .729+.243/6=.7695, with 3 payload symbols; eliminating abstention still requires 16. For r>1, arbitrary Hamming lists may have unfavorable timing geometry; the bound with k(W,r) remains an upper, but this BSC attainment is not asserted for those lists.

For b>m the same finite upper applies, but independent distinct digits no longer give attainment and we assert no general optimum. One finite achievable comparator (r=1, uniform date, fixed code) assigns each date a binary b-vector and asks the corresponding coordinates nonadaptively. Draw codewords independently uniformly to prove existence, then fix the code; no fresh code randomness is needed at deployment. Decode the K nearest codewords into a date list; tie pessimistically. Given the true Hamming discrepancy j, other codewords fall within distance j independently with probability q≤j=Pr[Binomial(b,1/2)≤j], conditional on actual transmitted codeword and response. An error can occur only if at least K competitors are no farther; average failure is at most E_j Pr[Binomial(L−1,q≤j)≥K], and some one fixed code attains that bound on average (K=0 trivial). This is not a worst-date or optimality assertion.

## Reproduce

Run python3 audit.py and compare with audit.json. Direct exact rational dynamic enumeration optimizes over every small truth predicate and every supported response of a controller (not just binary digit interrogations); leaf success respects actual circular timing geometry. Separately it verifies larger worked examples and the shell expression. Everything is finite synthetic arithmetic, no physical signal or trained model.
