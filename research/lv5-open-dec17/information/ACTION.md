# One target, three different resources: surviving reads, structural action width and communication

**Results at a glance.** In the \(q\)-bit group parity controller, repairing one lost target reduces to computing the parity of a hidden \(g\)-subset of \(N\) live bits (\(g=q-1,\ N=q(q-1)\)). A one-bit action that can only test one address and a one-bit action that can take parity over a whole chosen set are not comparable unless reads and the address/communication budgets are stated.
* With \(g\le r<N\) live-bit reads, the exact minimum number of *single-address membership replies* is \(N-1-\lfloor(r-g)/2\rfloor\). Even allowing arbitrarily wide membership-parity queries cannot lower the **total address occurrences** below that number at the same read budget. With \(r=N\) the address minimum drops to \(\lfloor N/2\rfloor\).
* At full reads and max size \(L\) per parity action, \((Q,A)\) reply/address bounds are feasible exactly when \(\min(QL,A)\ge\lfloor N/2\rfloor\). This is not an assertion about arbitrary intermediate \(r\); there the combined constraints can force tradeoffs, with an explicit exact finite example below.
* A single structure reply under full live reads is possible, but takes exactly \(N-1\) **uploaded** bits for \(N\ge3\) with no uncharged framing. If more replies are allowed via a fixed structural description protocol, minimum **total** communication is instead \(\lceil\log_2\binom Ng\rceil\), and only \(g\) live-bit reads are then needed.

These are exact zero-error mathematical results for one adaptive late query, not multiple-query guarantees or findings on physical reception.

## 1. Model

Fix one actual erased target and its publicly identified parity slot \(m\). The true set \(S\subseteq[N]\), of size \(g\), contains its live group mates. The \(N\) original live bits \(x=(x_j)\) are arbitrary and initially unobserved. Their parities with the erased targets were stored already. The unknown target is
\[
 y=m\oplus\bigoplus_{j\in S}x_j .
\]
Supplying other known stored group parities does not constrain the possible combinations of \(S,x\): for any completion of the partition rooted at the late erased anchors, the other missing bits can be assigned to maintain **any** fixed stored parity vector. Thus \((S,x)\) ranges independently over all \(g\)-sets and all live bit strings for the exact lower bounds. We treat the target's own slot identification as already supplied; if that mapping has a cost, it is separate (see the sixth tranche).

A live read returns one \(x_j\) and is charged independently of structure. A structure-only oracle has access to \(S\) and its uploaded query descriptor, **not** \(x\), the stored parity values, or the target lost bit. In a membership action it returns \(\mathbf 1\{j\in S\}\). In a parity action on selected addresses \(U\) it returns \(|U\cap S|\bmod2\). Some results explicitly use the larger menu of arbitrary Boolean predicates of \(S\). None of these menus enables a direct request for \(y\). The choice of query may be adaptive and dependent on already-read live bits. Query schedule, address descriptors, and replies are recorded in the announced communication convention, not encoded secretly in an uncharged clock, timing gap, or output format.

Let \(r\) bound the number of live-bit reads, \(Q\) bound single-bit replies, \(L\) bound addresses per parity action, and \(A\) bound the **sum of occurrences of addresses** in parity actions. We separately analyse upload bits \(U_{\mathrm{bits}}\). Distinguish \(A\) from either bytes or the number of distinct addresses hit: it counts repeats, and a concise public code for action descriptors need not use \(\log N\) bits for every addressed occurrence. We allow \(1\le g<N\); the actual group setting has \(g\le N/2\). No result assumes all structural queries have similar cost just because each returns one bit.

**Budget and transcript convention.** Budgets are worst-case. Repeating a read is not useful (it returns the same bit), so one may count distinct live reads. Metadata/communication at most \(b\) bits means up to \(2^b\) distinguishable alternatives for a fixed-length packet or an ordinary protocol tree with charged framing, not an extra free variable-length label. For exact zero error, private coins may be fixed outside a finite union of zero-probability failure events over \(S,x\). The finite exact answers therefore apply to private randomness under hard budgets as well. Error allowances, expected communication, and adaptive hidden worlds that observe secret coins are not covered.

## 2. A necessary live-read condition

On any fixed input and transcript of an exact policy, every \(j\in S\) must have been read. If there is an unqueried live mate, change only that bit and its own missing target bit. The stored parity, every performed live read, and every structural response are unchanged. Under the same deterministic policy all subsequent decisions coincide, yet the desired answer changes. This shows \(r\ge g\) for any structure-only protocol. It applies even if the policy knows \(S\) perfectly.

Moreover, on any exact terminal transcript, every \(j\) that belongs to **some** support \(S'\) consistent with that transcript must have been read: apply the preceding argument to the corresponding input realizing \(S'\) and the same observed values. Within a transcript the possible support sets depend solely on recorded structural replies, and possible values depend solely on recorded reads, even when actions interleave. Therefore if one residual positive might lie at either of two unresolved known-value addresses of different colours, the reader cannot stop. These are uncertainty tests on observations, not assumptions that a particular algorithm estimates \(S\) explicitly.

## 3. Exact membership exchange at every read budget; parity actions cannot beat address cost

For \(g\le r<N\), write \(s=\lfloor(r-g)/2\rfloor+1\). Then
\[
 Q^{\star}_{\mathrm{mem}}(N,g,r)=N-s .
 \tag{1}
\]
This also equals the optimum total address occurrences \(A^\star\) amongst **all** parity-query controllers, including those with unrestricted action width \(L\). It need not equal their minimum number of replies.

### 3.1 Constructive upper bound

Pre-read \(2s-2\) distinct live values. If one colour has at least \(s\) representatives, leave a monochromatic set of \(s\) of them unqueried by the structure oracle, and ask membership on all other addresses. The number of mates in the withheld same-colour set follows from the known cardinality \(g\), so its parity contribution is known. Read any confirmed mates outside the pre-read set. Total reads are at most \(2s-2+g\le r\); there are \(N-s\) membership replies/occurrences.

Otherwise the pre-read colours are tied, \(s-1\) each. Choose a not-yet-read address \(u\), and ask membership outside the pre-read set and \(u\). If all \(g\) mates are detected there, read missing values of those mates only, stay within \(2s-2+g\) reads, and skip \(u\). If at least one mate remains, at most \(g-1\) mates were detected outside. Now spend one read on \(u\), obtain \(s\) monochromatic addresses in the enlarged set of \(2s-1\), and ask membership inside it on the remaining \(s-1\). Then as needed read outside detected mates. The read budget is at most \(2s-1+g-1\le r\), and total replies at most \((N-(2s-1))+(s-1)=N-s\). There is always a new \(u\) in the tied case, because \(r<N\) and \(g\ge1\). This includes \(r=g\), where searching until \(N-1\) membership replies and reading exactly the \(g\) mates suffices.

### 3.2 Adversary lower bound, allowing wide parity actions

Suppose a policy were exact with \(r<N\) and total address occurrences \(A<N-s\). Define \(U\) as the set **untouched by structural actions**. Every prefix has \(|U|\ge N-A\ge s+1\ge2\). Maintain a fixed assignment on all structurally touched addresses and a set \(P\) of designated positive mates there, aiming for \(|P|=g-1\). A first live read at an address not yet structurally touched is an *exploratory read*. Its new value is chosen in the alternating order \(0,1,0,1,\ldots\) over such reads; repeated reads return the original bit. First reads after a structural touch can be given any values consistent with earlier reads.

For a new parity action, consider addresses it touches **for the first time**. From among those not previously value-read, designate as many additional positives as possible until the global cap \(g-1\) is reached. Mark the remaining newly touched ones negative and return the corresponding parity of the query. Older touched assignments never change. The residual quota of positives is \(d=g-|P|\) amongst untouched \(U\). As long as \(d<|U|\), every subset of size \(d\) of \(U\) gives a support compatible with all structural replies. If \(|P|\) has not reached \(g-1\) yet, every designated negative has already been value-read: any new unread address up to that point was made positive.

Two edge cases make this a legitimate adversary:
1. If the proposed update would leave \(d=|U|\) or \(d>|U|\), the rate assumption \(|U|\ge2\) rules out having already filled \(g-1\) prior to this difficulty. In the equality case, all untouched positions are forced positive. In the strict case, additionally designate just enough newly touched **already read** addresses positive to leave \(d=|U|\). This is feasible: before the query there were enough untouched positions to supply the old quota; every new unread address was already chosen positive (because the cap is still not filled), so the remaining shortage fits within newly touched pre-read addresses. All touched **negatives** are still pre-read, and all untouched positions now are positive. Thus an exact controller on this branch must eventually read every live bit (by Section 2 for positives and by previous readings for negatives). It cannot succeed at \(r<N\), and older responses remain consistent.
2. On a terminal valid branch with fewer than \(g-1\) confirmed positives, the untouched residual count is positive and every untouched address could be a mate, so all must be read; all confirmed negatives were already read and all confirmed positives must be read. This again forces \(r=N\).

Hence any successful terminal branch under the presumed budget has exactly \(g-1\) designated positives, chosen before those addresses were ever value-read, and one remaining positive anywhere in \(U\). All \(|U|\ge2\) such addresses must be value-read and must have the same colour, or a swap of the last mate toggles the target. They necessarily belong to the alternating exploratory-read sequence. Finding \(|U|\) of a single colour in that sequence took at least \(2|U|-1\) exploratory reads. There were also \(g-1\) disjoint reads of designated positives (these addresses had never been pre-read). Therefore
\[
 r\ge (g-1)+(2|U|-1)\ge g+2(N-A)-2,
\]
a contradiction to \(A<N-s\). The argument gives physically selectable completions \(S,x\) after any fixed policy/coin tape, not an oracle that injects a hidden data bit. Responses on each branch are consistent with such a completion. This proves the parity-address lower and (1). The finite warning is important: a width-\(L\) action may reduce reply count without reducing address cost.

## 4. Exact full-read bandwidth trade and single-reply upload

When \(r=N\), read all live values and partition them into two colours. To get the desired parity it suffices to query the smaller colour (query its mate parity directly if it is the live ones; if it is the zeros, add \(g\bmod2\)). Split that colour into actions of size at most \(L\). Worst-case address occurrences are \(\lfloor N/2\rfloor\) and replies \(\lceil\lfloor N/2\rfloor/L\rceil\).

Conversely choose balanced colours. If \(g\le\lfloor N/2\rfloor\), give the all-zero structure replies while total addressed occurrences are smaller than \(\lfloor N/2\rfloor\). There remain untouched addresses of both colours and more than \(g\) untouched addresses; choose \(g\) mates entirely among the untouched and swap one across colours to produce an alternative support and opposite answer. All structural replies and the stored parity are identical. If \(g>\lfloor N/2\rfloor\), use the hidden complement of size \(N-g\), giving instead the parity of an all-member queried set and making the same swap in the complement; adding the full live parity preserves the contradiction. Adaptively deciding which addresses to ask or which values to inspect does not distinguish the identical transcript. Thus the full-read pair \((Q,A)\) is jointly feasible exactly when
\[
 \min(A,Q L)\ge\lfloor N/2\rfloor .
\]
In the group model \(q=2\) gives \(N=2,g=1\): both \(r=1\) and \(r=2\) need one membership reply; a pre-agreed test of address 1 needs no address-description message.

### One reply, even with arbitrary structure predicates: upload is not free

Grant full live data and allow the reader to encode any choice of structure predicate as one uploaded packet. For fixed stored parity (say zero), the family of desired Boolean outputs across \(S\) consists of characters
\[
 \chi_x(S)=(-1)^{\sum_{j\in S} x_j}.
\]
If two nonconstant characters use the same upload label, the oracle sees the same packet and gets one bit to return. The reader may still interpret the returned bit differently using its own \(x\), but its answer being nonconstant forces it to use either the oracle's sign or **its complement**. Hence all nonconstant characters sharing a packet must agree up to a global sign. This argument allows every Boolean predicate, not just parity sets. If an exact stochastic responder is used with one answer bit, any row with a nonconstant required character pins that bit to the underlying required sign up to inversion, giving the same conclusion.

Characters \(\chi_x,\chi_{x'}\) agree up to sign on all \(g\)-subsets exactly when \(x\oplus x'\) is constant across addresses. Indeed if that difference varies, swap two unequal addressed positions in a \(g\)-subset, holding its other \(g-1\) positions fixed to avoid those two; this is possible for \(1\le g<N\) and toggles the ratio. Thus the nonconstant classes number \(2^{N-1}-1\), giving at least \(N-1\) uploaded bits for \(N\ge3\); for \(N=2\) there is one class and zero bits suffice. The upper for \(N\ge3\) transmits the bitmask describing the live \(1\)s, normalised by complementing if its last bit is 1. This takes \(N-1\) uploaded bits, followed by one structure parity bit, interpreted from the reader's known \(x_N\) and the cardinality \(g\). An oracle with free complex input addressing is not obtained merely by charging the one output bit.

### A distinct total-communication optimum when many replies are allowed

Taking the columns indexed by \(g\)-subsets and rows by all \(x\in\{0,1\}^N\), the sign matrix \((\chi_x(S))\) has \(\binom Ng\) orthogonal columns. In a deterministic interactive communication tree, each terminal transcript indexes a rectangle in the two parties' inputs. Its output can depend on the reader's local row, so the contribution on that rectangle still has rank at most one. Thus with hard total communication cost \(C\) the rank is at most \(2^C\); lower-bound \(C\ge\lceil\log_2\binom Ng\rceil\). Granting full live data only strengthens this lower against constrained-read protocols. In the arbitrary-predicate menu it is exact: use a pre-agreed sequence of reply bits giving the ordinal of \(S\), with no uploaded addresses, then read precisely those \(g\) live bits; fixed schedule/framing does not encode a private input. This optimal protocol for **total** bits, with many replies, differs from optimal **one-reply** communication. It is not claimed to be implementable in the single-address or bounded-width parity oracle.

## 5. Intermediate reads: covering theorem and an exact feasible-region decision procedure

### 5.1 Arbitrary Boolean structural predicates

Let \(K(N,r,g)\) be the least number of \(r\)-subsets of \([N]\) whose union of contained \(g\)-subsets covers **every** \(g\)-subset. For an arbitrary structural-Boolean oracle and hard budget \(g\le r\le N\), the reply optimum \(Q^\star_{\mathrm{any}}(r)\) satisfies
\[
 \left\lceil\log_2 K(N,r,g)\right\rceil
 \le Q^\star_{\mathrm{any}}(r)
 \le \left\lceil\log_2 K(N,r,g)\right\rceil + 1.
 \tag{2}
\]
For the lower bound fix all live data to zero (and fixed stored parity labels). Reads return known constants on this restricted subtask. With \(Q\) structural replies the controller has at most \(2^Q\) leaves, one terminal read set \(R\) per leaf. That \(R\) must contain every \(S\) giving that leaf, by Section 2. Extend it to an \(r\)-set if smaller. This produces an \(r\)-cover of all \(g\)-sets. The lower holds even when true actions would depend on nonzero live readings or the side query family is smaller than all Boolean predicates.

For the upper, fix a public minimum cover and let the oracle use the first block containing \(S\). Query its block ordinal using \(\lceil\log_2 K\rceil\) one-bit predicates and read that block. Its actual live ones define the final one-bit parity predicate. A charged implementation of this last predicate can submit a normalised mask of \(r-1\) bits in the now-common block coordinate order, because \(S\) is contained in the block and \(|S|=g\) is known. This upper is a tradeoff in replies; upload is not silently zero for all later predicates. It is exact at \(r=g\): the cover index identifies \(S\), so no final parity predicate is needed. At \(r=N\), \(K=1\) and one reply really is necessary for a suitable payload, as above.

For scale estimates,
\[
 \frac{\binom{N}{g}}{\binom{r}{g}}\le K(N,r,g)
 \le\left\lceil(\ln \binom{N}{g}+1)\frac{\binom{N}{g}}{\binom{r}{g}}\right\rceil .
\]
The lower counts how many \(g\)-sets one block covers. A uniformly sampled \(r\)-set covers a fixed \(S\) with probability \(\binom{r}{g}/\binom{N}{g}\); choose the stated number of independent blocks and union bound over \(S\). This is an existence proof with a finite public codebook, not a claim that a parity-subset oracle can evaluate arbitrary cover-index predicates.

For **parity-only** actions at \(r=g\), one can still obtain the order of the lower when large address subsets are available: a binary sketch of the \(g\)-sparse indicator uniquely identifying \(S\) need only separate any two words whose difference has weight at most \(2g\). Random parity rows and a union bound over all nonzero words of weight at most \(2g\) give \(O(g\log(1+N/g))\) replies when \(g\le N/2\). Rows may address many tracks, and this is not the reply upper bound when \(L\) is small. For partial reads and finite \(L\), combining (1), the address lower and the cover lower gives necessary constraints, but not the entire joint region.

### 5.2 Exact simultaneous finite decision without pretending independent optima combine

One can decide every finite case with a specified query menu and fixed costs by minimizing over the full compatible-state decision tree. A state records:
* the family \(\mathcal S\) of still-compatible \(g\)-sets;
* which live positions have been read, their values, and the remaining live-read budget;
* remaining reply, address and, if a descriptor convention is specified, upload-bit budgets.

For fixed parity memory, feasible pairs at this state are the product of \(\mathcal S\) and the compatible live-value cylinder. A history may have used those two sources adaptively, but given the actual history, all future admissible assignments from that product produce the same history along it; conditioning a query on already observed bits does not impose extra cross-data constraints. The study tests exact recovery against this whole product, not a particular prior. Terminate iff the target parity is constant over all these pairs (equivalently, all possible support bits are already read and their parities agree). Otherwise, for each allowed new value read check both outcomes; for each structural query that splits \(\mathcal S\) split into its \(0/1\) fibres and debit its declared costs. Feasible means **some** legal action has **all** nonempty children feasible. Non-splitting questions, unnecessary repeats, and reads outside the possible support reveal nothing. The recurrence terminates because informative structural queries strictly shrink \(\mathcal S\) and value reads consume an address. This proves exact minimax feasibility given a fixed finite descriptor cost model; complexity can be exponential. It cannot justify treating a low-dimensional or fast heuristic as optimal.

For membership queries alone, a second solver exploits exchangeability: retain counts of confirmed-but-unread positives, unresolved zero/one/unread values, and the number of unresolved mates. If that residual mate count is neither zero nor the entire candidate set, all their read values must be equal for early termination. This solver and the direct literal-family solver agree with formula (1) on all small overlapping cases.

**A strict Pareto conflict.** For \(N=6,g=2,L=2,r=4\), the exact finite parity-oracle calculation gives minimum replies \(Q=3\) and separately minimum address occurrences \(A=4\). The pair \((3,4)\) is infeasible: reply-minimal policies need \(A\ge6\). A stored tree in the audit verifies \((3,6)\) on all \(15\cdot64=960\) combinations of \(S,x\). At \(r=2\), the same instance gives separate minima \(Q=4,A=5\) but requires \(A\ge6\) at \(Q=4\). This is why optimism about simultaneous resource coordinates can be wrong even in the pinned single-target problem. Nothing here asserts a closed intermediate-\(r,L\) formula for all archive sizes.

## 6. Verification, relations and scientific scope

Advance conditions are in **ACTION_PREDICTIONS.md**. Run with the Python standard library and Lean 4.19.0:
~~~sh
PYTHONDONTWRITEBYTECODE=1 python3 action_audit.py > replay.json
cmp action_audit.json replay.json
lean -t 0 ActionWidth.lean
~~~
The finite audit includes 13 membership budget tables (direct and reduced on small common domains), 23 full-read parity-width triples, six exact covering numbers and 28 communication-slice parameter pairs. It records the complete finite Pareto-witness tree rather than only its maxima. Its verifier replays each possible live input on that tree and independently checks the worst costs. The Lean checks are local: the archived-parity collision under a live/erased flip, distinct-colour mate swap, the arithmetic of the alternating-read bound, and complement normalisation. The full adaptive adversary, coding and communication arguments are paper proofs, not fully kernel-formalised. No actual reception or model training is used.

Classical precedents are finite covering designs (e.g. [Gordon, Kuperberg and Patashnik's constructions](https://arxiv.org/abs/math/9502238)), the classical deterministic communication-matrix rank bound (proved directly in §4.2 for the protocol here), and structural/coding side information in [Permuter and Weissman's vending machine](https://arxiv.org/abs/0904.2311). The candidate contribution is the exact active address/read trade on this fixed single-reference archive, its one-reply upload distinction, and the minimum-coordinate conflict under a finite intervention menu. These theorems do not establish a universal five-resource law.

For physical interpretation, a wide parity test is an **executable capability of the external equipment**, not something gained from the decoder wishing for a one-bit answer. Sending a content-selected subset to that equipment can itself consume a bitmask or address traffic, and discovering which live bits are one first costs actual reads. If an experiment cannot address those subsets, the relevant policy is the narrower one, even when both interfaces print a single bit.

