# M6/Q19: one correctly placed redundant phase bit halves exact read beats

**Result.** For a late family of exact coherent port queries, n retained bits are information-optimal, but even the best n-bit code needs n worst-case serial reads. With one extra bit the optimal worst case is exactly $\lceil n/2\rceil$. If the original n signs stay in place and the new bit can depend on only k of them, the exact optimum is instead $n-\lfloor k/2\rfloor$. Even a globally dependent spare that is wrong at one state can buy **no** worst-case read saving. These are cache port beats, not measured runtime or energy.

## 1. Same exact output and finite machine

Two calibrated narrowband phase records have n independently controllable known unit-energy components, with measured coherent relative signs $s_i\in\{-1,+1\}$ at 0 or $\pi$, and all $2^n$ sign vectors occur. For example $z_i$ and $w_i$ are phase-locked unit coefficients with $z_i\bar w_i=s_i$; loss of the coherent reference or uncertainty about those quantized labels is outside the model. The encoder sees the complete state before the late query.

The query is a subset $Q\subseteq[n]$. It selects fixed quantized phase factors to be composed on a unit register, followed by interference with a trusted identity reference through a balanced port. The desired exact numeric output is
$$
 P_Q(s)=\tfrac12\big|1+\prod_{i\in Q}s_i\big|^2
      =1+\prod_{i\in Q}s_i\quad\in\{0,2\}.
$$
Both arms must support **every same late subset** with a single frozen bank, including singleton controls. This is a specified buffered coherent computation, not mixing unaligned physical samples or re-observing a transmitter. The fixed offset/scale maps a final parity bit to 0 or 2 without another read.

A cache contains b addressed binary cells. A read beat returns one bit; all previous input-dependent information available to the decoder must come from such reads. The query, code, public clock and addresses do not themselves reveal the old state. A reader may select addresses adaptively, use arbitrarily nonlinear transitions and, for the lower bound, has unrestricted scratch. Its exact worst-case number T of cache read beats is counted over every old state and late subset. A tree may finish early (or be padded); there is no RF receive or free access to the raw data, source-dependent side channel, or writable log from the old epoch. The upper needs one writable parity bit and query-dependent precompiled address order, not a hidden n-bit scratch copy. Query-to-address planning, encoder work, combinational depth, actual hardware port width and energy are different resources. The physical comparisons hold the port bandwidth fixed.

## 2. Sharp one-extra-bit frontier, allowing arbitrary encoders and adaptive readers

Singleton targets distinguish all $2^n$ states, so $b\ge n$. The stronger read lower uses the standard degree view of a bit decision tree. Write each stored bit as $y_i=\pm1$. For a fixed query, the sign of the exact output is a real multilinear polynomial of degree at most T in the cached bits: each leaf is selected by a product of one factor $(1+y_i)/2$ or $(1-y_i)/2$ per probed literal. Add signed leaves and reduce repetitions using $y_i^2=1$. The tree may be filled arbitrarily off the feasible code support; values there do not matter. Query-adaptive addresses and arbitrary finite state transition logic are already covered by this representation.

Restrict those polynomials to the image of any encoder $y=f(s)$. The resulting functions on s lie in a vector space of dimension at most
$$
                 D(b,T)=\sum_{j=0}^{T}\binom{b}{j}.
$$
But the $2^n$ target signs $\chi_Q(s)=\prod_{i\in Q}s_i$ are linearly independent: under uniform independent s, different characters are orthogonal by pairing on a differing coordinate. Thus $D(b,T)\ge2^n$ for any exact decoder. In particular:

| Old retained bits | Best possible worst serial read beats | Matched construction |
|---:|---:|---|
| $n$ | $n$ | Store the n signs and multiply selected signs. |
| $n+1$ | $\lceil n/2\rceil$ | Store the signs and total product $G=\prod_i s_i$. Read Q directly, or read G and its complement. |

At $b=n$ the binomial prefix is strictly below $2^n$ unless $T\ge n$. At $b=n+1$, if $T<\lceil n/2\rceil$ then the binomial prefix is strictly below half of the $(n+1)$-cube: pairing subsets with complements leaves out the middle layer in the even case and omits an entire near-middle layer in the odd case. The complement route costs $1+n-|Q|$, giving the maximum of $\min(|Q|,1+n-|Q|)$ exactly $\lceil n/2\rceil$. This includes both parities of n and the empty query. In particular the n-bit lower cannot be evaded by a different nonlinear representation: it uses independent target functions, not a preferred coordinate layout.

The constructions need only an XOR accumulator after the query has chosen its shorter list. If exactly $w$ independent bit addresses can genuinely be read in a parallel beat, the matching worst ticks are $\lceil n/w\rceil$ and $\lceil\lceil n/2\rceil/w\rceil$ by grouping those lists, with a per-beat combiner. The lower simply simulates a w-lane read by w scalar probes. This corollary does **not** apply to arbitrary w-bit contiguous bus words with no independent addresses. Exact hard-cap randomized correctness for every input/query also cannot improve the bound: there are finitely many input/query pairs, so an almost-surely correct worst-cap scheme has a fixed seed correct simultaneously. No average-case or small-error optimum is asserted.

## 3. The exact locality price, and a defective-global-bit foil

Now lock the original n canonical signs in their existing cells (an append-only interface). An extra deterministic bit may depend on an arbitrary function g of only k fixed source coordinates S. The other $n-k$ cells cannot be changed by this augmentation. Even allowing nonlinear g and arbitrary adaptive reader logic, the optimal worst-case beat count within this class is
$$
                 n-k+\lceil k/2\rceil=n-\lfloor k/2\rfloor .
$$

To see the lower, test queries that include every coordinate outside S and additionally an arbitrary subset of S. On **every** input path for such a query the decoder must read every outside coordinate: flipping an unread one would change the answer but leave the spare and every read response unchanged. Fix all outside signs to +1 and simulate their mandatory reads at no cache cost in a synthetic k-coordinate decoder. It answers the complete k-query family from k old canonical signs and the spare in at most $T-(n-k)$ effective reads. The previous k+1 bound gives the result (when $k=0$ the outside requirement alone suffices). The upper stores the total product **within S**, reads the chosen outside signs directly, and uses the shorter inside list, direct or complemented. This locality theorem does not bound a noncanonical recoding that also moves needed outside information into earlier cells; the unrestricted n vs n+1 bound above already applies there.

For even n, attaining the full halving with this append-only design requires the spare to depend on **all** n coordinates, not just n−1. For odd n it must depend on at least n−1. Dependence on all coordinates is not sufficient. Retain the same canonical signs and a spare equal to the global product except on the all-positive state, where it is deliberately flipped. For $n\ge2$ it still depends on all n signs. On that state and each of its n single-flip neighbors, the spare values agree while the full port answer differs. Therefore the all-positive read path for the full query must read all n original cells even if it also reads the spare. Reading them directly attains n. This is a known defective *deterministic code*, not one stochastic corruption of a freshly acquired RF measurement, and it differs from the exact useful bit on just $2^{-n}$ of states.

## 4. What to compare, and what not to claim

Use the same two anchored phase records, exact 0-or-2 output, one read port and query suite. Match (A) the minimum width, (B) one properly computed total-product bit, (C) a same-width copy or parity limited to a known region, and (D) the one-exception global spare. The lower bound in A is over **every** optimal-width encoding. C and D are concrete controls for splitting more storage from more relevant computation. Log which addresses each answer actually consumed; give the spare its real write-time computation (the parity can be accumulated while sealing the signs, but does not arise for free). In particular, a comparison of whole encode-and-one-read wall time might not favor the extra beat budget. No physical energy, throughput in a vectorized decoder, or faster measured CPU inference follows from this theorem. If only one fixed Q were known before encoding, storing that answer alone would change the entire memory problem; it is not the protocol being compared.

The project already treats [finite-word signed comparison](https://github.com/20171806011/EM-FloatFormer/commit/d2b2bf88271ff9c997888ac63ca40e4dd8ec6721), where changing address control/scratch changes feasibility for the **same canonical numeric cache**. [Live versus final memory](https://github.com/20171806011/EM-FloatFormer/commit/12b54473d773db79f8a2299a04387f9ffdb46176) prices raw rewind; [physical parity acquisition](https://github.com/20171806011/EM-FloatFormer/commit/97bcd6dfe0c239fcc3e66b6762957433afa8cba3) uses later true observations rather than cache-only probes. [Late phase computation](https://github.com/20171806011/EM-FloatFormer/commit/f009ac536a5d4c558cab7d6204bc99ef8a4644a3) constrains multiplication gates; [composition depth](https://github.com/20171806011/EM-FloatFormer/commit/156c71281b224f34db5b11f3c042db8587864c13) varies what must be remembered. [The 34-byte CPU control](https://github.com/20171806011/EM-FloatFormer/commit/42535e6823a3a6412213801c7b4fc1c9726b4ea5) estimates time on a same-output workload with a very different interface. The generic bit-probe polynomial method is classical (see [Buhrman et al., Are Bitvectors Optimal?](https://epubs.siam.org/doi/10.1137/S0097539702405292)); [de Wolf's bit-probe treatment of inner products](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2009.1802) includes a different noisy-cell objective. The claim here is the exact n to n+1 boundary and append locality/one-defect controls for the stated coherent task, not a new general bit-probe technique.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true CoherentReadout.lean | cmp - lean-axioms.txt
! grep -qi sorry lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 checks twelve statements: exact port identity and parity concatenation, complement read counts, the finite-mask complement/cardinality and general character orthogonality, and identical-path/necessary-read implications for the corrupted spare. Multilinear tree representation plus the real vector-space dimension lower bound and global locality reduction are written proofs. Integer replay checks exact adaptive tree depth on all two-mode codes and all systematic Boolean spares at up to three modes, more limited larger cases, and general arithmetic on dimensions/latencies. No captures, hardware, models or benchmark timings.
