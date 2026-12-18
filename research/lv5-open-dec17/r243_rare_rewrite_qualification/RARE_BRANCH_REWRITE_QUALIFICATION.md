# How much does qualified evidence on a rare rewrite branch cost?

A forecast branch Y=1 occurs with probability π in (0,1]. On independent roots in that branch event D denotes need for old evidence, F denotes post-rewrite retrieval failure. Candidate law has equal binary pair masses P(00)=P(11)=q, P(01)=P(10)=1/2−q, q=1/4−Δ for safe or 1/4+Δ for unsafe, with 0<Δ≤1/8. Both single-variable conditional marginals are fair; on Y=0 the laws agree. By R242, at zero rollback storage the branch excess risk equals q/2, so cap 1/8 separates the laws. Both completeness (safe approval) and safety (unsafe refusal) with probability at least 1−α are required, 0<α≤1/4. Always refusing would trivially satisfy safety alone.

A trusted ticket is 1{D=F} flipped independently with known η<1/2; its means on Y=1 are 1/2±a with a=2(1−2η)Δ. Pay c_N>0 for a new natural root, or c_R>0 for an independently recruited conditional root of the same declared law Y=1. If recruitment is implemented by screening, charge all discarded attempts. Repeats on one root are not independent. Missing coverage is not approval.

## Matched budget
The minimum hard total price is Θ(a^(−2) ln(1/α) min(c_N/π,c_R)) with universal constants. For the lower, let d=kl(1/2−a || 1/2+a)=2a ln((1+2a)/(1−2a))=Θ(a²) for a≤1/4. Use a dummy suffix after stopping. Conditional on past, a natural, recruited or dummy action contributes πd,d,0 to the transcript KL respectively. Thus under the safe law the chain-rule cost is at most d C max(π/c_N,1/c_R) for hard cap C, even with adaptive randomized allocation. The binary final decision lower-bounds transcript KL by kl(1−α||α)=Ω(ln(1/α)).

For the upper, set m=ceil(ln(2/α)/(2a²)). Buy m conditional roots or T=ceil(8(m+ln(2/α))/π) natural roots, whichever predeclared total costs less. In the latter case require at least m target-branch hits, otherwise withhold. Binomial lower-tail concentration bounds that shortage by α/2; conditional on the branches, their first m matched tickets are independent. Approve only on mean <1/2 (Hoeffding error at most α/2). The hard budget is explicit; conditional acquisition shifts rarity to the recruited price instead of eliminating resource cost. Unknown noise or unqualified transfer is out of scope.

## Proper and improper matching
Joining D from one independently sampled root to F from another with the same public Y makes them independent and fair on the target branch in either law. Their parity remains fair after the same reporting noise. Adaptive repetition of this wrong-root policy has zero KL and cannot satisfy both decision guarantees. Same public class does not restore joint causal pairing. This is a specific independent wrong-root model, not a claim about every matching error. Standard KL and concentration tools support the stated operational tradeoff. No hardware, real dataset or model inference.

Replay: python3 audit.py | cmp - audit.json.
