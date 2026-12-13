# Hard private randomness: a square-root law

Let $1\le k=T-r\le T$ and $K=2^r$. A controller using at most $r$ fresh fair private bits on every run can always presample them. Its source has at most $K$ points. An arbitrary $K$-point source need not be implementable with $r$ fair bits: for example its masses may not be dyadic. The lower bound allows all such sources. The upper bound uses a uniform seed of **exactly** $K$ points.

## 1. Stop at the first large bias

Use the zero-question reference process and [stopping lemma](STOPPING.md). Fix $u>0$ and let $G$ be the event that $|b_t|\le u$ throughout. Stopping just before the first larger conditional bias gives
$$
u(1-\Pr(G))\le C(P)\le4D(P).
$$

Under a comparison law $Q$, both actions and public signs are independent fair bits. Let $P_0$ be the actual reference law. Delete paths as soon as a large bias is about to occur. The resulting final likelihood with respect to $Q$ is $L=\mathbf 1_G\,dP_0/dQ$. At a surviving prefix the likelihood multiplier for action $a=\pm1$ is $1+ab_t$; the sign has multiplier one. The conditional mean squared multiplier is $1+b_t^2\le1+u^2$, or zero when the path is deleted. Consequently $\mathbb E_Q L^2\le(1+u^2)^T$.

For **each fixed public sign word**, every source point produces just one action word. The actual support therefore has $Q$-mass at most $K/2^T$, even if the controller uses previous signs to choose its private tests. Cauchy–Schwarz gives
$$
\Pr(G)\le\sqrt{2^{-k}(1+u^2)^T},\qquad
4D(P)\ge u\left(1-\sqrt{2^{-k}(1+u^2)^T}\right).
$$
No assertion that the private seed is independent of the *posterior* transcript is required. In Lean the same second-moment step is a finite induction on the surviving unnormalized mass, combining the two sign branches by the square-of-average inequality and the two action fibers by Cauchy–Schwarz.

Choose $u^2=k/(4T)$. Bernoulli's inequality gives $1+k/(4T)\le(1+1/(4T))^k$, and $(1+1/(4T))^T\le4/3$ by multiplying by $(1-1/(4T))^T\ge3/4$. The expression under the square root is at most $(2/3)^k\le2/3<(5/6)^2$. Thus
$$
\boxed{\quad D(P)\ge \tfrac1{48}\sqrt{k/T}.\quad}
$$

## 2. Exact integer construction

For length $T$, let $H_j$ count sign words with at least $j$ positive symbols, and let $A_j$ be the number of these words beginning positive minus the number beginning negative. Thus
$$
H_j=\sum_{i\ge j}\binom Ti,\qquad A_j=\binom{T-1}{j-1},
$$
where out-of-range binomial coefficients are zero. Choose $j$ with $H_{j+1}\le K\le H_j$. Assign one seed point to each word in the complete tail $H_{j+1}$ and the remaining $R=K-H_{j+1}$ points to **copies of the all-positive word**. The map from seeds to words may be many-to-one. No random sampler or fractional last layer is needed. The endpoints $K=1$ and equality with a complete tail are allowed.

This is a reference program. Emit successive private word symbols ignoring questions and signs. Write $A=A_{j+1}$ and $B=A_j$. Its root imbalance is $A+R$. At every prefix the surviving word multiset is a smaller complete tail, possibly with the extra all-positive copies. Hence the imbalance is nonnegative, and the sum of child imbalances equals the parent imbalance whenever another symbol remains. Indeed the same suffix multiset is invariant under permutations of its remaining coordinates; the sum of the child first-symbol imbalances measures the parent's second-symbol imbalance, equal to its first. At the last symbol the child charges are zero. The [stopping charge](STOPPING.md) is therefore at most $A+R$ without normalization. By reorienting private tests there is a legal plan with
$$
D\le(A+R)/K .
$$
The reference program itself is not claimed to attain this payoff without reorientation.

## 3. Bounding the padding, including a tail that is too small

Put $x=\sqrt{k/T}\le1$ and $c=2k$. For a sign word let $S$ be its signed sum. On a complete tail $H_i$, the sum of $S$ is $TA_i$. The tangent bound $1+y\le e^y$, applied to $y=xS-c$, gives
$$
xT A_i+(1-c) H_i \le e^{-c}(e^x+e^{-x})^T\le K .
$$
The last step uses $e^x+e^{-x}\le2(1+x^2)\le2e^{x^2}$ on $|x|\le1$, $Tx^2=k$ and $e\ge2$. This is a counting inequality over all words, not an approximation to an integral.

In particular $xTA\le cK$ because $H_{j+1}\le K$. One cannot apply that same simplification to $B$ since $H_j$ may exceed $K$. Instead note that $H_j-H_{j+1}=A+B$. If the difference is positive, let $\theta=R/(A+B)\in[0,1]$. Combine the two tangent inequalities with weights $1-\theta,\theta$. Their weighted count is **exactly** $K$, so
$$
xT((1-\theta)A+\theta B)\le cK.
$$
But $A+R=(1-\theta)A+\theta B+2\theta A$. Thus $xT(A+R)\le3cK=6kK$. When $A+B=0$, $R=0$ and the first bound suffices. This proves the formal upper bound $D\le6\sqrt{k/T}$, by a plan on a uniform $2^r$-point source. See [Sandwich.lean](Sandwich.lean).

## 4. A concrete policy for the independent replay

For a more direct executable witness, use the same padded words $X_1,\ldots,X_T\in\{-1,+1\}$. Multiply $X_t$ by $+1$ on the first, third, … request of its coordinate and by $-1$ on the second, fourth, … request. When $T$ is even make one adjustment: before the last move one coordinate has been requested an odd number of times. If the final question names the **other** coordinate, use the previous public sign $Z_{T-1}$ as that last multiplier.

Here is why this particular policy has worst deficit $(A+R)/(2K)$. The multipliers are invertible from public history, so earlier word symbols can be reconstructed. For $t\le T$, conditional on the earlier word symbols and public past, $X_t$ and $X_T$ have the same conditional mean by exchangeability of the remaining multiset. A realized multiplier and question are chosen before $X_t$. Thus in computing the expected signed sum we can replace every $X_t$ by the **same terminal** $X_T$. After conditioning on the first $T-1$ private symbols, its mean $b_T$ is nonnegative and $\mathbb E b_T=(A+R)/K$.

For odd $T$ the alternating multipliers telescope to exactly one coordinate's world sign, bounded below by $-1$. For even $T$ let $i$ be the coordinate that is odd before the last question. It is determined before $Z_{T-1}$ appears. The sum of multipliers weighted by world signs is then either zero or $h_i+Z_{T-1}h_{1-i}$. Even a selector that sees the sign can do no better than their minimum. Its expectation over that sign is at least $-1$, since the sign is independent of the word and the earlier parity. In either case the signed edge is at least $-(A+R)/K$. Equality is achieved in world $(-1,-1)$: for odd length either final parity suffices; for even length take the less favorable of the two last choices after observing the sign.

This direct-policy refinement is a **written proof** plus exact arithmetic checks. The Lean upper bound uses the more general stopping-potential transfer, not this final-sign shortcut.
