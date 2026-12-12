# Exact fairness at arbitrary horizons

In this part scores are total matches, without fees. We use the [timing and information pattern](MODEL.md). Write $w$ for nonnegative source weights, $S$ for the current finite subset, and $m(S)$ for its weight. Initially $m(S)>0$; normalization to one is optional.

## Theorem 1. Against all adaptive questions, optimality is local

A fixed deterministic plan guarantees $T/2$ expected hits against every fixed world and public-adaptive question tree **if and only if** at every reachable public prefix, after either possible current question, its action is conditionally fair. This is stronger than a fair unconditional marginal at each time.

**Proof.** Put $s(b)=2b-1$ and $\beta(S,f)=m(S\cap\{f=1\})-m(S\cap\{f=0\})$. For a plan $P$ and selector $A$, let $E_h(S,P,A)$ be the source-weighted expected sum of hits minus misses. At the root it equals $m(S)(2H-T)$, for $H$ the normalized expected number of matches. At an internal node let $q$ be the selector's question, $f_q$ the corresponding private test, and $S_a$ its $a$-fiber. The raw sign is fair even conditional on the source. Thus
$$
E_h=s(h(q))\beta(S,f_q)
+\tfrac12\sum_{a,z\in\{0,1\}} E_h(S_a,P_{qaz},A_{az}).
$$
The empty suffix has edge zero. The source weights of the children already account for the probabilities of their actions; the factor $1/2$ is only for the sign.

For the **same** selector, complementing both world coordinates negates every edge. No transcript law changes. Consequently the minimax upper bound is $T/2$, and any plan attaining it has edge zero for every world and selector separately. In particular its edge is *flat*: independent of the selector for each fixed world.

Flatness descends without needing a child to be minimax-optimal in isolation. Fix a root question, an action and a sign; replace only that child's selector subtree. The parent difference is exactly half the child difference by the recursion. A flat parent therefore has flat children.

Induct on the remaining horizon. Flat children are balanced recursively, so all their edges vanish. Flatness at the parent now forces
$$
s(h(0))\beta(S,f_0)=s(h(1))\beta(S,f_1)
$$
for every world. The worlds $(1,1)$ and $(0,1)$ force both biases to vanish. This proves the necessity at every node. Conversely, zero bias throughout makes every edge zero by the same recursion. Zero-mass branches cause no division: the whole edge there is zero. The sign is a fair *public* label on every branch, not a replacement for conditional private fairness. ∎

## Theorem 2. Exact extraction under a causal interface

A resource description $x$ specifies a relation $L(x,f,y)$: the test $f$ may be used now, and on emission of $a$ the next resource description is $y(a)$. The menu itself does not depend on the exogenous question or sign. The controller may select among legal operations using the current question and public history. Future legal tests may depend on resource state and previous emissions, subject to the same relation. A legal plan supplies legal continuations on the whole tree, even on unused branches. No claim is made for arbitrary interfaces with automatic question-dependent grants, extra private state outside the tests, or new free random draws.

Let $D_0(x,S)$ be true and let $D_{t+1}(x,S)$ mean that some legal $L(x,f,y)$ exactly halves the weight of $S$ and satisfies $D_t(y(a),S_a)$ for both actions. Then a legal optimal plan exists exactly when $D_T(x,S)$ holds.

**Proof.** By Theorem 1 a legal optimal plan is balanced throughout. Fix question zero and sign zero at every level, keeping both possible actions. The resulting pruned tree is a legal sequence of conditional bisections depending only on earlier emitted bits. Conversely, replay such an extractor ignoring the questions and signs. At every child it is legal and balanced, and Theorem 1 applies. ∎

**Unrestricted source.** Equivalently, the source atoms can be partitioned into $2^T$ cells of exactly the same mass. Fix any word of questions and any word of signs, and sort each source point by its action word. The cells are disjoint and exhaustive by determinism. Successive bisections give each mass $m(S)/2^T$; the probability of the signs is not part of the cell mass. Conversely, label the equiprobable cells with all binary words of length $T$ and emit the bits in order. The labels are jointly uniform. With $K$ equally likely atoms, this is precisely $2^T\mid K$; with $p$ fair seed bits, $p\ge T$.

Merely having entropy greater than $T$ is insufficient. Six equiprobable atoms have more than two bits of entropy and admit one exact fair split, but no four equal cells. Conversely the five atoms of weights $(1,1,2,2,2)$ admit the four cells $(1+1),2,2,2$.

**A read-interface witness.** Let the seed be three independent fair bits $(u,v,w)$, with a cyclic menu of tests $u,v,w$ or their complements. Selecting a test and emitting one disables the next test in the original cyclic order; emitting zero disables nothing. There is no private retention of disabled tests other than what the allowed future operations can recover. After the first one, the selected bit is known and just one other distinct independent bit is readable. Three bisections are impossible. With the ordered menu $u,v,w,v\oplus w$, use $u$, then $v\oplus w$, then $w$. The first output can disable only $v$, and the second only $u$. All three emitted bits are jointly uniform. Same source, no extra entropy. The exact dynamic program gives $11/8$ versus $3/2$ total hits at horizon three. The nonattainment and full-attainment arguments here are by hand; the suboptimal $11/8$ value is a finite CPU result.

## Theorem 3. Precommitted questions

With unrestricted tests and $T\ge1$, the benchmark is attainable against all precommitted question words if and only if the private source has a single exactly fair binary test.

**Proof.** The complement argument again forces zero edge for each word. Use a word beginning with $q$ and consisting entirely of $1-q$ thereafter. Compare worlds differing only at coordinate $q$. The whole suffix contribution is unchanged, even though it can depend on the public history, since the public action and sign distribution does not reveal the world. Therefore the first test at $q$ has zero bias. Conversely repeat one fair test every time. For each predetermined question, the action marginal is fair, hence the expected sum is $T/2$ without any conditional fairness requirement. This sufficiency presumes the test can be reused or its output retained. ∎

## Two-round finite-size corollary

For $K\ge1$ uniform source points and unrestricted tests, the optimal expected hits at $T=2$ are
$$
V_{\rm adaptive}(K)=
\begin{cases}1&4\mid K,\\1-1/(2K)&4\nmid K,\end{cases}
\qquad
V_{\rm fixed}(K)=
\begin{cases}1&2\mid K,\\1-1/(2K)&2\nmid K.\end{cases}
$$

**Proof.** For any deterministic plan, fixed world and deterministic selector, the score is a multiple of $1/(2K)$: only the first sign and the source can affect the two actions. The preceding theorems decide when score one can be guaranteed, giving the upper bounds by integrality. For adaptive questions, split the source into blocks of four, each giving two fair bits, plus a remainder of $r=1,2,3$ points if needed. The following rules give at least $1-1/(2r)$ on that remainder. Let $q$ be the first question and $z$ the first public sign.

* $r=1$: first play zero. If asked $q$ again, play one; otherwise play $z$. If $h(q)=0$ the first hit suffices. If $h(q)=1$, the second answer cannot miss when $z=h(1-q)$.
* $r=2$: let $b$ be the fair point label. First play $b$; use $b$ for question zero and $z$ for question one at the second step. The first hit probability is $1/2$ and both second responses match with probability $1/4$.
* $r=3$: on two points first play zero, then use their distinct labels for either second question. On the singleton first play one, then play one for $q$ and $z$ for the other question. The pair contributes $1/3$ in second hits. If $h(q)=0$ the first hits add $2/3$; if $h(q)=1$ the singleton gives $1/3$ first hits and at least $1/6$ second hits.

Each conditional lower bound holds against every selector; averaging over blocks is valid without exposing the block identity. The only loss is $r/K$ times $1/(2r)$. For precommitted questions, split into pairs using a repeated fair bit, plus the same singleton rule for odd $K$. ∎

The all-$K$ shortfall corollary is a written proof, not a claim that Lean has formalized optimal sub-benchmark scores. The exact enumeration checks $K=1,\ldots,8$.
