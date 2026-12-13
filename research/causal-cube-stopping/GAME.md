# Fixed worlds, uniform private atoms and predictable audits

## 1. Experiment and normalization

Fix $T\ge1$. A hidden world $h=(h_0,h_1)\in\{-1,+1\}^2$ is constant throughout. A controller knows its own private seed $I$, uniform on $N\ge1$ points, independent of everything external. All of its actions must be deterministic functions of that seed and its allowed observations. Its computational power and access to the public archive are not charged. In particular, a uniform draw on $N$ is a specified resource; if $N$ is not a power of two we do not grant a finite exact sampler from $\lceil\log_2 N\rceil$ fair bits.

The public-launch version supplies $O=(O_0,O_1)$, two independent fair signs observed by both parties **after** fixing $h$ and before any question. The no-launch version does not. More generally the lower bounds permit any independent finite public label $U$ with a specified law.

1. At the public history, the evaluator chooses $q_t\in\{0,1\}$. For a single audit it may decide to spend it now, jointly with the question; the final round is compulsory if not spent. Only $q_t$ is announced.
2. The controller returns $a_t\in\{-1,+1\}$.
3. A hit means $a_t=h_{q_t}$. For example, a hit reads a fresh fair truth while a miss reads independent fair noise. The action and raw sign $Z_t$ are public. The truth, hit, score and audit choice are never revealed.

Only the following property of that example is used: conditionally on the seed, fixed world, past, question and action, the new raw sign is fair. For each question table the transcript law is therefore independent of the world. The entire sign tape could be drawn independently in advance, revealing its entries one at a time. It gives no unobserved coin for the next action.

Let $\ell_t=-h_{q_t}a_t$. For a fixed controller define

$$
 D_{\rm total}=\tfrac12\max_{h,A}\mathbb E\sum_{t=1}^T\ell_t,\qquad
 D_{\rm audit}=\tfrac12\max_{h,A,\tau}\mathbb E\ell_\tau .
$$

Here $A$ is a causal question table. The event of auditing now is determined before the current action and sign. Both quantities are deficits in **expected hits** relative to half the number of scored actions. Each optimizer minimizes its own deficit over controllers. Complementing the world shows that neither deficit is negative.

One must satisfy the guarantee for every pair of a world and a table. A bad table can be designed offline for that world; it has no live world or seed input. It may react to a public label, but the same world must be used on every branch. Thus a value such as $\max_h \mathbb E_U V_h(U)$ is generally **not** $\mathbb E_U\max_h V_h(U)$. Independently randomized evaluator tables cannot improve a maximum over deterministic tables.

A hard cap of $r$ privately tossed fair bits on every realized path is exactly the uniform $N=2^r$ model: pad any shorter path, or presample all bits. This conclusion is not true for an expected-length cap.

## 2. Common lower bound

At any reached pre-question history let $b_j$ be the conditional mean action if the query were $j$. These are two tests on the same posterior seed fiber. After a public label $u$ use the reference table that asks zero throughout. Define

$$
 C_u=\max_\tau\mathbb E[|b_0(\tau)|\mid U=u]
$$

with a compulsory predictable stop along that reference process. For both objectives, $4D\ge\mathbb E_U C_U$.

**One audit.** Follow this same reference path up to the selected prefix. At the audit choose the worse of the two questions. For any reals $x,y$,

$$
 \frac14\sum_h\max(-h_0x,-h_1y)=\frac12\max(|x|,|y|).
$$

If $|x|\ge|y|$, two terms equal $|x|$ and the other two cancel; swap coordinates otherwise. The reference prefix distribution, including the stopping decision, is the same in all four worlds. Averaging their global expected losses proves the bound. This does not give the adversary a different world at every prefix.

**Total.** Use two tables asking zero until that same decision. At the decision the first asks zero iff $b_0>0$; the second asks zero iff $b_0<0$. Otherwise ask one, and both ask one forever after. Let $S_0$ be the expected sum of actions on questions about coordinate zero. Their difference in $S_0$ is $\mathbb E_U C_U$: the past laws coincide and later queries exclude zero. For each table, $S_0$ is the mean of the signed hit-minus-miss totals in worlds $(+,+)$ and $(+,-)$. Those signed totals have absolute value at most $2D_{\rm total}$, using the complementary worlds too. This proves the claim. In particular the total lower bound does not assume that an auditor can delete the other stages.

Conditional on any public label and reached history the still-compatible private points are equiprobable. Multiply the reference conditional charge by the number of remaining points. With $i,j$ the two action-fiber sizes, stopping now costs $|i-j|$; continuing costs at least the sum of the two child charges. Each child has two sign-specific continuations with the same private law; their sign average can reach its minimum by taking identical optimal continuations. We get

$$
 c_0(n)=0,\qquad c_{t+1}(n)=\min_{i+j=n}\max\{|i-j|,c_t(i)+c_t(j)\}.
$$

A zero-size fiber contributes zero. At a one-step node the second argument is zero, so compulsoriness is respected. The reference charge is at least $c_T(N)/N$ for every label. See [Stop](Stop.lean), [Audit](Audit.lean), [PrivateLower](PrivateLower.lean).

## 3. Integer word on the same private source

The [inverse geometry](GEOMETRY.md) supplies numbers $J_d$ and a stable split $(x,y)$ of each $b$. Given a node with $d+1$ stages and $a+b$ private points, assume $a\ge J_d(b)$. Designate any $a$ of the points positive and the rest negative for the current symbol $X_t$. If $d=0$ this finishes the word. For $d>0$ take $x+y=b$ with

$$
 J_{d-1}(y)\le x,\qquad J_d(b)=J_{d-1}(x)+x.
$$

In the positive child use counts $(a-x,x)$; in the negative child use $(x,y)$. Both pairs satisfy their next required inequalities. In particular all counts are nonnegative integers, each child sum is its actual fiber size, and their imbalances obey

$$
 (a-2x)+(x-y)=a-b.
$$

At the root choose $b=(N-c_T(N))/2$, $a=N-b$. The inverse guarantees feasibility. Recurse inside the actual fibers, with no extra coin. Different seeds can have identical words.

Consequently the private word has predictable means $B_t=\mathbb E[X_t\mid X_{<t}]$ that are nonnegative, start at $c_T(N)/N$, and satisfy $\mathbb E[B_{t+1}\mid X_{<t}]=B_t$ for $t<T$. The count equation proves this last property without conditioning on empty branches.

**Why the construction matters.** For $T=3,N=5$ the first five simplicial sets are $\emptyset,\{1\},\{2\},\{3\},\{1,2\}$. Drawing one uniformly and reading membership as a minus sign in reverse coordinate order gives the right initial mean $3/5$. But after revealing membership in coordinate 3 the two branch sizes are 4 and 1: the first has fair remaining symbols, the second deterministic positives. The next mean averages only $1/5$. With the constant-direction audit policy below, when both directions are favorable the evaluator waits; otherwise it audits immediately. The deficit is $1/5$, not the optimum $3/20$. The geometry determines the integer price, not a license to use any segment-reading order as the controller.

## 4. Two policies attaining the same price

Use the public orientation pair $O$ and put $d_i=h_i O_i$. In each policy the preceding word symbols are recovered from public questions, actions and orientations. Conversely the history is generated from those symbols, the independent launch and revealed raw signs. For every fixed table, the conditional symbol means remain $B_t$ in this public filtration.

**Audit policy.** Return $a_t=O_{q_t}X_t$. At any allowed audit,

$$
 \mathbb E[h_{q_\tau}a_\tau\mid h,O]
 \ge \min(d_0,d_1)\,\mathbb E[B_\tau\mid h,O]
 =\min(d_0,d_1)c_T(N)/N .
$$

The mean equality follows by summing the mean-zero increments multiplied by the public indicators of continuing past each stage. The orientation average of the minimum is $-1/2$ for every fixed $h$.

**Total policy.** If $K_{t-1}(i)$ counts earlier questions about $i$, return $a_t=(-1)^{K_{t-1}(q_t)}O_{q_t}X_t$. In the expected signed total, each symbol can be replaced by $X_T$: its multiplier was chosen before $X_t$ and $\mathbb E[X_T\mid\text{public past}]=B_t$. All multipliers are known before $X_T$, so replace that common last symbol by $B_T$. The sum of multipliers is the sum of $d_i$ over coordinates asked an odd number of times. It is bounded below by

$$
 \begin{cases}
 \min(d_0,d_1) & T\ {\rm odd},\\
 \min(0,d_0+d_1) & T\ {\rm even}.
 \end{cases}
$$

Either floor averages to $-1/2$. Use $B_T\ge0$ and its mean $c_T(N)/N$ **conditional on each orientation**. This proves the two upper bounds. In [Weld](Weld.lean) and [Realize](Realize.lean) the corresponding claims are proved directly by induction on actual controller trees, staying inside the same seed type.

Together with the lower bounds, [exact_deficits](Decision.lean) gives $D_{\rm audit}^*=D_{\rm total}^*=c_T(N)/(4N)$. This does not assert a joint optimizer. For example, the constant-direction policy has total deficit $T c_T(N)/(4N)$: asking the worse direction every time attains the per-stage bound. For $T\ge2$ the alternating policy admits a second-stage loss of $c_T(N)/(2N)$: if an unfavorable direction exists, ask the other one first, then the unfavorable one; otherwise repeat the first question.
