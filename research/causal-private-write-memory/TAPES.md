# A single tape for all stopping words

Keep the [same pre-read writer and deterministic stop plan](MODEL.md). For each word $w$, an outcome of the initial and transition coins determines the current name $I_w$. Put

$$
\mathcal B_w=\{\omega:\operatorname{actualLoss}(\operatorname{stop}(I_w(\omega)),x_w)>31/32+\delta^2/32\}.
$$

This is an event of **private write coins only**. Inside it, actual loss means expected loss over the truth signs, physical observation and late question, conditional on the fixed name at $w$. There are no private read coins here. No physical observation is made in the process of checking a prefix.

One coupling across counterfactual words is to use the same initialization draw and the same $t$-th write draw at every length-$t$ prefix. Neither the draw index nor any previous draw is readable. Only the joint process on prefixes of one fixed input ray matters below. Other couplings with the same law along that ray give the same obstruction. Merely fixing a tape and appealing to deterministic stationarity would be invalid: the sequence of frozen draws could depend on the date.

## A single deterministic input ray suffices

Write $A$ for the first neutral letter. Suppose

$$
(m+1)(4\delta)^p<1 .
$$

Choose an integer $k>\delta^{-p}$ and let $H=m(k+1)$. Repeat the fixed block $B_1 A^H$ forever. Test the $H+1$ prefixes in each block immediately after $B_1$ and after each subsequent neutral write. Let $\mathcal F_\ell$ be the union of the corresponding events $\mathcal B_w$ in block $\ell$.

For each name $i$, choose a most likely successor $f(i)$ on $A$. Its conditional probability is at least $1/m$. After the load the physical inverse age $x^{-p}$ lies in $[1,2]$, regardless of the old state. Condition on the past **including the load** and call the resulting name $i$. Among $i,f(i),\ldots,f^m(i)$ there exist $0\le a<b\le m$ with the same name. Set $j=a+k(b-a)$. Then $k\le j\le H$ and $f^j(i)=f^a(i)$. On the path following $f$:

* At $a$ the inverse age is at most $2+a\le m+1$, so $x_a>4\delta$.
* At $j$ the inverse age exceeds $\delta^{-p}$, so $x_j<\delta$.

Their distance exceeds $3\delta$, impossible for one conditional stop plan passing at both. The event of following the specified successors throughout this block has conditional probability at least $m^{-H}$. It implies $\mathcal F_\ell$; the bad prefix need not be at a predetermined location in the block. This bound is uniform in the load outcome and all past names. Repeated conditioning gives

$$
\Pr\left(\bigcap_{\ell=1}^{n}\mathcal F_\ell^c\right)
\le (1-m^{-H})^n .
$$

Block failures need not be independent. The all-word success event is a subset of every finite survival event above. Its probability is therefore zero. It follows that even strictly positive probability of simultaneous success requires

$$
1\le (m+1)(4\delta)^p\le 2m(4\delta)^p.
$$

The deterministic [cyclic construction](Frontier.lean) with phase count 1 and $\eta=0$, converted to point-mass transition rows in [Simultaneous.lean](Simultaneous.lean), uses at most $2U_p\delta^{-p}$ names and passes at every word. Hence the simultaneous order is attained with probability one. This proof uses repeated loading; the single unary trajectory does not provide repeated fresh trials at high physical states. It is also not a theorem for a finite time horizon or nonstationary transition rules.

## An exact two versus three example

Fix $p=2$ and $\delta=3/10$, i.e. excess loss at most $9/3200$. The two minima are exactly **2 names for fixed-word expected risk** and **3 for positive-probability simultaneous success**. This sharpening of the constants is a written proof plus the independent [exact arithmetic checks](oracle.py), not a specialized Lean result.

**Fixed word.** Use commands corresponding to centers $3/4$ (high) and $1/4$ (low) and the common sign report. Start high, and write high on either load. This resets the name, **not** the physical state. On either neutral letter a high name stays high with probability $2/3$; a low name stays low. After $j$ neutral inputs since the latest load or initialization, the high probability is $\alpha=(2/3)^j$ and

$$
1/\sqrt{j+4}\le x\le1/\sqrt{j+1}.
$$

The expected normalized excess is bounded by the mean squared center error

$$
x^2-(1/2+\alpha)x+1/16+\alpha/2 .
$$

For $j=0,\ldots,7$ this convex polynomial is at most $3/40$ at both endpoints. To check each endpoint put $y=j+1$ or $j+4$, $C=1/y+1/16+\alpha/2$, $D=1/2+\alpha$. Check $C\le3/40$ or $y(C-3/40)^2\le D^2$. For $j\ge8$, $x\le1/3$, so the bound is at most $1/16+(2/3)^8/2=8609/104976<9/100$. One pre-read name is impossible: a single plan cannot pass at 1 and at all $x_j$ tending to zero, since the chord from 1 to 0 is $2/\sqrt5>6/10$.

**Simultaneous upper.** Deterministically track $j=0,1,\ge2$ using three names. Use respective centers $3/4,1/2,3/10$. Physical states lie respectively in $[1/2,1]$, $[1/\sqrt5,1/\sqrt2]$, $[0,1/\sqrt3]$. The absolute error is always at most $3/10$.

**Simultaneous lower.** Repeat $B_1 B_1 A^{10000}$. The coordinate $z=x^2$ is at least $3/4$ after the two loads, and at least $3/7$ after one neutral input. On any most likely successor map with at most two names, the name at neutral step 10000 equals one at step 0 or 1: these either exhaust the names or the initial name is fixed. At either early date,

$$
\|V(x)-V(0)\|^2=\frac{4z}{4+z}\ge\frac{12}{31}>(61/100)^2 .
$$

At step 10000, $x<1/100$ and the chord to zero is at most $x$. The same name must thus pass at states with chord greater than $6/10$, impossible. As above the conditional probability of a block failure is at least $2^{-10000}$, enough for a zero probability of simultaneous success over all finite words. No practically short waiting-time estimate is asserted.
