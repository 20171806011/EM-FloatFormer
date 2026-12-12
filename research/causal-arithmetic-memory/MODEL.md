# The experiment and the price of a missing reference

## Two mechanisms, one observed stream

Fix a known real $w\in[1/2,1]$. The mode $\theta\in\{0,1\}$ is fair initially and **never changes**. The binary truth $H_0$ is independently fair. In each ordinary slot:

1. Obtain independent fair bits $A,U$ and an independent flip $N$ with probability $1-w$ of one. Generate $B=\theta\oplus U\oplus N$. Only $o=(A,B)$ is visible. The ordinary port input $U$ is **unlabelled**. These fresh sources are independent across slots conditional on the mode.
2. Given the previous bit $i$ and $o$, draw the new truth using a fresh random source:
   $$\Pr(H'=1\mid i,o,\theta)=
   \begin{cases}
    1/8+i/2+A/4,&\theta=0,\\
    1/8+(1-i)/2+B/4,&\theta=1.
   \end{cases}$$

All truth transition probabilities lie in $[1/8,7/8]$. The mode changes the sign of dependence on the preceding truth, not just the name of an input. Both candidate filters process **the same observed letters**. The posterior mixture over modes need not contract for different priors: our strict contraction statement concerns the mode-conditioned truth filters and their product at the specified prior.

Every ordinary word of length $n$ has probability $4^{-n}$ under **each** mode. Thus the posterior mode weights remain $1/2,1/2$. The two posterior truth probabilities, conditional on mode and word, are $1/4+x/2$ and $1/4+y/2$. From the transition matrix these normalized coordinates start at $(1/2,1/2)$ and update by

$$F_{A,B}(x,y)=\left(\frac{x+A}{2},\frac{1-y+B}{2}\right).$$

Both coordinates stay in $(0,1)$. These affine updates contract sup distance by exactly $1/2$. Histories can agree perfectly as predictors of the future ordinary sensor stream yet give different predictions for truth and different ways of interpreting the reference.

## Where intervention enters

At any word, including the empty word, freeze the truth and stop ordinary evolution. One optional intervention clamps a **new** port $U_*=0$ and observes $R=\theta\oplus N_*$ with independent flip noise of the same specified law. It does not update the truth. The reference is conditionally independent of past measurements and hidden truth **given** $\theta$; not marginally independent of everything. Setting the port is a physical permission, not a function applied to pre-existing $B$'s.

By contrast, any fresh ordinary $B_*$ with an unobserved independent fair port remains conditionally fair even given the mode, frozen truth and word. Repeating such passive samples or postprocessing old data cannot improve the full-word passive decision. Continuing the original running process would also change the current truth; that is not the comparison. Observing $U$ during old operation, receiving labelled calibration examples, intervening earlier, or reading the hidden truth are different experiments.

The intervened $R$ is marginally fair conditional on the word. Posterior mode mass on $\theta=R$ is $w$. Write
$$h_0=w x+(1-w)y,\qquad h_1=(1-w)x+w y.$$
The truth probability after seeing $R=r$ is $1/4+h_r/2$. Without the reference replace $h_r$ by $\mu=(x+y)/2$.

## Decision and memory contract

After the stop, the pre-read name and receipt may be used once to produce a post-read name. Both inputs to that rewrite are then unavailable. An independent fair question $j\in\{0,1\}$ arrives **after** that rewrite. Its threshold $q_j=(1+j)/3$ sets the false-positive price $t_j=1/4+q_j/2$ and false-negative price $1-t_j$. Correct reports cost zero. The answer is a bit. For normalized score $u$ the loss difference (report 0 minus report 1) is $(u-q_j)/2$. The canonical minimizing report is one at equality and above. Equality is not required for zero excess.

A machine has a fixed start name, a deterministic homogeneous transition from (name, letter) to name, a rewrite from (name, receipt) to post-name, and an answer from (post-name, question). A passive rewrite ignores the receipt; it need not perform an actual read. Any optional skip can be simulated by a receipt-insensitive row, as there is no read fee here. Fixed transition tables can depend on $w$ and $\varepsilon$ and are not charged. No clock, word log, readable seed, persistent hidden real, or free question preview. Width counts possible persistent names, not compute or transient evaluation workspace; fixed register bits are rounded-up base-two logs separately before and after the read.

Let $T(r,j)$ be the induced report table at a word. Subtract the optimal full-history **active** risk at that same word. The two fair marginals for receipt and question and the loss difference give

$$
\Delta_w(z,T)=\frac18\sum_{r,j}|h_r(z)-q_j|\,
 {\bf 1}\{T(r,j)\ne{\bf 1}[h_r(z)\ge q_j]\}.
$$

A machine works if $\Delta_w\le\varepsilon$ for every finite word. Conditional risk averages over physical randomness, not the choice of word. The definition compares against an available intervention, not a clairvoyant mode label. At a single cut with unrestricted access to the old word, recording the pair of score buckets (below both thresholds, between, above both) costs at most $3^2=9$ names. Post-rewrite one selected bucket suffices. Conversely the words $(0,0)$, empty, $(1,1)$ give scores $1/4,1/2,3/4$ for either receipt. Each of the three distinct answer vectors is forced if $8\varepsilon<1/12$, proving the three-name post-read lower bound.

## Passive price

The best passive response is to threshold $\mu$. For each question use $|a+b|+|a-b|=2\max(|a|,|b|)$ with $a=\mu-q_j$ and $b=(2w-1)(x-y)/2$. With $g=2w-1$ and $s=g|x-y|/2$, the conditional passive optimum minus the conditional active optimum equals

$$
\frac18\left((s-|\mu-1/3|)_+ + (s-|\mu-2/3|)_+\right).
$$

We have $s\le g\min(\mu,1-\mu)$. Each positive term alone is at most $g/3$: the distance of $\mu$ from the nearer endpoint is at most $1/3+|\mu-q_j|$ and $g\le1$. If both terms are positive their sum is at most $g-1/3$. The limits $(x,y)=(2/3,0)$ and $(1,0)$ attain the two competing bounds when each dominates. Reachable words approach both by the dyadic blocks in [the proof](PROOF.md). Hence the exact supremum is $\Gamma(w)=\max\{g/3,g-1/3\}/8$, even if the limiting point is not itself reachable.

Optimizing over arbitrary full-history passive reports cannot lower this supremum. Random mixtures of passive decisions also cannot beat their pointwise minimum. Conversely the reference-blind finite canonical encoder for accuracy $1/2$ computes precisely this passive report for any actual $w$. Thus the full-word passive price is achievable online by a finite machine; the obstruction below $\Gamma$ is **not** a shortage of old memory.
