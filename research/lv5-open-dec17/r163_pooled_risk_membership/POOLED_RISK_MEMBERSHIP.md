# Positive pooled risk does not remove the membership bottleneck (R163)

This extends the chosen membership graph model of R162 beyond exact certification. An agent need not recover the hidden map, and may fail on some qualification histories, raw records, tasks and maps. Even so, any fixed advantage over guessing has the exponential membership-call price in a useful low-read regime.

## Interface and criterion

An unknown map A:F₂^r→F₂^c is uniform over linear maps for the lower-bound experiment (a worst-fixed-map risk bound implies this pooled guarantee). A qualification call specifies x and y and gets the single truthful equality bit [Ax=y]. Calls adapt to arbitrary past answers, have a deterministic hard cap T, and may use arbitrary computation and independent random coins. A chosen aligned label instead reveals the whole c-bit vector Ax; they are not interchangeable per-call information or price. Qualification precedes any access to the new independent fair raw bits (X,U). Later x is uniform and the decoder receives (x,Ax) as an authenticated task label. It sees that direction and at most q single-cell reads from B committed payload bits, adaptively, and predicts the signed parity with mean correlation at least ρ=1−2ε. The mean covers A, qualification and codec coins, raw and x; there is no per-transcript acceptance or requirement to output A. Read-only metadata may not contain the raw word. We charge the full query header and qualification reply alphabet separately. The actual future label is available only at read time.

## Leaf count for good deployment laws

Fix a raw-independent tape and a deterministic qualification leaf. For each named (x,y), let C(x,y) be the expected product of decoder and true parity signs on uniform raw under this sealed code. R160's depth-q degree and Bessel proof gives Σ_(x,y) C(x,y)^2≤D, where D=Σ_{i≤min(B,q)} binom(B,i). Invalid-for-some-law query directions are permitted as mathematical test inputs, and any unspecified branch can return a constant. Fix 0<β<ρ and t=β/2; call a map β-good in its leaf if its mean signed correlation over x is at least β. For every β-good map, at least fraction g=(β−t)/(1−t)>0 of x have C(x,Ax)≥t: otherwise assigning even correlation 1 to the good labels and t to the remainder would not reach β. Write n_x=|{y:C(x,y)≥t}|, so Σ_x n_x≤D/t².

A leaf with j novel YES marks fixes the map on their j-dimensional span H. There are at most binom(T,j) such leaves, even adaptive and with early stops: record only YES timestamps at x outside the known span; outside it any unmarked reply was NO, and inside all replies are forced by the known images, so the transcript and stopping rule can be replayed.

Let k be the largest integer between 0 and r satisfying 2^(k−1)≤g·2^r/2 for k≥1 (otherwise k=0); thus k=r−O(log(1/β)) for fixed β. If j≥k, any leaf already fixes at least j independent images, so contains at most 2^{c(r−j)} maps. If j<k, select k−j random ordered x extending the span. For each β-good map, at every step at most 2^(k−1) of the marked-good points can have become unavailable, so conditional probability for a good point is at least g/2. For each fixed extension, at most product n_x different image sequences are good along it, each with 2^{c(r−k)} completions; old transcript NOs only reduce that count. The denominator of the uniform extension probability is a product of (2^r−2^i) with i<k, each at least 2^(r−1). Dropping distinctness restrictions in the numerator bounds the mean product by (2D/(t²2^r))^(k−j). Double counting over maps and extensions and dividing by (g/2)^(k−j) bounds the β-good maps **in that leaf** by 2^{c(r−k)}L^(k−j), with L=4D/(g t²2^r). This is a necessary bound even if NO answers helped the deployment code.

Hence the following finite inequality holds without a per-leaf or minimax guarantee:
\[
\frac{\rho-\beta}{1-\beta}
 \le \Pr(\text{β-good})
 \le \sum_{j=0}^{\min(r,T)}\binom Tj\,2^{-c\max(j,k)} L^{(k-j)_+}.
\]
The left follows from the mean correlation and its maximum 1; the right sums fixed-tape leaf counts under uniform A and then averages the independent tapes. Unlike a generic weight on possible maps, this remembers how many independent YES constraints each terminal transcript paid for.

If L≤2^(c−1), each summand is at most 2^(−k)(2T/2^c)^j/j!: for j≤k absorb (L/2^c)^(k−j)≤2^(j−k), and for j≥k the factor 2^(j−k) is ≥1. Thus
\[
 T \ge 2^{c-1}\left[k\ln2+\ln\frac{\rho-\beta}{1-\beta}\right].
\]
For fixed ε<1/2, fixed q and a fixed multiple of the R160 known-graph width, D=O_q(2^r). For c sufficiently large relative to these constants and r sufficiently large relative to ε, this is Ω_{ε,q}(r·2^c); R162 exact membership scanning uses ≤r(2^c−1) calls and installs the zero-error split code at the corresponding width order. Achievable order therefore remains sharp despite the very permissive pooled risk guarantee. At larger B, growing q, shrinking accuracy margin, or small c the finite condition can be loose or vacuous. The result does not prove that every positive-risk optimizer learns the whole map, or that every individual law sees the same risk.

## Achievable coarse control, truthful comparisons and limits

If the encoder learns A only on a fixed h-dimensional subspace H, encode the task family for H and guess fairly outside; correlation is exactly 2^(h−r) on each map. The common-code archive can exploit this genuine error concession. The special H={0} needs one cell storing X and no calibration; its advantage is exponentially small as r grows, so it does not contradict the fixed-advantage theorem. At ε=1/4 one may learn only a codimension-one part, and this can save one basis search without changing asymptotic fixed-risk cost. Chosen complete aligned labels learn the whole map in r calls; passive matched labels take r+log₂(1/δ) to within constants for confidence under the stable rank model. If trials are reset or mispaired, these learn a different law: production can switch after precisely the same qualification logs. Independent held-out matched confirmations at predeclared nonzero x still test the R162 reset alternative for a fixed installed prediction, not all possible drift or positive-risk residual error. No real telemetry, wave capture, model, or hardware work was performed.

## Replay

Run python3 audit.py | cmp - audit.json. The runner independently checks synthetic Walsh correlations from raw words, map-rank and error histograms, adaptive transcript-mark reconstruction, and explicit scale numbers. The general proof, not those finite checks, covers arbitrary nonlinear archives, hard adaptive calls and independent randomization.
