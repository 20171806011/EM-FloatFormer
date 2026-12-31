# UMT-1 · What a compressed experiment can still do

**A posterior, information and geometry theory of delayed decisions, local reads and protected revision**

**压缩之后还能做什么？延迟决策、主动读取与受保护修订的统一理论** · [中文导读与主定理](#guide)

### Abstract

An archive does more than answer an old question. Its label fixes the posterior from which a future reader chooses what to observe, whether to stop and how far a protected response can move. We treat those operations as one experiment. Its finite master description is an exact constrained splitting of the row law. A Bellman recursion under a priced change of measure evaluates transcript benefits; a six-term entropy identity accounts for the resource left after serving a primary task. Neither a nat of information nor a spare parameter has a task-independent decision value.

Three conclusions are central. First, the sharp gains at fixed information are sections of a posterior convex hull. Equality of resource cones, not positivity of mutual information, characterizes when exact STOP versus strictly profitable CONTINUE transfers at every nonnegative price. We derive the exact decision value interval at a given optimal information net under separately variable history prices, a minimax binary conversion at each likelihood diameter, and the frontier for increasing answered error under refinement. Second, a strictly positive **universal** redundancy cushion is false. We give a zero-cushion counterexample, prove exact posterior coding theorems with different roles for deterministic and private stochastic encoders, and identify positive thresholds for specified tasks. In an ordered protocol with one shared read budget, even a joint encoder and data-dependent allocations cannot beat the sum, up to constants, of a sensor penalty, a quadratic edit deficit and an optimized combination of primary-depth and frame-estimation penalties. An explicit archive attains that order. Allowing pilots to influence earlier probe allocations can strictly improve it, but the improvement in order disappears when the full-read and deployed error bounds coincide. At the first binding edit the rate can be quartic in the missing radius rather than quadratic. A separate rank law makes the price of limiting the number of editable parameters explicit, even when one change must protect every other site. Third, an invariant quotient can cost no extra reads at all. An unknown output frame can instead raise the minimum archive rate itself. We quantify both effects on cyclic groups and the circle, and exhibit a separate frequency-offset experiment in which the continuous and long-block limits do not commute. At every interior normalized budget in that three-time experiment the limiting gain depends on the logarithmic phase of the alphabet size.

All statements refer to the experiments and units specified below. The proofs neither assume an unfinished sharp asymptotic constant nor use evidence of neural training or a hardware advantage. The rational certificates check finite consequences and, where marked, complete finite interval inequalities in the proofs.

### What a stopping certificate authorizes

Report *optimal net* including the option of stopping, in each loss's own units. Give each history and possible next observation a common price across plans, adjustable independently of the prices on other edges. For a given finite tree menu including stop, let $I_i,\Delta_i$ be the gross information and bounded-loss gains of tree $i$, and let one nat of charge cost $\lambda>0$ in decision units. Write $d_i=\Delta_i-\lambda I_i$. If only the optimal information net $s$ is given, the optimal decision net ranges **exactly** between
$$
 \max(0,\lambda s+\min_{i:I_i\ge s} d_i)
       \quad\text{and}\quad
 \max_i\{d_i+\lambda\min(s,I_i)\}.
$$
See [RG3](#rg3) for the proof and [DR4](#dr4) for tests with fewer price coordinates. The regret of executing a maximizing information tree can be as high as $\max_i d_i-\min_i d_i$. Optimizing the common conversion is therefore a geometric problem. [PC2](#pc2) solves it for binary error with a cap $B$ on the transcript log-likelihood ratio. For every finite $B>0$ a prior-dependent conversion has strictly smaller worst regret than the best prior-independent one. As $B$ tends to zero their leading coefficients per unit $B$ are $(\sqrt2-1)^2/2$ and $1/8$, respectively. With unrestricted likelihood ratio they coincide at $\ln(5/4)/(2\ln2)$. These are worst regrets over the specified posterior class, not point estimates for a known channel.

### How to read the main result

The following is a guide to the hypotheses of [SC4](#sc4), not a claim about every source. The primary task is to recover a bit of an erased bank given a label and local access to the other bank. It is protected before a fresh, correlated calibration panel becomes available. Only after that decision is frozen can the user request a new signed score in an unknown output frame. The score, the old vote and the stopping certificate must use their actual available transcripts. The revision cannot modify the preserved outputs. The channel is a collection of independent raw cells with a pathwise invariant symmetric MAP statistic for the construction; the read and archive algorithms themselves are not restricted to this statistic in the converse.

A first version of the result has a particularly short expression. For the combined law, including insufficient edit rank, see [UM1–UM3](#um1). At the two binding tolerances of [SC1](#sc1), write $r_{\rm clean}$ for the optimal asymptotic rate **before** the edit request with clean primary data and sufficient reads, and let $\epsilon_c>0$ be the price of adding the request in the known-frame limit. For a sufficiently small excess regime, the least label rate obeys
$$
\boxed{\displaystyle
 r^*_{\rm pool}-r_{\rm clean}-\epsilon_c
 \ \asymp\
 \vartheta+
 (4/5-\rho_{\rm edit}\sigma)_+^2+
 \min_{0\le j\le K-d}
 \left\{\frac{\ln(e j_n)}{j_n}+\Delta_g(K-d-j)\right\},
 \quad j_n=\min(n,\max(1,j)).
}
$$
Here $K$ is the shared path cap; a panel of length $d\ge2$ hides all its information from shorter subsets even though its conditional total correlation is the fixed number $\Phi(3/5)$. Both the cap and the specified stopping lookahead must reach $d$. Otherwise there is a strictly positive rate separation. $\vartheta$ is the raw-cell MAP error, $\sigma$ the protected response scale, and $\Delta_g(P)$ the **mean** posterior squared frame error after $P$ pilots. The split in the minimum is **derived**, not imposed: a depth quantile on the panel-completion event prices the primary and frame costs at the same $j$. The exact intercept here is
$$
 r_{\rm clean}=r_{\rm pair}(p,q)+(x-t)\operatorname{atanh}(x_t),\qquad
 \epsilon_c=\{\Phi(4/5)-(4/5-t)\operatorname{atanh}(x_t)\}/1024
 \in[0.00000766587118,0.00000766587119].
$$
The deliberately small mixture in this example forces almost all paths to use the panel. A different fixed-cap experiment [FW8](#fw8) has a larger exact increment in $[0.0039249260453,0.0039249260454]$ nats per position. These are different services, not different estimates of the same constant.


**Scheduling and curvature.** For the same bank targets with a fixed positive deployment reserve, [FI1](#fi1) allows the pilots, panel and bank probes in **any order**. In the above small regime the minimized sum is replaced by $f_n(K-d)+\Delta_g(K-d)$; here $f_n(j)=\ln(e j_n)/j_n$. No path can spend the same probe twice. The proof uses a short pilot screen and reserves further pilots for the small fraction of paths on which the bank can forgo its usual reads. In the clean $C_2$ example [FI5](#fi5) at the fixed SC1 contact with $\lambda=1$, $H\ge d$ for fixed $d$, the FI1 deployment reserve, $\Gamma=\ln n/n$ and $K=n+d$, the price of requiring order, in **excess** rate, is a factor of order $\ln n/\ln\ln n$.

At the old optimum itself, move the design contact to $z=x_t$, reset the paid reliability target to $x=t+w(z-t)$, and set $u=\beta^2+w(z^2-\beta^2)$. For added squared-gain demand $\eta$ with fixed independent pilot allocation the small extra calibration price is instead
$$
 \frac{\Phi''(z)}{2 w D_*^2}
 \left[\eta+u\Delta_g+w(z-\rho_{\rm edit}\sigma)_+^2\right]^2(1+o(1)),
 \qquad D_*=2z-\frac{z^2-\beta^2}{z-t}.
$$
See [QC2](#qc2) for the exact root equation, the zero case and the uniform regime. [QC3](#qc3) proves the resulting two-sided finite resource orders, even for a decreasing TC budget. At the earlier, positive-price contact the additional clean rate is itself asymptotic to $(4w/225)\delta$ when the panel strength tends to zero in [SC6](#sc6). The tangent model has a zero clean increment at zero deficit. An unrelated system can fail even with unlimited storage if the permitted edit is orthogonal to the requested change.

**When the bank cannot spare mistakes.** Let $h=b+\tau-q$ be the deployed bit-error allowance above the full-survivor cap, $L=K-d$ and $R_P$ the posterior variance of the independent frame at pilot count $P$. For either contact above, [ZR1](#zr1) proves that when $K,H\ge d$ the scheduling term for arbitrary interleaving is, up to constants and truncation at the price of dispensing with the panel,
$$
 \min_{0\le j\le L}\left\{ f_n(j)+
      \delta\left[\Delta_g(L)+\mathfrak T_{1-h}(R_{L-j})\right]^k\right\},
 \quad k=1\ \text{or}\ 2 .
$$
Here $\mathfrak T_q$ integrates the lowest $q$ probability mass; it is not a conditional mean. The first power is for the positive-price edit, the second for the first binding edit. At $h=0$ this recovers the ordered price in order. At fixed positive $h$ the expression before truncation is comparable to $f_n(L)+\delta\Delta_g(L)^k$. The sharper statement [ZR5](#zr5) interpolates between these orders for two roots with a moving pilot energy.

**A constrained architecture.** Instead of an editable table allow a single $D$-dimensional real vector, linear through locked features, for each requested correction. It cannot see any record when chosen. Exact protection of the untouched revision outputs and every singleton sign request of positive gain require $D\ge n$. With worst-request total squared perturbation $\mathcal L$ allowed on the other revision outputs, the primary branches still frozen, $D<n$ and unit response range, put $B_D=\mathcal L D/(n-D)$. In the symmetric protocols of [SL4](#sl4) an individual squared gain requirement $u>0$ costs exactly the same archive and reads as a unit-disk mean gain requirement of
$$
               u+\frac{(u-B_D)_+^2}{4 B_D}\quad(B_D>0).
$$
At $B_D=0$ the request is impossible. This is an identity of feasible optima under the stipulated feature-design and permutation assumptions, not a promise about arbitrary given weights. [SL5](#sl5) also gives a deterministic half-log finite overhead on a sign source. [SL7](#sl7) exhibits a four-site case in which the minimum label count rises from three to four.

**Combined law.** What if rank, allowable perturbation, **and** pointwise amplitude restrict the very same update? [UM1](#um1) gives an exact feasibility test and [UM2](#um2) prices all three together with the stopping and read resources, for both orders and every admissible deployment reserve. In the fixed-allocation regime of [UM3a](#um3a), where primary costs are negligible at the scale of the calibration excess, replace $w(z-\rho_{\rm edit}\sigma)_+^2$ in the tangent formula by
$$
 \min\left\{(1-w)h_0^2+w h_1^2:\ h_0\ge0,\ h_1\ge(z-\rho_{\rm edit}\sigma)_+,\ 
 2(1-w)\beta h_0+2wz h_1\ge (u-B_D)_+\right\}.
$$
Take $B_D=+\infty$ for $D=n$. This projection has **three** regimes. In the intermediate one neither adding the two individual penalties nor taking their maximum gives its leading coefficient. The converse must rule out uneven allocation across sites, not just optimize a symmetric construction.

**One finite consequence in a different experiment.** For $60\,000\,000$ fair signs, an old sign reliability of $1/4$ and required squared gain $3/16$, [SF2](#sf2) certifies the minimum fixed width of $11\,323\,325$ bits under either of its two specified protection constraints. It neither enumerates a deployed encoder nor infers an integer by rounding a leading asymptotic term.


### Dependency map

* [M1–M5](#m1) define the common experiment and its hard-row and mean-loss slices. [DR1–DR6](#dr1) compare the **same posterior split** under different losses. [BK1–BK9](#bk1) evaluate which splits a paid adaptive experiment can actually produce. [BL1–BL6](#bl1) force the whole experiment to be invisible until completion, exposing a finite-versus-continuous distinction even at fixed information. [GR1–GR5](#gr1) identify the sharp two-probe binary comparison and quantify how the root dependence charge affects it.
* [RG1–RG5](#rg1) price execution errors and solve the finite-diameter binary problem at a fixed prior. [RG6–RG7](#rg6) quantify the difference between a single per-read tariff and stage-specific prices on the interruption panel of FW1. [PC1–PC4](#pc1) compare knowing the current prior with using one common conversion.
* [GE1–GE4](#ge1) turn a menu of simultaneous posterior requirements into a lower bound and, under stated conditions, exact codes. [ED0–ED3](#ed0) describe the protected response set and refute the universal threshold. [GE5–GE9](#ge5) characterize the zero-increment face and the first nonzero cost of leaving it, including the finite price for a one-sided correction.
* [AR1–AR10](#ar1) prove the hard primary-depth obstruction needed in the rest of the work. The long proof may be read after [FW1–FW10](#fw1). The latter use [AR1K](#ar1k) at moving reference parameters; they do **not** assume a conjecture about the critical window. [RA1–RA9a](#ra1) separate the entropy cost of a uniform label fiber from that of an arbitrary joint law, and give the exact-moment construction. [FW9](#fw9) uses the very same erased bit as the edit target, with no independent calibration source.
* [EQ1–EQ10](#eq1) distinguish local quotient simulation, the physical sensor and an absolute frame. [GX1–GX4](#gx1) make the gauge posterior enter the rate. [SC1–SC7](#sc1) couple all of these to an ordered, adaptive shared hard cap. [FI1–FI5](#fi1) and [QC1–QC5](#qc1) test the role of timing and contact geometry.
* [CL1–CL7](#cl1) resolve three-time aliasing by a lattice limit. [PL1–PL4](#pl1) solve the two-date release problem of an **independent** reference. [ZR1–ZR5](#zr1) couple the frame to every allowed deployment reserve. [SL1–SL7](#sl1) return to Theorem II with a single locked real parameter vector per request. [LH1–LH5](#lh1) treat heterogeneous frozen acquisitions, including failure of the scalar rank bound to be sufficient at small response range.
* [SF1–SF2](#sf1) resolve two finite thresholds. [UM1–UM3](#um1) give the combined feasibility test, resource law and joint marginal price for locked edits. [IV1](#iv1) supplies finite harmonic-power and pilot-error enclosures.
* [Recovery and open boundaries](#synthesis) gives the precise specialization map. [Provenance](#sources) identifies the supplied baselines. A separate [acceptance matrix](UMT_ACCEPTANCE_MATRIX.md) links proofs to executable checks. There is no need for the upstream projects on the replay machine.

### Conventions and notation

All logarithms are natural; a bit of storage costs $\ln2$ nats. Write $h(u)=-u\ln u-(1-u)\ln(1-u)$, $\Phi(v)=\ln2-h((1+v)/2)$, $a_+=\max(a,0)$, and $d(p\Vert q)$ for binary KL divergence. Entropy, divergence and expectations use the true law unless another law is displayed. Total variation is half the sum of absolute differences for probabilities. $\lesssim,\gtrsim,\asymp$ compare by positive constants; $\sim$ means ratio tending to one, and $o$ has its usual ratio meaning. When variables move together, neighborhoods and uniformity are stated in the result concerned. Fixed-length label cap at real rate $r$ means at most $\lfloor e^{nr}\rfloor$ labels for each public tape.

| Global distinction | Local notation |
|---|---|
| Latent truth, free record, transcript | $T$ or a sign, often $W=(M,R)$, then the actual history. A private encoder seed is not free decoder information. |
| Rate slack versus error slack | $\epsilon_{\rm lab}$ for rate. AR's $\varepsilon$ and FW's $\xi$ are endpoint distortion allowances. $\tau$ normally controls excess deployed bit error. |
| Dependence versus endpoint gap | $\delta$ denotes conditional total correlation; $\delta_*=e_*-b$ is a two-bank error separation. Neither is the margin of a decision cell. |
| Information versus paid gain | $I$ and $J$ denote information where specified; prices for risk and log score are separate. A stop sign need not identify a good continuation plan. |
| Depth, lookahead and pilots | $K$ is a path budget, $k$ often the primary cap, $H$ the lookahead when not an entropy, $P$ a pilot count. $\ell$ can denote a loss or a local cap. |
| Bank constants and local calculations | $a,b,e_*,\Lambda$ in AR1 are reused by FW, EQ, GX and SC. Within AR, $M=1-b$ and $B=h'(b)$ are **not** a label or a likelihood diameter. The letter $d$ for AR's entropy root is local; in panel formulas $d$ counts signs. |
| Physical notation | $C_M$ has order $M\ge2$; $U(1)=\mathbb T$ is the circle. In noise formulas $W$ is a fresh proper complex Gaussian with density $\pi^{-1}e^{-\lvert w\rvert^2}$. $\gamma_s$ denotes primary SNR; a subscript $\gamma$ on comparison constants is a fixed noncritical gap. |
| Linear edit and posterior strength | $H$ in $Hu=0$ is a protection matrix, $\sigma$ a protected singular value, $\lambda$ a clipped response radius in FW/GX/SC. A KL price called $\lambda$ in BK has no geometric meaning. |

Local letters are redefined at chapter boundaries: in particular the integer $D$ in SL and UM is the number of editable directions, $h$ in ZR is the deployment reserve, and $G$ in the CL displayed gain formulas is a number, not the symmetry group. The labels below are theorem identifiers rather than a chronology of research. Statements called exact include all stated boundary and tie conventions. Where an assertion is about optimal *order*, no optimal numerical comparison constant is implied.

<!-- UMT-CONTENTS -->
