# Which late edit directions can one phase bit cover?

**The largest untested angular gap, not the number of questions, sets the cost.** A single cached bit predicts two orthogonal projections of an unknown unit phasor with best possible worst absolute error $(1+1/\sqrt2)/2$, about **0.85355**. A direction known before encoding costs only **0.5**; an unrestricted direction revealed after encoding costs **1**. The same argument solves any finite nonempty menu.

## Contract and formula

The encoder sees a unit planar vector $z$ and writes one of two messages. Only then does the decoder learn $u$ from a *known finite menu* of unit directions and predict the scalar $z\cdot u$. Take the supremum of absolute error over all $z,u$, and optimize over arbitrary deterministic encoders and scalar readouts. Directions opposite up to sign are equivalent since the requested sign is disclosed. Sort distinct axes modulo $\pi$ and let $g$ be the largest cyclic gap, **including wraparound**. For one distinct axis, $g=\pi$. Then
$$
 E^*(U)=\frac{1+\cos(g/2)}{2}.
$$
For two axes separated by the smaller angle $\phi\in[0,\pi/2]$, $g=\pi-\phi$ and $E^*=(1+\sin(\phi/2))/2$. For $m$ equally spaced axes it is $(1+\cos(\pi/(2m)))/2$. Duplicating, negating, or inserting directions without reducing the largest gap cannot change this minimax error.

In the [coherent overwrite model](https://github.com/20171806011/EM-FloatFormer/commit/271468b0faf3fcb4a65ef06c835cc70650bd3082), the old power $R^2$ and the replaced window/old value are known. Post-edit power is $R^2+d^2+2Rd(z\cdot u)$ for replacement increment $du$ and unit old-sum direction $z$; the absolute power error here is therefore **$2Rd E^*(U)$**. The sham arm is still exact. No original waveform, model checkpoint or physical acquisition was run.

| Future axes (degrees, modulo 180) | Largest gap | Exact normalized one-bit error |
|---|---:|---|
| 0; or 0 and 180 | 180° | 1/2 |
| 0 and 30 | 150° | (1 + sin 15°)/2 ≈ 0.62941 |
| 0 and 60 | 120° | 3/4 |
| 0 and 90 | 90° | (1 + 1/√2)/2 ≈ 0.85355 |
| 0, 60 and 120 | 60° | (1 + √3/2)/2 ≈ 0.93301 |

In particular all *pairs* in the three-axis menu cost 3/4 on their own, but a bit serving the whole menu cannot achieve 3/4. For a preannounced single query, the response ranges over $[-1,1]$, so splitting that interval in half gives and requires 1/2 regardless of menu size. This benchmark is for uniformly guaranteed scalar forecasts, not average accuracy, stochastic expected loss, or reconstruction of one physically feasible unit phase per message. Even the optimum scalar predictor below need not correspond to a unit phasor.

## Why arbitrary cache fibers cannot do better

**1. Extremes force an orientation.** Any scalar one-axis projection attains the full interval $[-1,1]$; two intervals of radius $e$ cannot cover it unless $e\ge1/2$. Assume $e<1$, the only potentially competitive case for a finite menu. For each axis, the states giving projection $+1$ and $-1$ must lie in different message classes. Orient the axis as $v_i=\pm u_i$ so that the first class contains its positive extremum. Thus every first-class projection $p_i=z\cdot v_i$ must lie in $[-t,1]$; every second-class projection must lie in $[-1,t]$, where $t=2e-1$. These are the *largest possible* intervals of width $2e$ anchored at those extrema, regardless of which code or nonlinear response was used. Conversely, if their two Cartesian products cover all physical projection tuples, returning the interval midpoints gives error at most $e$.

**2. Exact price for one orientation assignment.** A tuple fails both boxes precisely if some $p_i<-t$ and some $p_j>t$. Let $D$ be the largest ordinary shorter angle between any two oriented $v_i,v_j$. For every $z$, $p_j-p_i\le |v_j-v_i|\le2\sin(D/2)$. So $t\ge\sin(D/2)$ suffices, including equality. If a pair has positive chord $2s$, the unit state $z=(v_j-v_i)/|v_j-v_i|$ has $p_i=-s,p_j=s$; when $t<s$ it misses both, proving necessity. For a singleton $D=0$ and the basic bound $e\ge1/2$ suffices.

**3. Optimal orientation, not an arc assumption.** Lift all axes to both endpoints on the ordinary $2\pi$ circle. Color one endpoint of each signed axis positive and its antipode negative. Every angular gap between consecutive lifted endpoints is at most $g$, for these gaps are the original gaps repeated twice. Traverse the sorted lifted points from any positive endpoint to its antipode: there must be a pair of consecutive, oppositely colored points separated by an angle $h\le g$. Their two **positive** representatives are separated by the shorter angle $\pi-h$, hence $D\ge\pi-g$. This applies even to orientations whose positive representatives are not contained in any semicircle. Conversely, cutting the projective circle across a largest gap gives one representative of every axis in a real interval of width $\pi-g$, so $D\le\pi-g$. Substitute into step 2.

**A particularly simple optimal encoder.** After choosing this optimal interval, let $b$ point along its midpoint. Write just the sign of $z\cdot b$ (ties arbitrary). On the positive half-circle every oriented projection is at least $-\sin((\pi-g)/2)$, since each oriented axis is at most $(\pi-g)/2$ from $b$. The opposite half-circle obeys the mirror bound. For the oriented axis output the corresponding signed interval midpoint, $\pm(1-E^*)$, and then undo that axis's orientation choice. One sign comparator therefore realizes the arbitrary-code optimum. The proof does not require that every optimal encoder be of this form.

## Scope, relation to prior work, and replay

The earlier [continuous-direction frontier](https://github.com/20171806011/EM-FloatFormer/commit/271468b0faf3fcb4a65ef06c835cc70650bd3082) permits an adversarial direction chosen anywhere on the circle; it is **not** a lower bound for a finite menu. This result prices that gap, even when the same old phasor can answer every question. The earlier [coarse per-tone sign certificate](https://github.com/20171806011/EM-FloatFormer/commit/174c9eaf9c44b84699a01ad654fc01d8bacd30d1) and [same-waveform QPSK pairs](https://github.com/20171806011/EM-FloatFormer/commit/6462a6ae04c2d96a72b70d69b69e1ba21f36896e) are different output/receiver contracts. Geometric two-center and axis-parallel covering are established areas; for example [Katz, Kedem and Segal](https://cris.bgu.ac.il/en/publications/discrete-rectilinear-2-center-problems-4/) treat finite planar inputs with **data-constrained** centers. We do not claim priority in geometry. Here the input is an entire projected phase circle, there can be many scalar coordinates, and the two prediction vectors are unrestricted.

Run Python 3 using only the standard library; then use Lean 4.36.0 (611c117) with mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 on LEAN_PATH:

    python3 -B replay.py | cmp - EXACT.json
    lean --trust=0 -DwarningAsError=true -o Menu.olean Menu.lean > actual-axioms.txt
    cmp actual-axioms.txt LEAN.txt
    LEAN_PATH=".:$LEAN_PATH" leanchecker Menu
    sha256sum -c SHA256SUMS

Two independent replay paths:

- Directly on the 24 old phases at 15° increments, compute all scalar response differences for each of 63 nonempty menus drawn from six axes at 30° intervals. Using exact elements in $\mathbb Q(\sqrt2,\sqrt3)$ with certified rational sign bounds, build the incompatibility graph on the *old states*. A two-message encoder exists iff this graph is bipartite (each color's coordinate intervals admit midpoints). At the proposed error all 63 graphs are bipartite; excluding equality all 63 are not. These 126 decisions do not assume interval phase bins, orientation symmetry, or any specific encoder. Both extremal source phases and relevant chord witnesses land on this grid. For general menus the proof, not a grid assumption, provides the result.
- Exhaustively choose every nonempty subset of equally spaced projective grids of sizes 1 through 10 (2,036 menus); test all 44,281 orientation assignments up to a global flip and compare the minimum signed diameter with the largest-gap formula using exact integer steps. No trigonometric tolerances.

14 Lean declarations kernel-checked: the extreme split and anchored interval constraints, box coverage versus pair obstruction, exact signed chord witness algebra, existence of an adjacent color change, the resulting diameter lower bound **given** the gap/flip angle hypotheses, and an interval-width upper bound. The embedding of angles, trigonometric monotonicity, arc construction, and end-to-end minimax statement are written proofs rather than a single Lean theorem. No claimed zero error for real RF or a trained model.
