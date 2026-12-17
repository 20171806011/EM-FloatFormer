# M7: two fixed coherent reads simulate active sensing with at most three extra old bits

For any fixed finite physical angular menu on a two-dimensional coherent state, **two fixed signed observations suffice to simulate any legal active transcript, if the cache keeps three more bits**. The guarantee uses the *same* adversarial noise bound, and allows active actions to depend on the old label, late question and previous reports. On the rotationally complete annulus it rules out a change in the leading cache rate. Active acquisition can still save a constant bit: a six-state coherent calibration family gives an exact strict example.

## 1. What the comparison does and does not fix

The old encoder knows $C\in\mathbb R^2$ (e.g. the in-phase and quadrature parts of a calibrated two-window cross term), and writes a finite label before the late task or reports. The same state $C$ is physically available at each measurement in a verified common frame: taking an observation does **not** change it. The finite menu $\mathcal U$ consists of calibrated unit projection directions, known to both encoder and decoder. Choosing axis $u$ returns $\langle u,C\rangle+e$ with $|e|\le\eta$, where **every** sequence in the closed per-read box is allowed. Report errors can be correlated and adversarial. Both schemes have exactly two genuine signed scalars; a menu can use repetitions, or the chosen two distinct legal extremal axes when distinct required. Fixed means that the two axes are selected without looking at the measured reports (the constructed pair is fixed even before the cache and task). Active may use the cache label for either action and use earlier reports in choosing the next. It may also use the late question whenever the timing permits that for both schemes. There is no genuine observation of another state while executing the software readout.

Let $b_{\rm act}$ and $b_{\rm fix}$ be the minimum old bits to guarantee any fixed late-task family at a specified tolerance, with zero worst-case failures. The theorem is
$$b_{\rm act}\le b_{\rm fix}\le b_{\rm act}+3.$$
In fact the *particular* fixed pair below works with at most eight times as many old messages as an arbitrary active code. If the active policy uses more than two genuinely new readings, the same two projections also simulate any finite active transcript under the same model. This loses no accuracy beyond the guarantee of the simulated policy. We make no claim about the optimal **absolute** additive constant, probabilistic average-risk savings, independent-noise averaging, sensor actions that change the state, encoders that cannot access precise $C$, changing menus whose extreme pair cannot physically be used together, or hardware power/time. Computing a virtual view controls its error only in the declared projection model.

## 2. Proof: an extremal pair and an eight-color crumb

**Choose the physical pair.** From $\mathcal U$ choose $p,q$ maximizing $|\det(p,q)|$ (unit directions have projective angle modulo $\pi$). The active scheme does not need to pick this pair; only the fixed simulator does. If this maximum is positive, any allowed $w$ is
$$w=a p+b q,\qquad a=\det(w,q)/\det(p,q),\quad b=\det(p,w)/\det(p,q).$$
By maximality $|a|,|b|\le1$ uniformly, even when the allowed axes are nearly parallel. If the menu is entirely collinear, one signed report suffices to simulate every axis with the right sign and no extra cache. If $\eta=0$ and $p,q$ are independent, exact arithmetic on the two reports also needs no extra cache.

**Use the same error radius, not twice as much.** For $\eta>0$, let $P=\langle p,C\rangle,\ Q=\langle q,C\rangle$, and set $U=P+Q,\ V=P-Q$. The encoder appends
$$\operatorname{colour}(i,j)=(i+3j)\bmod8,\qquad i=\lfloor U/(2\eta)\rfloor,\quad j=\lfloor V/(2\eta)\rfloor$$
to the original active label. It is computed before any report; no side information or chosen active action is needed. Run the actual fixed pair once to obtain $\widehat P,\widehat Q$. Any two true $P,Q$ that might yield this same pair differ by at most $2\eta$ in each coordinate. In the $U,V$ frame their difference obeys
$$|\Delta U|+|\Delta V|=2\max(|\Delta P|,|\Delta Q|)\le4\eta.$$
The associated half-open grid bins can therefore differ by at most two index steps in either direction, and cannot differ by two in **both** directions (each such coordinate jump would strictly exceed $2\eta$). Thus for two such bins with different indices, the integer $\Delta i+3\Delta j$ is nonzero with absolute value at most 7. The stored residue distinguishes them. There is at least one compatible bin because the true state produced the two real reports. The decoder recovers the unique indices by intersecting candidate half-open cells with the diamond around $(\widehat P+\widehat Q,\widehat P-\widehat Q)$ of radius $2\eta$ in the sum-of-absolute-coordinates norm. The half-open condition matters at report ties. Centering the decoded cell gives $|\widetilde U-U|\le\eta$, $|\widetilde V-V|\le\eta$. Returning to the $P,Q$ frame yields
$$|\widetilde P-P|+|\widetilde Q-Q|
=\max(|\widetilde U-U|,|\widetilde V-V|)\le\eta.$$
The two midpoint estimates can already generate a legal simulated scalar for **every** allowed axis, simultaneously:
$$\bigl|a\widetilde P+b\widetilde Q-\langle w,C\rangle\bigr|\le \eta.$$
No comparison between distributions of real and synthetic reports is asserted; joint box validity is enough.

**Replay the decisions, not just the answer.** Decode the old active label. Whenever that policy would request an axis (based on its label, revealed task, and preceding reports), supply the interpolated report for that very axis using the same fixed two real observations. Since this report is one allowed error realization for the actual hidden state, the next state of the adaptive policy is also on a legal path. Induction in the active length proves its guarantee, and does not presume an action chosen independently of the old state. The simulator does not use $C$ except through the old labels and genuine reports. Reusing a virtual scalar when an axis is repeated is allowed within the original adversarial model. Extra midpoint precision or simulation work is not claimed free in a separate finite-word/energy contract.

## 3. Implication and a second check on the coherent annulus

The pinned [matched annulus result 4b63f56](https://github.com/20171806011/EM-FloatFormer/commit/4b63f565205e1045e2bd9226e963bea1ab3d4832) has $R-H\le |C|\le R$, two late power axes (maximal mix strength $\lambda$), and target cross tolerance $\delta=\varepsilon/\lambda$. The optimal available fixed leading rate uses the menu's largest projective separation $\Delta$. Thus active policies have the very same rate to an absolute additive constant, including arbitrarily close axes:
$$
b_{\rm act}
=\log_2\!\left(1+\frac{\min(H,\eta)}{\delta}\right)
 +\log_2\!\left(1+\frac{\min\{R,\sqrt{R(H+\eta)},\,\eta/\sin(\Delta/2)\}}{\delta}\right)+O(1).
$$
For a single projective direction omit the last term, even at $\eta=0$. For orthogonal choices the two physical quadratures do buy information over one read, but choosing between them on the fly cannot further improve this leading bit count.

There is also a direct lower-bound check that allows cache-dependent measurement. Take one axis $n$ in the menu, with perpendicular $t$. All axes satisfy $|\langle w,n\rangle|\le1$ and $|\langle w,t\rangle|\le\sin\Delta\le2\sin(\Delta/2)$. Use the thick rectangular or thin polar tangent patch in the prior annulus proof, centered along $n$ at $R-H/2$ or $R$ respectively, scaling both patch extents by another fixed factor of two. For **every** permitted $w$, report $\langle w,C_0\rangle$ of the same patch center. This whole deterministic reply rule is legal for each state in the patch: its normal projection error is bounded by the horizontal width and its tangent error by the uniform sine bound, with the same curvature estimates as in the fixed-pair proof. It is a common allowed reply function, **not** an assumption that all source states choose the same active axes. Two separated states sharing one old label and faced with the same late query pick the same first action under this rule, then the same report, thus follow the same complete path by induction. The product packing therefore still forces different labels. A common near-tangency report works even when an all-zero report would not be feasible on the thin ring.

This differs from the prior [M7 zero-cache max-error comparison](https://github.com/20171806011/EM-FloatFormer/commit/18a00acd7bafb72b668c56e0c47eed7a0c24405f): our state may inform measurements via the cache, the target family and encoding are arbitrary in the simulation theorem, the menu may be sharply restricted, and the policy is allowed to choose its axes based on the revealed task.

## 4. A strict constant-bit gap that does not use unknown noise or another physical menu

Take the common three-axis menu
$$d_0=(1,0),\qquad d_+=(3/5,4/5),\qquad d_-=(3/5,-4/5).$$
Consider a predeclared calibration family of six legal two-window cross terms (all can be in the unit Gram disk):
$$C_{g,s}=(10g\eta,0)+s(3\eta/2)d_g,\qquad
g=0,1,2\ (\text{using }d_0,d_+,d_-),\quad s\in\{-1,+1\},\quad\eta=1/32.$$
The group support is known, but neither $g$ nor $s$ is supplied for free. These six points are a non-rotationally-complete source support, physically realizable with the fixed two orthogonal shapes from 4b63f56; measure the same stable $C$ in all arms. Require the same old label to answer the two phase-axis port powers with cross-term tolerance $\delta=\eta/2$.

- **Active, zero old bits.** First read $d_0$. Even with error and sign offsets its group strips are disjoint: centers are separated by $10\eta$, with half-width at most $5\eta/2$. In group 0 it also separates the signs; acquire any prescribed distinct second scalar to keep exactly two. In group 1 or 2 use that group's matching $d_g$ as the second scalar. It separates the signs because its response gap is $3\eta>2\eta$. Decode even the exact six-state value.
- **Fixed pair, zero old bits impossible.** Any pair leaves out one group direction. Within that group all other response gaps are at most $3\eta(3/5)=9\eta/5<2\eta$; choose their midpoints as a common two-report vector for the two signs. The **same late in-phase power task** distinguishes the signs in every omitted group (its cross-term gap is at least $9\eta/5>2\delta$). So even selecting a fixed pair separately for this known question does not help.
- **One old bit suffices fixed.** Read $d_0,d_+$; store the sign of the group-2 state on that group, and a fixed dummy bit otherwise. The $d_0$ report first identifies the group; within groups 0 and 1 a genuine acquired axis gives the sign, and group 2 uses its cached bit. Acquisitions remain exactly two; no free quality or group metadata.

This example rules out always replacing "within three bits" by "exact equality". It does not demonstrate a leading active exponent gain, even on the asymmetric source; the simulator prohibits that within this projection model.

## Kernel and replay

Run `python3 -B verify.py | cmp - exact-check.txt` and `lean --trust=0 -DwarningAsError=true ActiveCache.lean | cmp - lean-axioms.txt` with pipefail, then `sha256sum -c SHA256SUMS`. Exact replay resolves half-open bins from reported values and an eight-color cache symbol, checks near-parallel and wider rational projection menus against independent clipped box feasibility, and compares every fixed schedule and the active strategy on the six-state control. Lean 4.19.0 checks the integer Cramer identity, diamond bounds, bin-gap cases and injectivity of the color on feasible differences, stability with integer interpolation numerators, and the exact six-state report/target guards. The continuous bin geometry, active-transcript induction, arbitrary real menus and link to real physical measurements are written proofs/requirements, not an end-to-end Lean formalization. No sorryAx or device, host, RF, data or energy execution.
