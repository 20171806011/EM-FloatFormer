# Q18: choose a probe that certifies the write, not necessarily the receiver

**Decision.** In a three-mode local update, all possible held corrections
can have the **same sign**, every **pair** of plausible receivers can
share a patch, and no patch works for all three. An independently
metered crossed-mode acquisition can make the write safe without
identifying the actual receiver. In this fixture widening the allowed
shared write from one-compatible-receiver to two-compatible-receiver
capacity exactly **doubles the tolerable error radius** for the
one-read guarantee (as a strict supremum). No rank change or extra old
loss is needed. This is a finite deterministic model of a local linear
weight block; there is no actual weight update or receiver run.

## 1. Physical modes, existing history, and exact old invariants

Fix three normalized real coherent modes under a calibrated reference.
Use the same modal basis for input and output, with unit-energy
preparation/analyzers. Denote the symmetric modal coupling supported
on a pair $(i,j)$ by $A_{ij}=e_i e_j^\top+e_j e_i^\top$; the three
edges in order are $(1,2),(1,3),(2,3)$. A known baseline predictor is
$F_0=\alpha I$. Three possible new reciprocal receiver transfers are
$F_w=F_0-R_w$, where
$$
 R_w=\sum_e r_{w,e}A_e,\qquad
 r_{w,e}= \begin{cases}a,& e=w,\\ b,&e\ne w,\end{cases}
 \quad 0<a<b,\qquad \delta=b-a .
$$
All three candidates are physically realizable in the ideal normalized
class when $\alpha\ge0$ and $\alpha+2b\le1$: the symmetric row bound
implies spectral norm at most one, and orthogonal modal transformations
with signed attenuations implement such a real contraction. This is
an abstract civilian receiver transfer, not a measurement of a
particular radio or a hardware energy claim.

The already validated exact operations are the three old self-mode
reads $e_i^\top F_0e_i=\alpha$, which are correct on **every** candidate.
The ordinary pre-existing legal feedback consists of those self-mode
reads and the equal coherent modal combination $u=v=\mathbf1/\sqrt3$;
its signed residual is $2(a+2b)/3$ in all three worlds. Any number of
exact same-menu observations leaves an identical history. Do not
regard these operations as independent knowledge of the held cross
couplings. No hidden residual sign is at issue: every $r_{w,e}>0$.

A single local weight change subtracts
$P=\sum_e p_e A_e$ from the prediction. Its diagonal is exactly zero by
construction; consequently it does not change any of the three old
exact basis operations, nor any linear combination of those three
diagonal statistics. The equal-superposition reading is **calibration
feedback**, not another protected exact operation. Other previously
validated off-diagonal/combined operations, rounding of the protected
diagonal, a different accessible patch block or an arbitrary
update elsewhere are not allowed/covered. The representation class is
fixed across arms; no rank restriction is used. The cap is
$\sum_e p_e^2\le B$ (one half of the squared Frobenius norm of $P$),
a dimensioned **software write envelope**, not RF passivity or joules.

The held family consists of the three cross-mode signed residuals,
and in this reciprocal model their reversed directions agree.
For each of the three independent held tasks and every receiver
compatible with the report require a gain of at least $G$ in squared
error:
$$
       2r_{w,e}p_e-p_e^2\ge G,\qquad 0<G\le a^2.
$$
It is not an average across tasks, nor a promise to improve probes
only. Fix $B,G$ before receiving any new truth. An unqualified or
model-inconsistent reported value is a separate reject branch; a valid
but unresolved reading must not be used to authorize a patch.

## 2. Exact safe write for a compatibility cell

For $r\ge a$ write $m(r)=r-\sqrt{r^2-G}$. The per-edge gain constraint
has roots $m(r)$ and $r+\sqrt{r^2-G}$ and exactly the closed interval
between them is feasible. In particular $p_e>0$. For each edge use
the **smallest compatible residual** $\underline r_e$. The choice
$p_e=m(\underline r_e)$ attains the worst required gain. For any
larger compatible residual,
$$
 (2r p_e-p_e^2)-(2\underline r_e p_e-p_e^2)
   =2(r-\underline r_e)p_e\ge0.
$$
Thus it respects **both** roots' constraints in every compatible
world, not just an isolated lower bound on $p_e$. No other choice
can use less squared norm since every $p_e$ is individually bounded
below by this positive value.

A nonempty cell of $k$ plausible worlds contains exactly $k$ possible
locations of the small residual. Its exact minimum cap is
$$
 B_k=k\,m(a)^2+(3-k)\,m(b)^2,\qquad k=1,2,3.
$$
All pair cells admit one common safe write at $B=B_2$; the triple does
not. For example the unresolved middle arm needs neither a latent
world guess nor a random mixture: increase the two still possible
small edges to $m(a)$ and keep the safely large edge at $m(b)$.
Further feedback beyond excluding the triple buys no extra guarantee
for this fixed gate.

## 3. What one genuine probe can achieve

One new acquisition may choose **any** real unit-norm prepared vector
$v$ and signed analyzer $u$, under the same mode and phase reference
as the old signals. It gets $\widehat q=q_w+\xi$, where
$q_w=u^\top R_wv$ and $|\xi|\le\eta$ in calibrated **signed amplitude**
units. This is a new separately metered input/analysis combination;
it is not subtraction of two already ambiguous outputs, an
unnormalized gain, or averaging repeat noise for free. The
baseline prediction in this combination is known; measure the
receiver residual after subtracting baseline accordingly.
The same closed worst-case error cap applies to all allowed
unit-normalized projections. No IID premise or private extra
measured component. The contrasting polarity of the analyzer must be
independently qualified; magnitude-only detection is a different menu.

The maximum achievable span of the three noiseless scalar reports
is $\sqrt2\delta$. Indeed any two worlds differ by
$\pm\delta(A_e-A_f)$. For edges $(1,2)$ and $(1,3)$ the
squared norm of $(A_e-A_f)v$ is
$$
 (v_2-v_3)^2+2v_1^2
   =2\|v\|^2-(v_2+v_3)^2\le2\|v\|^2.
$$
Relabeling covers any pair, and a unit analyzer cannot increase that
norm. In a set of three real reports the minimum gap between two is
at most half the span, hence at most $\delta/\sqrt2$.
The **same** probe attains both bounds:
$$ v=e_1,\quad u=(e_2-e_3)/\sqrt2,\qquad
        \{q_w\}=\{-\delta/\sqrt2,0,+\delta/\sqrt2\}.$$
It is one coherent read with one signed scalar, not two independently
read coordinates. At any report compute the exact set of worlds whose
closed scalar error intervals contain it, then apply the previous
write rule.

| Write envelope | Complete-coverage safe write with at most one new read |
|---|---|
| $B<B_1$ | Impossible even with the true receiver known. |
| $B_1\le B<B_2$ | Need singleton cells. Possible exactly when $\eta<\delta/(2\sqrt2)$. |
| $B_2\le B<B_3$ | Need only eliminate the triple cell. Possible exactly when $\eta<\delta/\sqrt2$. |
| $B\ge B_3$ | No new read needed under this known three-world model. |

For singleton cells all two-world report intervals must be disjoint;
the relevant condition is minimum report gap $>2\eta$. For
pair-feasible capacity only common intersection of **all three**
intervals must be absent; this is exactly span $>2\eta$.
The attaining crossed probe and both geometry bounds show the
thresholds are sharp. Equality leaves a common report and fails the
stated all-valid-reports guarantee. This separates deciding safety
from identifying the receiver, and failure of a complete guarantee
does not say every particular valid report is useless.
One ordinary **directed** uncombined cross-mode probe $e_i^\top R_we_j$
has duplicate centers and span only $\delta$, so cannot uniformly
identify the receiver, and in the middle regime works only for
$\eta<\delta/2$. Neither the old equal sum nor
pairwise compatibility tests alone can certify the same write.

## 4. Fixed numeric example and what to record

Use an amplitude scale $0<\tau\le1/8$, $\alpha=1/4$,
$a=\tau$, $b=13\tau/8$, $G=3\tau^2/4$. Then
$m(a)=\tau/2$, $m(b)=\tau/4$, and
$(B_1,B_2,B_3)=(3/8,9/16,3/4)\tau^2$.
The row bound is $\alpha+2b\le21/32<1$.
At $B=9\tau^2/16$ and $\eta=3\tau/8$ the crossed probe enables
every valid write, while ordinary single-edge, self and sum
reports each permit an unsafe triple transcript. Some crossed
reports still admit **two** receivers, so this is not a
receiver-identification or complete calibration result.

Before a prospective test, bind the calibrated signs/units and
relative phase of both analyzer arms, the old diagonal truth
and the equal-history controls, the support of the held tasks and
write envelope, and the separate acquisition/uncertainty receipt
for the new crossed scalar. Verify per-task gains and unchanged
old exact outputs with independent held truth after the one write
is committed. If the guards are not qualified, abstain rather
than claiming generic safety of feedback across unfamiliar receivers.
The proof needs neither old raw materialization nor a second write.

[e654724](https://github.com/20171806011/EM-FloatFormer/commit/e65472469cd42745fc551aaec2a3441e95bc1746)
contrasts missing signed information against rank-induced collateral
cost, and [2b2c15b](https://github.com/20171806011/EM-FloatFormer/commit/2b2c15b9447c4d0b5b7da7729c6b2ca04a958230)
concerns an intermediate-rank barrier with held truth known.
[M9's robust migration discussion](https://github.com/20171806011/EM-FloatFormer/blob/67d3ff766277cc1e664b1a362955fb010e974b7b/research/deconfounded_ssl_and_safe_transfer/THEORY.md)
and [passive FIR safety](https://github.com/20171806011/EM-FloatFormer/commit/b3b08db408906c41da5aa76116d5051b0f5d7be7)
provide other compatible-world/frequency safety controls. Here signed
directions are already certain, the old exact protected outputs stay
identical for every admissible write, and the missing boundary is
a **three-world, no-common-write cell** whose removal needs strictly
less precision than separating every receiver.

~~~sh
set -euo pipefail
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true ProbeBeforeWrite.lean | cmp - lean-axioms.txt
! grep -E 'error:|warning:|sorryAx' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 kernel-checks ten integer/algebraic statements: improvement
factorization and monotonicity, cross-mode norm identity, exact
closed-tube overlap equalities, gap/span inequality, same old sum,
crossed centers, and the scaled numeric fixture. The real norm
optimization, transfer realization, complete budget composition and
continuous validity conditions are written proof, not formalized end
to end. The independent replay includes exact rational write-grid
checks, complete interval-cell checks at irrational thresholds using
$\mathbb Q(\sqrt2)$ arithmetic, and allowed signed unit-mode checks.
No actual weight write, host, private data or physical test.
