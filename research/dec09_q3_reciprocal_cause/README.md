# Q3/Q4: forward-link drift, local loopbacks, and a residual phase branch

**A reverse read and two independent local loops can isolate path
attenuation, but not assign the remaining loss to the transmitter or
receiver. One calibrated one-sided endpoint tap then separates all
three amplitudes; it can still leave an exact phase alias.** In a
moving scene, a second observation taken at the wrong moment can
make the algebra return a biased attenuation. With stipulated drift
bounds, the criterion below says which local loop time actually helps.

This is not [the prior mixed-power bypass](https://github.com/20171806011/EM-FloatFormer/blob/e95e337b59f87321b498aa3608ef7dbddf668685/research/dec09_q3_mixed_reference/README.md):
no known stable remote bypass and no assumption that exactly one
of the three factors changes. Nor is it [the pilot-pair clock quotient](https://github.com/20171806011/EM-FloatFormer/blob/c29182b2215f7460d8c90abd6f1cabc25fc7a573/research/dec09_q4_two_read_pilots/README.md)
or [the old-baseline clocked revision task](https://github.com/20171806011/EM-FloatFormer/blob/e339fe85dafc7dbf5f45b7553e1eeb8648df31f7/research/dec09_clocked_revision_synthesis/README.md).
The timed error calculation is a concrete bounded-slew specialization
of the independent-coordinate logic in
[Q13 joint error](https://github.com/20171806011/EM-FloatFormer/blob/6b454457a51f926f6dadd7e67787d034964c2837/research/dec09_q13_joint_error/README.md),
not a new general affine minimax theorem.

## 1. What each observation really measures

Use one finite narrowband pilot tone in a controlled civilian link
between endpoints A and B. Divide out the known pilots.
The two transmission and two reception chains are independent
unknown, nonzero complex scalar factors $T_A,S_A,T_B,S_B$.
The passive propagation channel, between **fixed declared coherent
reference planes**, has the same nonzero coefficient P in both
directions at the *same state and true epoch*. Hardware **need not**
be reciprocal. This physical separation is standard in the setting
of [Jiang et al., TDD reciprocity calibration](https://arxiv.org/abs/1710.10830);
that work is not evidence that particular recordings have qualified
matched reference planes, cable constants, or dynamic reciprocity.

The primary forward report is F. The only optional read types in
this minimal-menu theorem are:

| Report | Calibrated coefficient | Physical role |
|---|---|---|
| F (already held) | $T_A P S_B$ | Forward signal received at B. |
| R | $T_B P S_A$ | Reverse signal received at A, through the **same** physical path at the matched state. |
| $L_A$ | $T_A S_A$ | A local loop, from A's actual Tx reference to A's actual Rx reference, with its independent stable cable/coupler transfer divided out. |
| $L_B$ | $T_B S_B$ | Likewise for B. This is **not** an external observation of P. |
| $U_A$ | $T_A$ | A traceable one-sided monitor of A's emitted pilot at the declared transmit plane. |
| $U_B$ | $T_B$ | Likewise for B. |

A one-sided tap is a genuine extra relation: known injection/detector
transfer and independent calibration relative to the reference
planes. A same-frequency SDR's self-report, a power counter upstream
of the unknown fault, or a relay multiplied by the same unknown
receiver gain does not supply $U_A$ or $U_B$. The amplitude result
needs each used tap's amplitude scale; a complex tap needs both
amplitude and coherent phase relative to the common reference
convention, not separate unknown rotations at A and B. Clock
offset, probe drift, drifting loop coupling and receiver loading
must be explicitly ruled out or bounded at the relevant port.
If condition changes differ between directions, the quotient
below describes the product of the two physical path factors,
not the individual forward path.

The desired decomposition is $(T_A,P,S_B)$ as magnitudes or as
complex values, depending on the task. For **changes** rather
than absolute levels, divide each recorded coefficient by its own
matched previous baseline: the same product equations then hold
for factor ratios. Count prior measurements and uncertainty in
their scopes separately. No theorem claims knowledge of the
individual baseline merely from one old forward reading.
The time-slew result in §4 concerns a local window with unknown
per-factor offsets; imposing additional old per-factor constraints
over that window can tighten it.

## 2. Exact noiseless minimum read types at one epoch

The complete list of inclusion-minimal extra read sets, always
after F, is:

| Target | Minimal extra sets from this menu |
|---|---|
| Forward path **magnitude** only, **without** endpoint taps | $\{R,L_A,L_B\}$ |
| All three forward magnitudes $|T_A|,|P|,|S_B|$ | $\{U_A,U_B,L_B\}$; $\{U_A,U_B,R,L_A\}$; $\{U_A,R,L_A,L_B\}$; $\{U_B,R,L_A,L_B\}$ |
| All three forward **complex** factors, no temporal prior | $\{U_A,U_B,L_B\}$; $\{U_A,U_B,R,L_A\}$ |

The shortest sets here use three additional reports. This is a
menu theorem: a trusted independent co-epoch direct path probe
or a direct traceable $S_B$ injection is a different read type.
It can change the budget; none is assumed free.

**Isolation and reconstruction.** The four-report reciprocal
rectangle gives
$$
              \frac{F R}{L_A L_B}=P^2.
$$
No individual Tx/Rx magnitudes are needed for extracting $|P|$.
Without a tap, multiplying both T factors by any nonzero c
and both S factors by $1/c$ leaves all four reports unchanged.
One amplitude tap now suffices, e.g.
$|T_A|=|U_A|$ and $|S_B|=|F|/(|U_A|\,|P|)$, or
$|S_B|=|L_B/U_B|$ followed by recovery of $|T_A|$.
With both complex taps, $S_B=L_B/U_B$ and then
$P=F/(U_A S_B)$, or, absent $L_B$,
$P=R U_A/(U_B L_A)$ and $S_B=F/(U_A P)$.
The route using $L_B$ and both taps works even without reverse
reciprocity, as it calibrates the actual forward chain directly.

**Amplitude necessity.** Use real logs of magnitudes and write a
candidate null perturbation in order $(x,a,y,b,p)$ for
$(T_A,S_A,T_B,S_B,P)$. If $U_A$ alone is present, choose $p=1$,
$x=0$, $b=-1$. Each present local/reverse read then respectively
requires $a=0$ ($L_A$), $y=1$ ($L_B$), or $y+a=-1$ (R).
All three cannot hold, but any proper subset admits such a
perturbation. So no missing row can be replaced by inference.
If $U_B$ alone is present choose $p=1$, $y=0$, $x+b=-1$.
The three other demands are $a=-1$ (R), $a=-x$ ($L_A$),
and $b=0$ ($L_B$); the same argument applies. With neither
tap the continuous Tx/Rx ambiguity always holds, and dropping
any reciprocal-rectangle read permits the first perturbation
even with a hypothetical $U_A$. With both taps but no $L_B$,
take $x=y=0,p=1,b=-1$; if either R or $L_A$ is missing,
choose a to satisfy the other. These witnesses are exact in logs
and exponentiate to indistinguishable positive raw magnitudes.

**Phase necessity and direct cause alias.** If $U_A$ is available
but $U_B$ is not, replacing $(T_B,S_B,P)$ by
$(-T_B,-S_B,-P)$ leaves every available raw complex reading
unchanged. The corresponding A-end flip works when only $U_B$
is available. With exactly one tap and the complete rectangle
there are exactly two compatible forward complex triples, from
the two roots of $P^2$. Therefore even fully coherent repeated
reads of the **same** types in that state do not separate a
path sign from a receive-plane sign, although their attenuations
are known. For example with all factors initially 1, a snapshot
with P=-1 and hardware unchanged and another with P=1 and
$T_B=S_B=-1$ both report F=R=-1, $L_A=L_B=U_A=1$.
In the first world the sign change is in the path; in the second
the forward change is at the receiver (with simultaneous reverse
nuisance hardware drift allowed). With no tap, amplitude
nonidentification precedes this sign issue. If the task guarantees
a single primitive drift and excludes the nuisance alternative,
that is a different model and must be justified independently.

A credible output can therefore be “propagation attenuation
identified; separate Tx and Rx gains not identified” or “all three
magnitudes identified; phase branch missing.” Don't assign all
attenuation to whichever uncalibrated channel reported first.

## 3. When an old phase anchor can replace the second complex tap

Write phase on the circle with distance
$d_{\mathbb T}(a,b)=\min_{m\in\mathbb Z}|a-b+2\pi m|$.
Suppose the target path phase θ is constrained to
$d_{\mathbb T}(\theta,\hat\theta_0)\le H$,
where $H=\min(\pi,\epsilon_0+\omega\Delta t)$ after a prior
true phase reference of radius $\epsilon_0$ and certified
unwrapped path phase slew no greater than ω over the gap.
This bounds circular error too. Independently the measured
reciprocal product angle q has error
$d_{\mathbb T}(q,2\theta)\le E<\pi$. Include all timing,
clock and range errors that affect this **doubled** phase E.
We are not taking the principal argument of the square root
as a physically known branch.

The feasible θ lie in two disjoint arcs of radius $E/2$ centered
at any two antipodal lifts of q. Intersect both with the old
prior arc. Assuming the stipulated model is feasible, for
**every possible compatible report** the branch is unique
if and only if
$$
                H+E/2<\pi/2.
$$
Indeed, if the prior hits both arcs their centers are within
$H+E/2$ of the prior center by the triangle inequality, so
their separation π forces the weak reverse inequality.
Conversely rotate $\hat\theta_0$ to zero and choose q=π.
The two possible true phases
$\theta=\pm(\pi/2-E/2)$ have the same allowed q and are
in the prior arc whenever $H+E/2\ge\pi/2$, including equality.
This is a worst-report branch certificate; some particular
reports are still unambiguous when it fails, and no branch
may be compatible if the model or bounds fail. An independently
referenced second complex tap or an actual coherent observation
of P can settle the otherwise ambiguous case. Recording or
replaying one more copy of $P^2$ cannot always do it.
If a continuous nonzero trajectory of the exact product
were genuinely observed with no gaps, one true sign fixes
a continuous lift on the connected interval; discrete
samples aren't that observation.

## 4. Sharp timing of the reciprocal attenuation certificate

Now the nonzero complex factors may vary in time, but work with
their **real log-magnitudes** at the specified physical tone.
Use L with subscripts for independently certified absolute
Lipschitz constants of those logs (not statistical standard
deviations). Measure $(f,r,\ell_A,\ell_B)$, the four log
magnitudes above, once each at physical times $(t_f,t_r,t_A,t_B)$
with arbitrary bounded additive log errors of radii
$(e_f,e_r,e_A,e_B)$. All five log offsets in the current
window are unrestricted, and slopes and per-receipt errors
can vary independently in these deterministic bounds.
No tap or other current measurements enter this particular
four-report path certificate.

For the target $p(t_*)=\log|P(t_*)|$ at a **declared epoch**,
the exact uniform minimax absolute error is
$$
\begin{aligned}
B_{\rm skew}=\tfrac12 \big[&
 L_{T_A}|t_f-t_A|+L_{S_A}|t_r-t_A|\\
 &+L_{T_B}|t_r-t_B|+L_{S_B}|t_f-t_B|\\
 &+L_P(|t_f-t_*|+|t_r-t_*|)\\
 &+e_f+e_r+e_A+e_B\big].
\end{aligned}
$$
The attaining estimate is
$(f+r-\ell_A-\ell_B)/2$. Each hardware difference cancels
only between its two actual receipts. The two path terms
compare the forward and reverse epochs to $t_*$; this loss
is real even if both loop times were optimal. If the desired
quantity is specifically the **mean** of the two true path
logs at $t_f,t_r$, omit the path-slew term. This does not
make that mean a current-epoch measurement.

**Sharpness.** For an upper bound expand the rectangle in five
components and apply the Lipschitz differences and signed read
errors; the expression above contains all terms. For a matching
lower bound pick every hardware slope to make its signed
difference attain its positive bound. For the path use
$L_P|t-t_*|$ plus its free offset (constant relative offset
zero in this step), and choose the four noise signs to
maximize the same contrast. Then select constant shifts of
the five logs so the entire four-vector of measured reports
is zero, without changing those differences or slopes.
The constant equation is always solvable: for any four
required offsets $(F_0,R_0,A_0,B_0)$ set
$p_0=(F_0+R_0-A_0-B_0)/2$, choose $t_{A0}$ freely,
$r_{A0}=A_0-t_{A0}$, $r_{B0}=F_0-p_0-t_{A0}$, and
$t_{B0}=B_0-r_{B0}$. The true target log in the resulting
world is $-B_{\rm skew}$; negating all log quantities and
errors yields the same full data and $+B_{\rm skew}$.
Positive gains are realized by exponentiation; if an actual
passive path must stay below unit magnitude, translate both
worlds by one common negative path offset on the finite
window (and translate their common reports accordingly).
Unknown initial levels, independent drift signs, and signed
error allowances are necessary for this sharp uniform statement.
Correlated errors, other anchors or smooth dynamics across a
longer archival window can change it.

For fixed forward/reverse times, if a suitable local-loop
measurement can be scheduled at either time, **align it with
the faster-drifting local leg**. At A, minimize
$L_{T_A}|t_f-t_A|+L_{S_A}|t_r-t_A|$: take $t_A=t_f$
if Tx-A is faster, $t_A=t_r$ if Rx-A is faster, and any
intermediate time for equal constants. The minimum is
$\min(L_{T_A},L_{S_A})|t_f-t_r|$ by the triangle inequality.
At B align Tx-B with reverse or Rx-B with forward, by the
same rule. For example, if the two endpoint receive chains
are the faster drifters, the optimal A and B loops are
at **different** times. Where transmit/receive switching
precludes that schedule, evaluate the actual permissible
times, not an invented simultaneous loop.

The same signed time sites give a conservative phase-error
budget if every per-factor phase has a certified continuous
local lift and absolute angular slew: use the bracketed sum
as an error bound on the **doubled** phase before circular
clipping. Use it in §3 only when the resulting bound is below
π and the stated prior is independently eligible. This is
not a claim that an arbitrary wrapped phase is Lipschitz in
a chosen principal branch.

## 5. What to validate in a bench receipt

1. Check source identity, real hardware side of each injection/tap,
   session/epoch pairing, both physical reference planes, positivity
   margin, and any surviving pilot phase convention. An independently
   changed receiver gain and an inserted path attenuation should
   behave differently in the reciprocal rectangle.
2. Use the minimum eligible subset for the requested quantity,
   not the most recent report. To split amplitude between endpoints,
   add a genuine one-sided tap if the rectangle was already present.
   To split the phase on difficult gaps, either lock the branch
   independently or take the second coherent reference. If no
   evidence qualifies, return the compatible alternatives.
3. Deliberately perturb cable gain, endpoint epoch, or reverse
   path. If independent provenance marks the violation, require
   abstention; when it is hidden, score ambiguity rather than
   assuming the four reports reveal it. A
   nonreciprocal or nonsimultaneous path need not reproduce the
   forward attenuation, even in a perfect-looking algebraic closure.
   Preregister when the desired output is a current path, a
   reciprocal average, or a typed full factor change.
   Categorizing exactly one cause further requires trusted evidence
   the other changes vanish within declared tolerances.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true ReciprocalCause.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 checked ten integer algebraic declarations including
the raw sign gauges, interval branch witness, rectangle/skew
contrast, any-four-report lift, and timing inequality. Separate
exact Python verifies all observation menus by rational ranks and
even cyclic grids, constructs bounded-slew extremizers, and
enumerates phase-circle reports with equality. Continuous
theorems, physical nonzero/coherent/reciprocal assumptions and
measurement contracts are written proofs, not claimed formalized
end to end. No equipment, inference, purchases or RF collection
were used.

