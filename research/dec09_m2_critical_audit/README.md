# M2 critical mini-audit: an actual legal cache cell defeats the thin score tube

**Boundary, not an exponent claim.** At the exact affine critical
ray sigma=r=sqrt(epsilon), even with the fixed regular action
a=t, a low-risk continuum code can contain a message whose
Gaussian oracle-score energy is almost entirely outside every
constant-times r sqrt(eta_m) tube around its posterior scalar
mean. This invalidates a *uniform messagewise score-capture*
step, even for protocols with the known subquadratic upper
count O(r^(-4/3)). It neither disproves an averaged typical-cell
statement nor changes the known M2 exponents.

## Model, prior, and exactly what fails

Use the uniform-V option of the
[pinned prior](https://github.com/20171806011/EM-FloatFormer/blob/a5de4085c5e3e9613225421c58bed5d60c198231/research/m2_stein_closure/THEORY.md):
L=log 2, S,V in [0,L] with exp(S)-1 and V/L independently
uniform on [0,1], and Z independently uniform on [0,1].
For every late t in [0,1] observe one Y=V-tS+rG, G standard
normal independent of old data, and estimate T_t=Z-tS.
Write Q=Z−V, so T_t=Q+V-tS. This uses the original prior,
risk strictly averaged over the source/measurement for every
t, and one stored message selected before t. No new data.

For a given used deterministic message m at the **held
endpoint t=0**, take W=V, Y=W+rG and define
$$
 H=\mathbb E[G\mid Q,Y,M=m],\quad
 \eta_m=\mathbb E[H^2\mid M=m],\quad
 \bar Q(Y)=\mathbb E[Q\mid Y,M=m].
$$
A tempting strengthened proof step would say: for some
fixed K<infinity and c>0, for every sufficiently small r,
every risk-certified code of the stated size/order, and
every used message with positive eta_m and
mmse(Q|Y,m)<=4 r^2 eta_m, its tube
|Q−bar Q(Y)|<=K r sqrt(eta_m) contains at least c eta_m
of this squared-score measure. Below is a family of actual
messages for which the **ratio tends to zero for every
fixed K**. The score is a proof oracle (it knows exact Q);
the legal reader never sees it. The counterexample uses one
atypical cell of mass Theta(r^3), not an asymptotically
positive share of source mass or a statement uniform in t
about score concentration. Its operational reader does meet
the risk budget uniformly in *all* t.

## One cell with a broad bulk and a small displaced strand

Use q0=1/8, v0=L/2, width w=r^3, rare fraction p=r^(3/2)
and displacement delta=r^(5/4)/8. For sufficiently small r,
define one deterministic encoder cell (one joint message)
as the union of the following disjoint regions, in source
coordinates (s,v,q) with q=z−v:

- **Bulk:** q lies in the interval of width w centered at
  q0, and exp(s)-1 <= h(v), where
  h(v)=16(v/L)^2(1-v/L)^2 on [0,L]. Since h is in [0,1],
  this is a legal S cut. The conditional V density in the
  bulk is f(v)=30(v/L)^2(1-v/L)^2/L, with Q independent
  of V. The integrated source weight of the cut is 8/15.
- **Rare:** q lies in the interval of width
  w_R=w(8/15)(2L/r)p/(1-p) centered at q0+delta, and
  |v−v0|<=r/4. Any allowed S is accepted. Given the
  rare strand, V is uniform on that small interval and
  independent of Q.

Each specified q interval plus the permitted V stays inside
the Z range. The shear has unit determinant. Bulk source
mass is (8/15)w, rare mass is w_R r/(2L), so their relative
rare mass is exactly p and total mass is at most r^3 when
r is small. The respective intervals are disjoint since
w_R<w=o(delta); eta_m is therefore computed with the
strand fully revealed by the exact oracle Q, but the actual
stored message does not contain that strand bit or Q.

**Legal uniform-in-t decoder.** On this cell take
m_t=L(1-t)/2 and output
$$
 \widehat T_t=q_0+m_t+(1-r^2)(Y-m_t).
$$
Under the conditional cell law,
E[(Q−q0)^2] <= w^2/12+p delta^2 <= r^4/16 for
r<=1/16, using w_R<=w and p delta^2=r^4/64.
For every t, |V−tS−m_t|<=L<3/4, so the deterministic
part of the error has L2 norm at most
r^2/4+r^2 L < r^2. The independent centered noise
contributes r^2(1-r^2)^2 in squared risk. Thus conditional
risk is at most r^4+r^2(1-r^2)^2 <= r^2.
In particular mmse(Q|Y,m)<=r^4/16, smaller than the
postulated 4 r^2 eta_m for small r.

**The complement does not spend a quadratic number of
messages.** Use the known critical-strip code of
[cf5cc238](https://github.com/20171806011/EM-FloatFormer/blob/cf5cc23829f279710d94004e9ec3676197f4dc7b/research/m2_m3_exact_frontier/README.md)
outside this one reserved cell. Explicitly, before the
override, on Z<=u=r^(2/3) store midpoint bins of Z and S
of side r/4 and ignore the one a=t read, incurring
risk at most r^2/16. Else store Q at step r sqrt(u)/4,
add its reconstruction to Y, and incur conditional
risk at most r^2(1+u/64). The original average risk is
<=r^2(1-u/2) uniformly for every t, and the alphabet is
O(u/r^2+1/(r sqrt(u)))=O(r^(-4/3)). Override only the
reserved cell with the new dedicated message and decoder;
this increases risk by at most its mass times r^2,
which is <=r^5 and smaller than the slack. The result is
a valid deterministic single-read continuum protocol with
the same asymptotic count and no query-dependent encoding.

## Why its score escapes the tube

1. In the bulk at t=0, the density of Y is f convolved
   with a Gaussian of standard deviation r. Differentiating
   its convolution gives the usual Gaussian posterior score.
   Integration by parts in V (f vanishes at its endpoints)
   expresses H on this strand as minus r times the
   conditional mean of f'(V)/f(V). By conditional Jensen,
   its L2 norm squared is <=r^2 I(f)=40r^2/L^2. The
   integral is finite because f is quadratic at both edges:
   its scaled integrand is 120(1−2v/L)^2 in the
   unit interval coordinate.
2. In the rare strand |V−v0|<=r/4, so (Y−v0)/r
   reconstructs the fresh G with square loss at most
   1/16. Optimal conditional estimation using Q,Y
   can only improve it. Thus the rare conditional
   contribution to the score's squared mean is between
   15/16 and 1. Consequently
   (15/16)p <= eta_m <= p+40r^2/L^2 = O(p), and
   the bulk contribution is o(p).
3. In the fixed Y interval |Y−v0|<=L/8 the bulk
   convolved density is bounded below independently of r
   (restrict V to a neighborhood of Y inside (0,L)).
   The rare likelihood is at most 1/(sqrt(2 pi) r).
   Hence pi(Y)=Pr(rare|Y,m)=O(p/r)=o(1) there. Since
   Q is independent of Y within each strand and the
   q intervals are centered, bar Q(Y)=q0+delta pi(Y)
   exactly. Every rare Q in this Y interval is separated
   from bar Q(Y) by at least
   delta(1−pi(Y))−w_R/2=(1-o(1))delta. Since
   delta/(r sqrt(eta_m)) grows at least as a constant
   times r^(-1/2), none of these rare observations
   belongs to the proposed tube for small r at any fixed K.
4. The exceptional rare Y outside that interval contributes
   o(p) score: by conditional Jensen it is at most
   p E[G^2 ; |G|>L/(8r)−1/4]=o(p).
   This follows regardless of dependence between Y and G.
   Together with the negligible bulk score, it proves
   that the squared score inside the tube is o(eta_m).

Thus small conditional Q variance and a genuine per-query
risk budget do not justify a thin score tube uniformly
within messages. A proof at the original global eta scale
would need more information about **which messages and
queries carry the score**, or an appropriate global
estimate, rather than a conditional variance substitution.
This does not exclude such a theorem on cells carrying a
fixed positive source mass or under global simultaneous
Fourier constraints. It is not evidence for a better
encoder exponent or a general near-collision converse.

## Public boundary and reproducibility

The reviewed general critical equality remains
[3/4,6/7] curved and [1/2,2/3] affine at
[885645a0](https://github.com/20171806011/EM-FloatFormer/blob/885645a099e7cd806c4ecad82e83618ed1a2e664/research/m2_dec02/README.md).
The action-cover result [02bdbaa0](https://github.com/20171806011/EM-FloatFormer/commit/02bdbaa0205b185d913bc6b0fc1baaa325cc50b4)
and [9d08ff199](https://github.com/20171806011/EM-FloatFormer/blob/9d08ff19961789367523affd08db7d6b885d714f/research/m2_action_resolution/DOT_ASTRAL62_ULTRA_P4_KAPPA_BAND.md)
separate regular actions: fixed a=t has the 3/5 affine
lower bound with logarithmic loss, and explicitly warns
against making the thin-tube substitution without more
proof. [d6d22b46](https://github.com/20171806011/EM-FloatFormer/blob/d6d22b468a71e7f073c89b832949f823ab40fc05/research/m2_m3_frontier_dec08/DOT_Q2_TASK_D_M2_M3_FRONTIER.md)
extends that bound to comparable regular message-dependent
actions and gives a different obstruction using flat
actions. The present construction uses **regular** a=t
and preserves the critical risk. None of those earlier
lower bounds is weakened.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true TubeAudit.lean | cmp - lean-axioms.txt
! grep -Eqi 'sorryAx|warning:|error:' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Use pipefail. Lean 4.19.0 checks seven integer-scaled
facts covering the gain budget, variance and density
constants, and tube separation inequalities. The
independent exact replay checks rational parameter slices
with endpoints bracketing log 2, source-cell masses and
complement slack. Gaussian conditional expectations,
continuous densities, tails and asymptotic probability are
written proofs, not Lean-verified end to end; no synthetic
sampling is used to assert them. No actual data, models,
native edits, Codex quota use or push.
