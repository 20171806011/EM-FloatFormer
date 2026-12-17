# Q9/Q18: the intended correction can be known before a shared write is safe

**Result.** For a calibrated common I/Q offset, the intended signed residual and
all the old powers can already be known exactly, yet the permissible nonzero
write can depend on a quadrature that those powers never reveal. In the model
below a genuine signed target reading and an independently matched guard
quadrature are the minimum two-read schedule in the declared menu. An old
certificate can replace the second read only if it is still bound to that same
calibration. Its *exact* worst-case number of labels is governed by a span in
squared quadrature, not by the total number of old tasks or only a sign. This is
a synthetic finite-error calculation, not a receiver or host result.

## Lock the source, information, and losses

A predeclared shared calibration register applies one additive complex offset
\(-t+i v\) to three contexts. It cannot write three context-dependent offsets or
reuse a measured old output as new truth. The intended context has baseline
signed real residual \(a\in\{-A,A\}\) and ignores its quadrature. Its improvement
in **squared signed error** is
\[
g_a(t)=a^2-(a-t)^2.
\]
Choose \(0<m\le A\) and require a fixed positive gain
\(G=2Am-m^2\). The control word is modeled as a real set-point satisfying
\(t^2+v^2\le W^2\); a quantized set-point changes the zero-error frontier and is
not silently included.

Two already validated held contexts are coherent unit-calibration responses
with common amplitude \(R\) and conjugate directions:
\[
z_\pm=c\pm i b(c),\quad b(c)=\sqrt{R^2-c^2},\qquad
c\in[-U,-L]\cup[L,U],\quad 0<L<U<R .
\]
A physically meaningful fixture is a fixed-amplitude conjugate pair read in one
independently keyed I/Q basis, with one shared center offset register. It does
not assert arbitrary field recordings are conjugate. The truth of **each old
power** is \(R^2\), validated independently and unchanged by a software
calibration write; the baseline reads it exactly in *every* world. Giving those
two exact baseline powers to the writer still reveals nothing about \(c\).
The old reported power after the write is \(|z_\pm-t+i v|^2\). Each old absolute
power error must be at most \(D\) separately (equivalently squared power loss at
most \(D^2\)); no old averaging with the intended gain. Units of \(a,c,t,v,R\)
are the common calibrated amplitude; \(G,D\) have amplitude-squared units but
refer to different errors.

The signs of \(a\) and \(c\) can vary **independently**. The reader has no raw
old I/Q side channel. Its two available signed scalar probe types are \(T\),
the intended residual \(a+\xi_T\), and \(C\), the real quadrature
\(c+\xi_C\) of one co-calibrated held phasor from a genuine matched reference
read, with \(|\xi_T|\le\eta_T,\ |\xi_C|\le\eta_C\). Both use the actual same
calibration and fixed units, not a later unrelated sample or a copy of a
stored power. Errors are arbitrary within the declared bounds; no stochastic
independence. In the cache alternative the old encoder knows the signed \(c\)
and certifies its value still applies at write time, but cannot know \(a\)
before the new target probe. No mixed scalar or hidden alternate monitor is
in the menu. The result is conditional on these physically audited controls.

Assume
\[
m\le2L,\qquad B:=\min(W,2A-m)\ge 2U,\qquad
W\le2\sqrt{R^2-U^2}.
\tag{1}
\]
A release must meet both gain and held-loss conditions in every physical world
compatible with the actual data. No write is always safe for held loss, but
does not earn \(G\). Require **release on every aligned world** \(ac>0\);
unaligned worlds may return no write. For the main comparison use
\(0\le D<m(m+2L)\). At that cap an unaligned world in fact has no legal write
that earns \(G\), even when both true real parameters are disclosed.

## The nonlinear obstruction and exact compatible-band test

Multiply \(a,c,t\) by \(\operatorname{sgn}(a)\) to analyze \(a=A\); this
preserves the objective and both held errors. The gain condition is exactly
\(m\le t\le2A-m\), by the factorization
\(g_A(t)-G=(t-m)(2A-m-t)\). The two old power changes are
\[
t^2+v^2-2ct+2b(c)v,\qquad t^2+v^2-2ct-2b(c)v .
\]
Their maximum absolute value is
\[
|t^2+v^2-2ct|+2b(c)|v|
\ge |t^2-2ct| + 2b(c)|v|-v^2
\ge |t^2-2ct|.
\]
Here \(|v|\le W\le2b(c)\) by (1). Hence \(v=0\) weakly beats every
transverse choice pointwise, and frees hardware radius. On a known aligned
world exact old preservation forces \(v=0,t=2c\): subtract the two equalities,
then factor \(t(t-2c)=0\); \(t=0\) cannot earn gain. This nonzero reflection of
the real old quadrature is a solution of the **power** equations, missed by
taking only first-order old-power variations. If \(c<0\), the minimum old
worst deviation for \(t\ge m\) is at least \(m(m+2L)\). This is infeasibility
with oracle information, not a missing target read.

Let the compatible positive \(c\) values have infimum \(\ell\) and supremum
\(u\). They need not fill the interval. At transverse optimum, continuity
gives the supremum over that cell as \(t\max\{|t-2\ell|,|t-2u|\}\). For
\(p=\ell+u\), it is \(t(2u-t)\) on \([m,p]\) and \(t(t-2\ell)\) on
\([p,B]\); \(p\in[m,B]\) from (1). The first piece is concave, the second
nondecreasing. Thus the exact optimum is
\[
J(\ell,u)=\min\{m(2u-m),\,u^2-\ell^2\}.
\tag{2}
\]
The minimizing writes are the corresponding \(t=m\) or \(t=p\). In the
stated cap regime this simplifies to the useful **if and only if**
\[
\text{the writer may earn }G\text{ on this cell}
\quad\Longleftrightarrow\quad
\text{all }c\text{ are aligned and } u^2-\ell^2\le D.
\tag{3}
\]
Indeed, if the first term of (2) is at most \(D<m(m+2L)\), then \(u-m<L\).
Also \(u-m\ge-L\), since \(u\ge L\) and \(m\le2L\).
Therefore
\(u^2-\ell^2\le u^2-L^2\le u^2-(u-m)^2=m(2u-m)\le D\).
For a safe cell, use \(t=p\) and \(v=0\). The exact center in **write
amplitude** is \(\ell+u\); using the middle of a *power* bin as though it
were a field amplitude is not the decoder.

## Minimum live schedule and minimum trusted old cache

No single available probe is enough. With only \(T\), worlds
\((a,c)=(A,L)\) and \((A,-L)\) can have identical reports and old powers;
the former must earn gain and a write would damage the latter. With only
\(C\) the analogous pair \((A,L),(-A,L)\) needs incompatible intended
directions. These exact same-transcript barriers also apply to repeating
only one probe, even though each such repetition can in principle be a
genuine observation. Adaptivity cannot evade the one-read obstruction for
the declared menu, nor does the claim rule out a hypothetical different
physical probe. The selective requirement matters: without release on
aligned worlds, always abstaining is trivial.

With one of each signed probe, a safe and complete deterministic schedule
exists **exactly if**
\[
\eta_T<A,\qquad \eta_C<L,\qquad
U^2-\bigl(\max(L,U-2\eta_C)\bigr)^2\le D .
\tag{4}
\]
If \(\eta_T\ge A\), the report 0 is shared by \(\pm A\) with the same \(c=L\).
If \(\eta_C\ge L\), the report 0 is shared by \(\pm L\) with the same \(a=A\).
These are closed-error boxes, so contact at equality is failure. Otherwise
signs are certified. Abstain on a mismatch; on a match, compute the compatible
interval by reflecting the signed guard report if needed and clipping
its error interval to \([L,U]\). For an upper endpoint \(u\), the lower
endpoint is at least \(\max(L,u-2\eta_C)\).
The function \(u^2-(\max(L,u-2\eta_C))^2\) is increasing (piecewise quadratic
then linear), and its largest feasible value occurs at \(u=U\). The guard
report \(U-\eta_C\) attains that very interval, including the entire error
width where applicable. Then (3) proves both directions of (4); signs alone
do not certify an accurate corrective magnitude. A target-first and
guard-second schedule suffices; order is not an identified asymmetry in
this static episode.

Alternatively retain an arbitrary deterministic old label of \(c\), then
read only \(T\) with \(\eta_T<A\). For \(D>0\) the exact count is
\[
C_{\rm old}=2\left\lceil\frac{U^2-L^2}{D}\right\rceil
\quad\text{labels, or}\quad
\left\lceil\log_2 C_{\rm old}\right\rceil\ \text{bits}.
\tag{5}
\]
Each occupied label must have only one sign: a mixed sign label has the
same first obstruction even after \(T\). For a fixed sign the hull of
\(c^2\) per label must have length at most \(D\) by (3), regardless of
whether the encoder's cells are disconnected. Finitely many such intervals
covering \([L^2,U^2]\) require at least the stated ceiling by total length.
One sign plus adjacent bins of squared quadrature attains it, choosing an
endpoint convention to assign shared boundaries. With \(D=0\) the required
label map is injective on signed \(c\), so no finite cache can replace an
exact guard on the continuous band. The cache saves a read **only if** a
receipt guarantees that this old \(c\) still applies; if the fresh coherent
calibration changes independently, old bins no longer restrict it. The
protocol compares cache-only guard to fresh guard, not a mixed-channel
coding theorem.

## Locked fixture, controls and what a real comparison could disprove

Use \(A=4,m=1,G=7,L=1,U=2,W=6,R=5,D=1\). The writer must not infer
\(c\) from powers: both held baselines are always 25. A matched live guard
with \(\eta_C=1/8\) has worst squared-quadrature span \(15/16\), safe; with
\(\eta_C=1/4\) the span is \(7/4\), unsafe for some aligned transcript.
The exact guard threshold at this cap is \((2-\sqrt3)/2\).
A still-valid old guard uses six labels, hence three cache bits under
fixed-length binary coding. Three equally spaced *voltage* bins per sign do not
attain the same test: the top bin \([5/3,2]\) has power span \(11/9>1\).
A target-only full correction \(t=4\) at \(a=4,c=1\) earns the maximum
intended gain but harms both held powers by 8; \(t=2\) safely earns 12.
Even when the sign \(c>0\) is externally given, exact zero-damage writes
at \(c=1\) and \(c=2\) require different nonzero words.

**Single-held sham.** On the same physical fixture take
\(c=25/13,\ b=60/13\) and \(t=25/13,\ v=5/13\). The intended gain is
\(1975/169>7\). The held positive-quadrature phasor is moved to \(5i\) and
its power is exactly preserved; the other is moved to \(-55i/13\) and its
power changes by \(-1200/169\). One old monitor would pass a damaging
write. Check the two old contexts independently, not only the improved
target or one guard-linked context. Also keep real matched guard reads
separate from replay. An actual rig would first have to authenticate
the shared additive register, paired amplitude/lineage, I/Q axis, bound
on read errors, and held baseline truth. An implementation with an extra
bypass or task-specific update is not a test of this model. No such data,
timings, energy or model updates were collected here.

## Prior result and verification boundaries

- [Q13 shared signed error, 6b45445](https://github.com/20171806011/EM-FloatFormer/blob/6b454457a51f926f6dadd7e67787d034964c2837/research/dec09_q13_joint_error/README.md)
  gives a minimax **estimation** radius for typed linear comparisons. Here there
  are parameter values completely known to the analyst for which no legal
  write can earn gain and preserve the old powers, and different safe writes
  for indistinguishable positive calibration values.
- [Q18 rank frontier, e654724](https://github.com/20171806011/EM-FloatFormer/blob/e65472469cd42745fc551aaec2a3441e95bc1746/research/dec09_q18_local_patch_frontier/README.md)
  and [rank two, 2b2c15b](https://github.com/20171806011/EM-FloatFormer/blob/2b2c15b9447c4d0b5b7da7729c6b2ca04a958230/research/dec09_q18_rank_two_patch/README.md)
  hold signed diagonal benefits/old leakage against rank constraints. Here
  there is one fixed shared register, already known old power, actual
  nonlinear change in the old response, and an exact read-vs-cache threshold.
- [Q9 joint-only evidence, 2f982f3](https://github.com/20171806011/EM-FloatFormer/blob/2f982f321d90b96df7b4b2e2b20c1926a88b57f4/research/dec09_q9_joint_only_evidence/README.md)
  concerns different scoring on a joint response rather than a physically
  coupled write. Neither experiment implies a general trained-host transfer.

```text
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true CollateralWrite.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 checks 16 integer algebra/inequality declarations, including the
two-monitor power identity, projection dominance, exact zero-damage
reflection, gain factor, optimal-band polynomial comparisons, exclusion of a
smaller misleading write and overlap of the signed report intervals. They
support the algebraic core but do not formalize the full real minimax
statement, the square-root coherent realization, the finite interval-cover
argument or its field qualification. The full mathematical proof above is
written; the independent Python oracle uses exact rational replay, permits
nonlinear finite cache partitions, and claims no receiver data.
