# Q7/Q9: a fresh timestamp does not certify a cached reference

For a cached reference subject to monotone physical drift with known
upper slew \(L\), the entire feasible older history can be replaced by
two numbers for later freshness checks. If both “still usable” and
“stale” remain possible, an authenticated, physically anchored check
at time \(s\) for target time \(T\) is uniformly decisive exactly when
\[
                  L(T-s)+2e<\gamma ,
\]
where \(e\) bounds that check's error and \(\gamma\) is the real
freshness-to-staleness margin. **No adaptive schedule of arbitrarily
many poorer or earlier checks can guarantee a decision** under the
same bounded-adversarial error contract. A known true timestamp says
which delay to charge; it cannot establish the slew bound or give a
state observation. One qualified check can return just one bit.

## 1. What is authenticated, what is assumed

Fix one physical calibration state and one known direction of drift.
Let \(d(t)\) be the true residual in physical units relative to the
old saved reference, for example uncompensated upward carrier offset
in Hz. Assume that on the protected interval
\(0\le d(t')-d(t)\le L(t'-t)\) for all \(t'\ge t\), with independent
support for the common known \(L\). The calibrated baseline may be
exactly \(d(0)=0\); more generally include its certified interval in
the history. The loss/acceptance below is one-sided. If the true
loss is absolute error and there can also be a downward excursion,
this one-sided model is not sufficient without a separate guard.

Historical receipts are finite nonempty constraints \(d(t_i)\in
[a_i,b_i]\) with \(a_i\le b_i\); \(t_i\) are true authenticated
acquisition instants on the same physical coordinate, not readout
or replay timestamps. Receipt IDs, admissible time, known baseline,
units and any independent drift claim are fixed outside the
decision-maker. The last such instant is \(s_0\). The requirement is
about physical state at the planned target epoch \(T\ge s_0\) **before**
seeing the target reading. The optional extra measurements below
are new eligible checks with \(s_0\le s\le T\), not repeated access to
older hidden raw data or a changed receiver. If a physical
application requires the authorization before T, require \(s<T\)
or account for receipt/decision latency by excluding checks that
cannot return before authorization.

The first theorem treats interval membership as the complete feasible
history, with no additional correlations between interval errors. A new
anchored point check \((s,e)\) returns \(z=d(s)+\eta\) for any
\(|\eta|\le e\). Errors may take *any* values within those individual
bounds jointly across the sequence. “Anchored” means the report genuinely
bounds the same physical quantity, not that noise draws must be
stochastically independent. There is no Gaussian/IID averaging
assumption, no optional time window averaged into a point, and no claim
that a measured RF frequency is unwrapped or is on a common clock just
because its timestamp parsed.

## 2. Exact older history and the smallest future summary

Write \((x)_+=\max(0,x)\).
A history is feasible iff for all i,j,
\[
                    a_i-b_j\le L(t_i-t_j)_+.
\]
Necessity follows from monotonicity and the upper slew inequality.
For sufficiency form the lower and upper functions
\[
  d_-(t)=\max_i[a_i-L(t_i-t)_+],\qquad
  d_+(t)=\min_i[b_i+L(t-t_i)_+].
\]
Each term has increments in \([0,L\Delta t]\), and finite maxima and
minima preserve that property. Both functions satisfy *every* historical
interval: the own-time term certifies the appropriate bound and the
pairwise inequalities give the other one. Every admissible path satisfies
\(d_-(t)\le d(t)\le d_+(t)\) by the two directed time comparisons.
Both endpoints occur globally, and any intermediate value at a given t
is reached by clamping a constant into the two ordered envelopes using
min and max. This proves exact pointwise feasibility, not conditional
independence of the physical state at different times.

In the future \(t\ge s_0\), exactly two numbers summarize the old
usable state:
\[
            A=\max_i a_i,\qquad B=\min_i(b_i-Lt_i),\qquad
            d(t)\in[A,Lt+B].
\]
Source epoch, fixed units, public \(L\) and timestamp basis are required
metadata, not silently encoded in these two numbers. With a new
compatible trusted receipt \(d(s)\in[a,b]\) at \(s\ge s_0\), write
\(A'=\max(A,a)\), \(B'=\min(B,b-Ls)\); verify
\(A'\le Ls+B'\) before accepting it. A failing test is incompatible
evidence, not a guaranteed reversal. For fixed tolerance \(\tau\)
without a gap promise, certifiably usable means \(LT+B\le\tau\);
certifiably stale means \(A>\tau\); otherwise report unknown. If a
cached *numerical* offset were retained but the interval were discarded,
the resulting status could change.

**Exact finite cache exhibit.** With public \(L=1,s_0=M,T=M+1\)
and old calibrated \(d(0)=0\), allow a last historical interval
\([a,b]\) for every integer \(0\le a\le b\le M\).
Every such interval is feasible; even two simultaneous physical
checks of the same state with common declared radius \(M\) can
produce it by differing in center, with individual ranges
\([a,a+2M]\) and \([b-2M,b]\). At the fixed future T the interval
is exactly \([a,b+1]\). Two distinct endpoint pairs have different
complete usable/stale/unknown signatures over later possible
integer tolerances: the first safe threshold gives the upper
endpoint, and stale thresholds encode the lower endpoint.
Thus the exact fixed-width stored-state cost for that task family
(from the point receipts, with no later historical raw access)
is \(\lceil\log_2((M+1)(M+2)/2)\rceil\). The upper bound encodes
the interval pair. For \(M=255\) it is **16 bits**, not the old
timestamp or one fitted expiry time. This is a worst-case finite
receipt class, not a claim about quantization needed in every
device or a requirement to store exactly two raw floats.

## 3. Exact uniform decision timing under a declared margin

Prespecify the promised classes **usable** if \(d(T)\le\tau\) and
**stale** if \(d(T)\ge\tau+\gamma\), \(\gamma>0\). Between them,
no binary decision is assumed correct; an operational system must
treat that band according to separately declared abstention or
cost semantics. A feasible historical transcript can already rule
out either class: both are possible exactly if \(A\le\tau\) and
\(LT+B\ge\tau+\gamma\). If only one promised class is possible,
no new probe is necessary for the conditional task. If no
promised class is possible, this is an out-of-contract case,
not a certified fresh/stale label.

**One-check sufficiency.** At \((s,e)\), write \(g=L(T-s)\).
A usable path can report at most \(\tau+e\) because it cannot
decrease. A stale path can report at least
\(\tau+\gamma-g-e\) because it cannot rise more than g. If
\(g+2e<\gamma\), use the sign of
\(z-(\tau+(\gamma-g)/2)\); one independently checked comparator
bit suffices for the promised classes. If a gate has access to
a scalar rather than this bit, it can also check interval
consistency and sometimes make a pointwise certification even
when the uniform test fails. The inequality is strict because
ties can have a common report.

**Matching lower bound on the entire menu.** Condition on any
feasible fixed history with both classes possible. Put
\(U_0=Ls_0+B\) and
\(U(s)=U_0+L(s-s_0)\). Define two tails on \([s_0,T]\):
\[
\begin{split}
   f(s)&=\min(U(s),\tau),\\
   h(s)&=\max(f(s),\tau+\gamma-L(T-s)).
\end{split}
\]
Both are monotone with slew bound L. At \(s_0\) they give
values in \([A,U_0]\): \(A\le \tau\), and
\(\tau+\gamma-L(T-s_0)\le U_0\) by feasible staleness.
Choose for **each** starting value a historical path having
that exact value and fitting the **same complete history**,
as proved in section 2. Form its continuation by joining at
\(s_0\); any increment crossing \(s_0\) obeys the bound by
addition. The true older paths need not be equal, but all their
historical reported intervals and provenance are equal and
the old raw states are unavailable. The endpoints at T are
\(f(T)=\tau,h(T)=\tau+\gamma\).

For all eligible s simultaneously,
\(\tau+\gamma-L(T-s)\le U(s)\), so
\[
                h(s)-f(s)=(\gamma-L(T-s))_+ .
\]
If every allowed \((s,e)\) fails the strict condition, the same
pair has gap at most \(2e\) at each such action. Their closed
report intervals intersect. For instance preassign
\(z(s,e)=\max(f(s),h(s)-e)\) on the entire unqualified menu;
this is a legal common report for both worlds, including
equality. An adaptive algorithm using equal earlier reports
and the same random tape chooses the same subsequent action
and sees the same preassigned report. No count or selection
of such probes can guarantee a correct binary answer. If
forced to choose and randomization is allowed, worst-case
error is exactly \(1/2\) (two identical-transcript worlds;
fair coin upper bound). This is not the false claim that no
possible report can help pointwise, or that averaging
independent high-quality measurements never helps in a
different stochastic model.

Practical deadline: if the old transcript is ambiguous, decide
using its actual guards and the latest **admitted state**
check, not the latest metadata. If L is unknown with no
finite certified upper bound, even arbitrarily many perfect
checks before a fixed strict deadline \(s<T\) cannot exclude
an arbitrarily fast but finite monotone rise afterwards.
A new state check at T or an independent future-variation bound
is then essential for a uniform conclusion; at T the margin
only needs \(2e<\gamma\). If no positive separation is promised
and staleness means *strictly* \(d(T)>\tau\), a last exact
target-epoch check settles the binary predicate, whereas for
an ambiguous history any nonzero residual upper slew over a
strict delay, or a positive error at T, permits arbitrarily
close opposing paths.

## 4. Common-bias channels are a different contract

A fresh, same-lineage raw report may be
\(z_s=x(s)+b+\eta_s\), with a persistent but unknown bias \(b\).
Readings from that new lineage may constrain *later increments*
but do not in general identify the offset relative to the old
calibrated reference. An exact alias is already allowed with
a fixed historical interval \([0.30,0.60]\) at 70 seconds and
exact earlier baseline 0. In the rational fixture below, let
one path remain at \(0.60\) after time 70 and let the other
rise from \(0.60\) to \(0.80\) between 70 and 80 before
remaining constant, with both paths following a shared valid
prefix to 70. Allow the unanchored new meter from 80 on.
Biases \(+0.10\) and \(-0.10\) give identical raw reports
0.70 in the two worlds **even at T**. The true acquisition
timestamps and declared lineage are all respected. A co-timed
calibrated direct read or an independent valid bridge for the
meter's bias breaks this alias.

Conversely, if a baseline in the **same jointly certified
bias regime** survived, subtract
\(z_s-z_0=(x(s)-x(0))+(\eta_s-\eta_0)\).
The common persistent term cancels, so a qualified differential
check uses the drift actually at issue with error bounded by
\(e_s+e_0\) for an exact stable-bias model. A certified difference
bound on biases can be added if appropriate. Intercepts from
other devices or independently measured coordinates need their
own calibration and are not interchangeable. This single-probe
sufficiency can be fed into section 3; the lower bound there
should not be reapplied mechanically if there are additional
joint restrictions (e.g. all reads share the same old-error term),
because its proof requires the stated product bounded-error
possibilities. The label “same lineage” alone proves no stability
of its measurement bias.

## 5. Concrete timing certificate and benchmark use

In a synthetic scalar-frequency example, let
\(T=100\) s, \(L=0.020\) Hz/s, \(\tau=0.60\) Hz,
\(\gamma=0.20\) Hz. An exact starting baseline and a trusted
interval \([0.30,0.60]\) at 70 s give the future interval
\([0.30,1.20]\), which allows both promised classes. A matched
anchored sensor with \(e=0.025\) Hz must acquire strictly after
92.5 s for a guaranteed pre-target answer. At 92.5 s both
worlds can report **0.625 Hz**; at 94 s the respective
report bounds are \(\le0.625\) and \(\ge0.655\), so a bit
compared to 0.640 Hz suffices. With the *unanchored* new meter
described above even a nominally zero-noise acquired report at
100 s need not answer the freshness question.

Lock the following separately in a controlled trial: requested
lineage and physical correction, old certified state interval,
planned T versus actual acquisition/receipt conversion,
independent prior support for \(L\), tolerance and slack,
sensor bias regime, chosen state-guard budget and returned bit
or reasoned refusal. Score old/fresh usability with independent
matched state evidence. A correctly replayed old receipt, a
new timing label, or a small frequency residual alone should
not get ruling credit. A trusted empirical speed bound may fail
on a clock reset or other changed regime; that is declared
out of scope, not an excuse to certify against the wrong bound.

This is a different estimand from
[the Q7 reference-provenance audit](https://github.com/20171806011/EM-FloatFormer/commit/91769b208d3d0fba92f522429f42026084eb221e)
and [BRAMS reference-age replay](https://github.com/20171806011/EM-FloatFormer/tree/9e6f95f911f5d32b8d9b5ecc62fc131cc32a561b):
they separate processing, timestamps and recorded support, with
no pre-read physical slew calibration established. The prior
[M8 lineage-lifetime result](https://github.com/20171806011/EM-FloatFormer/blob/2296b65f1fd2d7d7b90bcad921e129126e7757db/research/m8_lineage_lifetime/README.md)
identifies the first threshold age across many binary lineages
with possibly corrupt entire rows and complete row audits;
here the target is one continuous physically calibrated state
at a requested time, with no such corruption promise.
[Clocked revision synthesis](https://github.com/20171806011/EM-FloatFormer/tree/e339fe85dafc7dbf5f45b7553e1eeb8648df31f7/research/dec09_clocked_revision_synthesis)
requires independently verified source and epoch before
comparing physical Hz; this extends rather than assumes away
that boundary, by giving exact state and acquisition-time
conditions within the matched drift model. The distinct
[common background meter problem](https://github.com/20171806011/EM-FloatFormer/blob/8e1b141201a2940d9bf4abf3eb667905529e8b23/research/dec07_meter_drift/README.md)
cancels low-degree polynomial backgrounds in balanced energy
measurements, not this monotone point-in-time freshness test.
No new recordings, fees, or detector validation.

## Reproduce and Lean scope

    python3 -B verify.py | cmp - exact-check.txt
    lean --version
    lean --trust=0 -DwarningAsError=true DriftGuard.lean | cmp - lean-axioms.txt
    sha256sum -c SHA256SUMS

Twenty-eight Lean 4.19 declarations pass: complete finite-history
feasibility and exact intermediate reachability for integer-valued
slew paths, min/max envelopes, old-time collapse, robust
separator inequalities, the safe/stale gap and shared report at
equality, common-bias algebra, and identification of interval
endpoints by all tolerance statuses. The continuous interpolation,
history-joined optimal menu theorem, unknown-L and bias world
arguments and finite cache counting are written proofs, not
end-to-end formalized. The independent Python oracle enumerates
integer step trajectories against 729 histories, performs 89,100
direct report-set comparisons, verifies one common safe/stale
pair for all unqualified actions on each of 9,900 ambiguity
cases (including 9,864 equality checks across probe choices),
and counts all 32,896 exact cache signatures.

