# Unknown channel: a single controller for the whole interval

## What the experimenter knows

Let \(p=1/4\). The read order is public and is either
A: \(p,p,r\) or B: \(p,r,p\). Nature chooses one fixed number \(r\)
in a known interval \([l,h]\subseteq[1/4,3/10]\), hidden from the
controller; **just one read** uses this error. The latent prior, legal
predicates, state limits and log score are unchanged. A single controller
and decoder, possibly randomized independently of \(r\), must work for
all \(r\) without a calibration oracle. Always compare with the very
same known-channel ceiling \(C(r)\) of the full-history reference.
This is worst **excess risk against an informed reference**, not a
claim that that reference could learn the missing error rate for free
from three receipts.

Let \(V_k(r)=C(r)-L_k(r)\) be the known-channel optimal expected gain
at width \(k=7,8\), given in [LOCAL.md](LOCAL.md). For \(l<h\), set
\[
 \ell_C(s)=\frac{h-s}{h-l}C(l)+\frac{s-l}{h-l}C(h).
\]
Then for either order
\[
 \boxed{\inf_\pi\ \sup_{l\le r\le h} [C(r)-G_\pi(r)]
      =\max_{l\le s\le h}[\ell_C(s)-V_k(s)]} \tag{6}
\]
where \(G_\pi\) denotes the actual expected log gain of the full policy
**including the frozen decoder**. One deterministic policy optimized
at a maximizer \(s^*\) attains this. It needs only that design's finite
menu, not the continuum of menus for other crossovers.

**Proof.** Fix the policy first. Condition on whether the one
uncertain channel flips, sampling an unused flip even if the read is
skipped. Everything else, including subsequent feedback choices, has a
law independent of \(r\) conditional on that flip. Hence \(G_\pi\)
is affine in \(r\). A decoder that assigns zero mass-density on
a positive-probability set can be discarded; finite log gains suffice
for the optimum. Mixing the two endpoints with mean \(s\) therefore
gives a lower bound
\(\ell_C(s)-G_\pi(s)\ge\ell_C(s)-V_k(s)\).
Maximize over \(s\). Conditioning on public or private random seeds does
not weaken this argument.

For achievability choose the known-channel optimizer at \(s^*\).
Its affine gain touches \(V_k\) from below there. At an interior point
its slope equals \(V_k'(s^*)\) since the closed form is differentiable
on the specified segment (one fixed face, with a smooth one-sided
limit at \(p\)). At an endpoint use the continuous limiting construction:
the weights, CDF boundaries and positive-posterior medians of the chosen
face are continuous in its design parameter. All noiseless command
indicators converge except at finitely many limiting boundaries;
positive likelihoods bound the log densities uniformly. Thus both
endpoint gains, hence the affine slope, converge to the chosen
one-sided tangent. For eight labels the same is immediate for the Gray
code with its design-channel posterior decoder. The derivative condition
for a maximum, including one-sided endpoints, is
\[
 [\ell_C'-G_\pi'](r-s^*)\le0\quad(l\le r\le h).
\]
Finally \(C(r)\le\ell_C(r)\) by convexity, proving the opposite bound
in (6). For a singleton interval this reduces directly to known-channel
optimality. This use of a tangent **does not** generally extend to two
uses of the same unknown parameter, where the expected gain of a
fixed policy can be quadratic.

## A rational 7/8 verdict that does not need the maximizer

Take \([l,h]=[.25,.30]\) and \(\epsilon=183/100000\).
With \(r\) known beforehand, the two balanced constructions from
LOCAL cost at most \(tJ/4\) and \(J/8\) respectively, where
\(t=.25+r/2,\ J=D_0((r-.25)/t)\le1/120\). Both are below
the tolerance, and six labels fail uniformly.

**Unknown order-A error, seven suffice.** Use the balanced face A
construction at the fixed design \(s=27833/100000\), \(a=1/4,\ b=1/2\),
including its exact **design** posterior. Do not change the decoder at
evaluation. Integrating the actual path probabilities against this frozen
log density gives endpoint deficits in
\((.00179322,.00179323)\) and \((.00179705,.00179706)\).
These bounds are enclosed by rational interval arithmetic in the CPU
replay. For a fixed policy \(C-G_\pi\) is convex, so no interior point
is worse.

**Unknown order-B error, seven fail.** Mix endpoint experiments with
weights \(2/5,3/5\) to obtain \(m=7/25\). The secant gap
\(\ell_C(m)-C(m)>116273141/78125000000\) is certified by the
even-power series for \(D_0\). At \(m\), (3) gives
\(J\ge(m-p)^2/(2t^2)=1/338=:k\).
The B support lower bound is at least \(2k(S-3B_2/8)\)
(use nonnegativity where the bracket is negative). Its contrast range
is \(2k\), so at the design point \(L_7(m)\ge k/8-k^2\);
later merges and skips already lose more. Hence (6)'s lower bound
exceeds
\[
 116273141/78125000000+k/8-k^2 > .00183.
\]

**Eight suffice in both orders.** Use the preset Gray code with the
decoder computed at \(s=11/40\). The full reply law is uniform for every
\(r\). Thus the posterior mismatch penalty is just the likelihood KL of
the one affected BSC:
\[
 r\ln(r/s)+(1-r)\ln((1-r)/(1-s)).
\]
At the endpoints the deficits are below \(.001599\) and \(.001540\).
Thus the same calibration uncertainty changes the minimum from seven to
eight **only when the changed read is in the middle**. No independent
calibration reads, metadata or policy retuning are included.

## Enclosures and a narrow-interval check

The exact CPU audit also sandwiches the minimax deficits. At rational
\(s\), evaluate the right side of (6) there for the lower bound.
For the upper bound round the grouped design probabilities outward
to an available rational endpoint of each interval, realize the
corresponding feasible weights exactly, freeze that decoder, and
integrate the two actual endpoint log gains. Eight labels just require
the mismatch KL. The displayed brackets round outwards.

| Order, width | Rational \(s\) | Lower | Upper |
|---|---:|---:|---:|
| A, 7 | 27833065 / 100000000 | 0.0017948635 | 0.0017948637 |
| B, 7 | 27937972 / 100000000 | 0.0018694305 | 0.0018694307 |
| either, 8 | 27476428 / 100000000 | 0.0015691934 | 0.0015691939 |

As a separate tolerance check, freeze *exactly* the rational A policy
and decoder from [TIMING.md](TIMING.md) at \(s=.30\). Even for
\(r\in[.288,.30004]\), its endpoint deficits are below \(.00076334\)
and \(.00077960\), so the entire interval meets \(.000780\).
All four negative controls there still fail uniformly in the sense
of a worst-case requirement: \(r=.30\) alone rules out seven.
An eight-label Gray decoder at \(s=.30\) covers the interval too.
This narrow interval test does **not** extrapolate the LOCAL optimum
formula above .30; it uses only affine fixed-code scores and convexity.
