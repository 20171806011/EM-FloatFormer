# Q2: an optimal wrapped-phase tap with uncertain step magnitude

**Result.** In the calibrated quadratic-clock model of [a986cbc](https://github.com/20171806011/EM-FloatFormer/commit/a986cbcbc1ad46f2247a092e2e827aecf5d98bd4), the receiver need not know the exact step area. Let its allowed interval be (A=kH\in[1-d,1+d]), (0\le d\le 1/5), with the known flat frequency (F>(1+d)/H), (|b|,|c|\le K<H/2), and (FK\ge 2). Same three base taps, product of closed circular error balls of radius (\eta_0); one additional fixed tap, error radius (\eta_1). At either sign of (s_*=1/\sqrt 2), the robust decision is possible **iff**
$$
  2(\eta_0+\eta_1)<(1-d)\frac{\sqrt 2-1}{2}.
$$
This is the best margin over all continuous choices of the single fixed extra tap, uniquely in absolute coordinate. The position is 70.71% of the nominal half-window from the trigger, i.e. 14.64% or 85.36% of the full window. No base-winding guards are needed. The assertion is not a discrete-grid, adaptive-choice, unknown-carrier or Gaussian-noise result.

## Lower bound on the separation at the ideal tap

Use (b,c) for flat and step clock curvature and (\beta) for the origin phase difference. The base differences before adding (\beta) are (0,D_0,D_1), where (D_0=(F-k)c-Fb-A) and (D_1=-2kc). If the two hypotheses can share the base report, choose integers (n,m) so their lifted residuals (e_0=\beta), (e_1=\beta+D_0-n), (e_2=\beta+D_1-m) lie in ([-2\eta_0,2\eta_0]), taking a suitable real representative for (\beta). No upper bound on either winding is needed.

Write (s=|x|), (w=1-s^2), (g=s(1-s)). Direct substitution of the base residuals gives the extra phase difference, modulo one, as
$$
 A g+w n+ w e_1+s^2 e_0\quad (x\le0),\qquad
 A g+w n+s^2m+w e_1+s^2e_2\quad (x\ge0).
$$
For the left side start from (\beta-A(1-s)+w[(F-k)c-Fb]). For the right side start from (\beta+D_1-A(1-s)+w[(F+k)c-Fb]), and use ((F+k)c-Fb=(F-k)c-Fb-D_1). This also verifies the unguarded right-side winding term (+s^2m).

At (s_*), let (M=s_*-1/2=g(s_*)). Since (s_*^2=w=1/2), the integer terms reduce to parity modulo one. The two circular residues before the base-error interpolation are (AM) and (AM+1/2); their distances to integers are at least ((1-d)M). For the odd branch use (1/2-(1+d)M\ge (1-d)M) since (2M<1/2). The residuals are convex combinations with magnitude at most (2\eta_0). Thus no shared extra report is possible above the stated strict margin. This proof still works with arbitrary admitted noisy base windings.

## Matching ambiguity and why moving the tap cannot help

Put (a=1-d). Set (c=0) and (b=-(A+n)/F) to realize exact base aliases with the same origin. The extra residue for either sign is (A g+w n). At the ideal tap, (A=a,n=0) gives exactly (aM). At any other magnitude, there exists a feasible alias with strictly smaller circular distance:

* (0\le s\le5/8): choose (A=1,n=1), with (b=-2/F). The distance is at most (|s-2s^2|\le5/32< (4/5)M\le aM); the positive part on ([0,1/2]) is bounded by (1/8) by completing the square.
* (5/8\le s<s_*): choose (A=a,n=-2), feasible since (|A+n|\le2). A representative is (a g+2s^2-1). It strictly increases to (aM) (derivative (a+(4-2a)s)); its negative part is at most ((14-15a)/64\le1/32<aM).
* (s_*<s\le1): choose (A=a,n=0); its distance is at most (ag<aM) by strict decrease of (g).

For any of these aliases, if its extra distance to an integer is at most (2(\eta_0+\eta_1)), shift the common origin difference toward the nearest integer by at most (2\eta_0), then take circular midpoints in the base and extra reports. That constructs one report allowed by both worlds. It includes equality and shows the robust threshold is necessary. The familiar lifted placement (s=1/2) is still an exact alias when (A=1,n=1), even though the model permits other areas.

## Verification scope

```sh
lean --trust=0 -DwarningAsError=true AreaRobust.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Six Lean 4.19.0 declarations verify integer-scaled residue brackets, additive error margins, threshold contact, envelope arithmetic and parity. The real-valued clock reduction, interpolation, strict optimality over continuous position and circular midpoint argument are written proofs, **not** end-to-end Lean. No GPU/dataset or instrument measurement. The interval radius (1/5) is a proved sufficient regime, not an assertion of the largest possible radius. The nearest grid tap can admit new windings; this proof does not certify rounding (s_*).
