# Q12/Q16: exact matched-view power need not locate the decisive old window

**Decision.** A passive, reciprocal and exchange-symmetric two-mode receiver
can correctly predict every individually measured port power on the entire
equal-input-power family, and even exactly predict the complete complex
output on the original common mode, yet fail to identify which old window
matters under a lawful one-window attenuation. Two physical transfer
settings give identical old evidence and ordinary predictions, but opposite
indexed intervention labels. The missing calibration is specific:
**port-power calibration must excite unequal input powers**, or it must
measure a signed coherent differential quadrature. More equal-power
phase diversity, even on both output power channels, cannot do it.

## Declared receiver, visibility, and lawful change

Bind two original, nonoverlapping coherent windows to two fixed mode inputs
of a stable linear passive combiner, using matched delays and a trusted
phase convention. For instance each window's mode is the calibrated
coherent amplitude of four samples \(z_j i^n\), \(n=0,1,2,3\), with
phase-locked trigger, same narrowband carrier, and identified registration.
This is not a claim about substituting arbitrary archived RF trajectories.
Use the symmetric and antisymmetric unit modes, with projectors \(P_+\), \(P_-\).
The calibrated symmetric-mode eigenvalue is 1; the antisymmetric eigenvalue
is \(\lambda=a+ib\), \(|\lambda|=1\). The receiver family is
\[
U_\lambda=P_++\lambda P_-=
\frac12\begin{pmatrix}1+\lambda&1-\lambda\\1-\lambda&1+\lambda\end{pmatrix}.
\]
It is unitary, reciprocal (symmetric matrix), and exchange-symmetric.
It can be modeled by a balanced coherent hybrid, two lossless phase paths,
and the inverse hybrid. For classical two-mode phase-path realization, see
[the MIT interferometer notes](https://live.ocw.mit.edu/courses/6-974-fundamentals-of-photonics-quantum-electronics-spring-2006/98fcc94d2216c26db424e294c28d459a_mirror_inter_thn.pdf#page=14).
The family is specified at the measurement carrier; no wideband model or
unverified hardware linearity is assumed.

The old sealed evidence may contain **all** both-window complex original
inputs, calibrated complex output on the common mode, and (as a strong
upper bound on the permitted information) both individual port **powers**
for every calibrated equal-power input. The entire archive can be exact.
It does not contain phase-diverse coherent outputs, cross-port interference
at the detector, an input imbalance, or the edit results. The retained
memory is not artificially coarsened: these worlds persist even without
compression of the allowed data.

Independently lock the indexed question before scoring. Replace only named
window \(j\) by \(\rho z_j\) for \(0<\rho<1\), preserving timing, carrier,
its own phase and shape, and the other physical mode input. This changes a
regulated input amplitude on purpose. The transfer, output reference, gain,
and no-AGC storage/combining state must not change. Check those variables by
independent bench receipts rather than by the command's name or legacy
status bytes. The target is whether the original indexed replacement
causes port-1 power to **decrease** by strictly more than the locked
threshold. The edit is neither a joint rescaling nor a recomputation on
cached bytes. It defines physical intervention relevance, not which
register a host consulted or a unique causal source of the signal.

## Exact observational alias and disagreeing evidence

Let \(E=|z_1|^2+|z_2|^2\), \(\Delta=|z_1|^2-|z_2|^2\). Direct expansion gives
\[
P_1(z;\lambda)=\big|(U_\lambda z)_1\big|^2
=\frac{E}{2}+\frac{a\Delta}{2}-b\,\Im(z_1\bar z_2),
\qquad P_2=E-P_1.
\tag{1}
\]
Indeed the bright/dark coordinates before their final sum are
\(u=(z_1+z_2)/2\), \(v=(z_1-z_2)/2\); the interference term is
\(2\Re(\bar u\lambda v)\) and \(4\bar u v=\Delta+2i\Im(z_1\bar z_2)\).
If \(\Delta=0\), the entire two-port power law loses \(a\). Balanced
input phase diversity can calibrate \(b\): e.g. input \((1,-i)\) gives
\(P_1=1-b\). For \(|b|<1\) even the exact table only leaves the two
settings \(a=\pm r\), \(r=\sqrt{1-b^2}>0\).

Choose \(\lambda_\pm=(\pm3+4i)/5\). Exact old input \((1,1)\) gives
the same complete coherent output \((1,1)\) in both settings, not merely
the same power. The separate balanced calibration powers all agree by
(1). If only the \((1,-i)\) calibration and the original are actually
available, a blind counterfactual to the **distinct** unseen balanced
view \((1,i)\) already predicts exact held powers \((9/5,1/5)\) in both
worlds. Its coherent complex outputs need not agree; arbitrary phase-
diverse complex prediction is **not** covered by the impossibility claim.
Likewise, physically coherently remixed port intensities are not the
same read menu as separate port-intensity reports. Input/output IDs are
fixed: \(\lambda_-\ne-\lambda_+\) rules out obtaining the second world
by simply swapping a pair of port labels.

For any balanced original \(z=(1,e^{i\phi})\) (including either of the
above held examples), set the predeclared threshold
\(\tau_\phi=(1-\rho^2)/2+(1-\rho)b\sin\phi\)
and \(d_0=(1-\rho^2)/2\). Its exact signed power drops under the matched
edits of windows 1 and 2 are
\[
D_1=\tau_\phi+d_0 a,\qquad D_2=\tau_\phi-d_0 a.
\]
This follows directly from (1): the incoming power imbalance moves to
\(\pm(1-\rho^2)\) on opposite edits, while their phase term moves by
the same factor \(\rho\). Each \(\tau_\phi\) is fixed using the authorized
old calibration and the prospective replacement, not revealed held outcomes.
For \(\rho=1/2\), this gives:

| Original / numeric held view | Exact ordinary \(P_1\), either setting | Fixed threshold | Drops in \(+\) world | Drops in \(−\) world |
|---|---:|---:|---:|---:|
| \((1,1)\), whose *complex* outputs also agree | \(1\) | \(3/8\) | \(3/5,\ 3/20\) | \(3/20,\ 3/5\) |
| \((1,i)\), predicted before its power truth | \(9/5\) | \(31/40\) | \(1,\ 11/20\) | \(11/20,\ 1\) |

In either row the only decisive original window is W1 in the \(+\) world
and W2 in the \(−\) world, with strict distance \(9/40\) from the
threshold in each tested drop. Even a perfect decoder of the visible data
cannot give the indexed answer correctly in both settings. If a registered
edit instead preserves the input-power equality, all of its predicted
individual port powers agree across the calibrated worlds, and **this**
obstruction cannot hide its effect. A matched nuisance contract alone
does not enforce equality of the counterfactual input powers. In this
family, off-balance counterfactual output powers are identifiable from
the balanced archive precisely if \(r\Delta=0\). A specific binary
effect question additionally depends on whether its threshold actually
splits those two compatible values.

## The smallest added scalar in the declared calibration menu

Do not reveal a target edit to the inference path. On a separately locked
calibration input to the same stable transfer, keep \(E\) exactly certified
and vary a known signed imbalance \(\Delta\). The possible **single** port-1
power reports differ by \(r|\Delta|\), independently of the input relative
phase by (1). With absolute meter error at most \(\eta\) on this read,
uniformly deciding the world (and hence the indexed label) is possible
**iff** \(r|\Delta|>2\eta\). Sufficiency is interval separation; at equality
or below, a common midpoint report is valid in both settings. Opposite
port power or a pre-calibrated scaled unit gives the same condition in
its own physical units. If the menu caps \(|\Delta|\) at \(\beta E\)
and that cap is attainable, this is exactly the single-read feasibility
test \(r\beta E>2\eta\) for that menu. Arbitrary sequences restricted to
balanced scalar intensities have identical responses (or laws under
matched readout noise), hence cannot distinguish the worlds even
adaptively.

A rational **non-null** example is \((z_1,z_2)=(4/5,3/5)\) with
\(E=1\), \(\Delta=7/25\); this pilot is not either natural edit. Its
powers are \(73/125\) and \(52/125\), with gap \(21/125\) and critical
radius \(21/250\), where \(1/2\) is a common report. Co-phasing the
pilot nulls the \(b\) term and gives a useful direct engineering check,
although phase does not affect the inter-world separation when the
phase receipt and \(b\) calibration are known. If the physically legal
menu must keep equal powers, a different observable would suffice:
one signed real quadrature on the first output for the coherently
differential input \((1,-1)\) measures \(a\), while *its intensities*
are both 1 and useless. This is not a free second read or a stronger
power probe. Measurement of \(E\), gain stability, reference units,
and the assumed exact common-mode calibration are qualifications for
these sharp margins, not quantities secretly inferred from the held
edit.

## Boundaries relative to the existing work

The [anchored composed-evidence result](https://github.com/20171806011/EM-FloatFormer/commit/aab37f1373d15274bcc0ba578312725c2debb0c7)
holds the combiner fixed and loses a raw common phase after caching.
Here both raw original windows are identical across settings, and the
receiver transfer is physically different only along an incompletely
calibrated response. The [gain-confounded replacements](https://github.com/20171806011/EM-FloatFormer/commit/982092945404b31be69fa5c6e19afab42c4671e1)
lose causal meaning through a moved nuisance; our controlled edit
has fixed gain and a directly typed physical effect. The
[composed-calibration bridge](https://github.com/20171806011/EM-FloatFormer/commit/6642cf425c116d1e813c1c046d05ac2d0943b87e)
resolves an unknown phase/delay gauge to obtain the ordinary numeric
target, and the [lineage witness](https://github.com/20171806011/EM-FloatFormer/commit/be86bfd34eecd4a021c1b6ddd65332bfd6eed506)
breaks a physical source-identity symmetry. Neither proves that an
**already correctly predicted** balanced port power provides the
imbalance-sensitive transfer needed to locate evidence. The
[passive FIR power ambiguity](https://github.com/20171806011/EM-FloatFormer/commit/b3b08db408906c41da5aa76116d5051b0f5d7be7)
uses spectral-factor ambiguity across frequency. The
[Stage10 bench handoff](https://github.com/20171806011/EM-FloatFormer/commit/9bccc502a8d52e4a62cb0fc404989326049f6668)
is still a plan; this exact two-mode criterion neither qualifies its
physical receipts nor adds fields or a host score to the native test.

~~~sh
python verify.py | diff - exact-check.txt
lean --trust=0 -DwarningAsError=true BalancedBridge.lean | diff - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The exact rational replay multiplies the symmetric complex matrix directly
and checks coherent balance, both power outputs, ordinary held prediction,
strict indexed intervention margins, and separating/overlap readouts.
Lean 4.19 verifies ten names: complex rotation and two-port norm
identities on scaled integers, signed power difference showing imbalance
as the sole splitting coefficient, equal-power invisibility, interval
overlap including equality, and the exact integer-scaled witness.
The continuous calibrated physical interpretation, experimental receipt
validity and adaptive-law implication are written, not Lean proofs.
No physical acquisition, native changes, or measured model behavior.
