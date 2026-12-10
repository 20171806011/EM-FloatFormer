# Q7: an extra live reference separates replay rate from physical change after one-bit quantization

**Exact result.** With two noisy signs, a stream that is entirely fresh and unchanged can have the **same full observed law** as a stream with 40% old-bit copies and 60% fresh reads even though its physical state has changed every time. One additional, independently calibrated late sign outside the copy path can recover the four population proportions (“copy/live” × “same/changed”). The needed statistic is not solely old-to-new agreement: it includes **the simultaneous candidate-to-reference sign product**. Counterintuitively, in this model a *perfect* late candidate loses one direction of the mixture, even when the outside reference is perfect too. This is a population result for a fixed binary state, receiver and noise model, not a way to authenticate one individual report or certify a real receiver from its file identity.

## 1. Model and what a pair of reported signs cannot say

One episode has a settled old physical state $S_0\in\{-1,1\}$, and the possibly different state $S_1=dS_0$ at the specified later epoch, with $d=1$ for unchanged and $d=-1$ for changed. This is a single observable binary quantity, e.g. the sign of a calibrated baseband pilot, not equality of the entire channel. The flag $H=1$ means **candidate reports the literal old retained quantized sign**, and $H=0$ means a genuine new measurement at the later trigger. Actual state can have changed even when the candidate copies. The latent classes are $p_{\mathrm{CS}},p_{\mathrm{CD}},p_{\mathrm{LS}},p_{\mathrm{LD}}$ in that order. No restriction makes state change independent of whether the candidate is live.

Retain $X=S_0E_0$. The pending candidate and once-per-audit extra reference are
$$
Y=\begin{cases}X&H=1,\\ S_1E_1&H=0,\end{cases}\qquad Z=S_1E_Z.
$$
The matched witness **always actually reads the current state**, even on copy episodes. It is not part of the copied record, does not infer truth from either reported sign, and is charged as an extra physical channel/read. State draw $S_0$ is fair and independent of $(H,d)$; the signed errors are mutually independent and independent of the state/lineage choices, with known calibrated reliabilities
$$
a=E[E_0],\quad b=E[E_1],\quad z=E[E_Z],\qquad a,b,z\in[0,1].
$$
A reliability $r$ means a flip probability $(1-r)/2$; $b$ is a property of the **live** candidate path, not measured after mixing copied and fresh values. Independence is a physical operating assumption, not inferred from each error rate or from two distinct filenames. The copy alternative does not include delayed noisy reenactment, arbitrary digital modification to stored input, or a logical answer instead of an actual sensor read.

For any of the four classes the law is invariant under simultaneously flipping the available reported signs. With only $(X,Y)$ the full data law is therefore described by $u=E[XY]$. If $c=P(H=1)$ and $D_L=E[d\,1_{H=0}]$, then $u=c+abD_L$ with $|D_L|\le 1-c$. Let $k=ab$. For $k<1$, whenever the reported law is feasible, the **exact** compatible interval for copy rate is
$$
c\in \left[\max\left(0,\frac{u-k}{1-k}\right),
           \min\left(1,\frac{u+k}{1+k}\right)\right].
$$
For $k=1$, the interval is $[0,(u+1)/2]$. At $k=0$ one has $c=u$, still with no conclusion about state change. Each endpoint and any point in the interval is attained: choose $D_L=(u-c)/k$ for $k>0$ and live weights $(1-c\pm D_L)/2$, then split the copy weight between the two possible actual states arbitrarily. If $k=0$, use any allowed $D_L$.

For $a=b=1/2$, the worlds $(0,0,1,0)$ and $(0,2/5,0,3/5)$ have $u=1/4$. Both give probability $5/16$ to each agreeing sign pair and $3/16$ to each disagreeing pair. Yet in the former world the physical state never changes and nothing is copied; in the latter the state always changes and 40% of candidates are copies. No classifier, downstream processor or larger set of such pair-only episodes can break that equality of full laws in the declared model.

For individual episodes: $X\ne Y$ rules out **only the literal-copy mechanism as specified**. On a fresh unchanged episode, agreement probability is $(1+ab)/2$; on a fresh changed episode it is $(1-ab)/2$. For nondegenerate detector errors both equality and inequality are compatible with both physical possibilities. Even with the third sign, if all three flip probabilities are strictly between zero and one, every triple occurs under both live state classes. The result never labels all individual equal reports as stale or changed reports as drift.

## 2. The extra receipt and its exact boundary

The needed signed products are computed **per matched episode**, then averaged across independent parents; products of separate aggregate means are not substitutes. Let
$$
u=E[XY],\quad v=E[XZ],\quad t=E[YZ],\quad
D=E[d],\quad D_C=E[d\,1_{H=1}].
$$

| Mechanism | Sharp expected $XY$ | $XZ$ | $YZ$ |
|---|---:|---:|---:|
| Copy, $d$ either sign | $1$ | $azd$ | $azd$ |
| Live, $d$ either sign | $abd$ | $azd$ | $bz$ |

The last column aligns both late signs against the same state in the live class, so the physical state cancels there. In the copy class it compares an old sign against a late witness instead. In general
$$
u=c+ab(D-D_C),\qquad v=azD,\qquad t=azD_C+bz(1-c).
$$
The $3\times3$ linear part has determinant $a^2 z^2(1-b^2)$. In the admitted $[0,1]$ reliability domain all four proportions are identifiable from the three moments **iff** $a>0$, $z>0$, and $b<1$. In particular, define
$$
D=\frac{v}{az},\quad
c=\frac{u-b^2+(b/z)(t-v)}{1-b^2},\quad
D_C=\frac{t-bz+bzc}{az}.
$$
The four proportions are $(c+D_C,c-D_C,1-c+D-D_C,1-c-D+D_C)/2$. Total physical-change fraction $(1-D)/2$, copy fraction $c$ and their intersection are different numbers. Identification is under the known calibration law; observed moments outside its admissible mixture simplex are grounds for model/sampling checks, not negative-rate physics. Even when $a=0$, the copy formula can still identify $c$ if $z>0,b<1$, but it cannot identify all four classes.

**Why the full-likelihood boundary follows.** Under the fair old sign the exact eight-cell law is
$$
P(X=x,Y=y,Z=w)=\tfrac18(1+uxy+vxw+tyw).
$$
It follows either by averaging the two hidden old signs in each physical regime (directly checked in Lean) or simultaneous sign symmetry: the odd coefficients, including the cubic moment, vanish. Hence equal moments here give equality of the *full* law, not just equality of a convenient covariance summary. Product-moment inversion only needs the noise model; non-identifiability here is established in the explicitly fair old-sign family. In another model with extra state metadata or a known sign bias, do not drop actual extra information.

**You need the late pairing.** At $a=b=z=1/2$, compare $(1/4,1/4,1/4,1/4)$ to $(13/32,5/32,3/32,11/32)$. Both have the same complete $(X,Y)$ and $(X,Z)$ laws: $u=1/2,v=0$. Their late product has means $t=1/8$ and $11/64$. Learning more old-to-candidate and old-to-witness marginal summaries separately cannot distinguish those worlds. You must retain matched late observations, or obtain some other independent information on the missing direction.

**Why a perfect live candidate can lose a direction.** If $b=1$, fixed $D$ leaves just one independent linear combination of copy frequency and its association with state, $c-aD_C$. The change $(c,D_C)\mapsto(c+a\epsilon,D_C+\epsilon)$ leaves $u,v,t$ unchanged. Physically, with no private live-candidate errors left, the late candidate/witness differences cannot supply a separate error-based contrast that disambiguates how many agreeing reports arose from replay rather than a true new read. This does not make the perfect sensor worse at reading a truly current state. It makes this particular unknown-mixture diagnosis ambiguous. For $a=1/2,b=z=1$ compare these realizable trials:

| Population | Copy same | Copy changed | Live same | Live changed |
|---|---:|---:|---:|---:|
| A | 8/32 | 8/32 | 8/32 | 8/32 |
| B | 11/32 | 7/32 | 5/32 | 9/32 |

They use the same fair old state, real later flips under the declared mixture, the same independent 25% old sign error, perfect true live Y, and perfect, always live Z. All eight $(X,Y,Z)$ probabilities coincide: both have $(u,v,t)=(1/2,0,1/2)$. The **total changed fraction** stays one half; the **copy fraction** moves from 1/2 to 9/16 and its distribution across state-change cases shifts. The explicit full-support mixtures and full observed law (including any structural zero) are in [EXACT.json](EXACT.json). When $az=0$, an even simpler ambiguity moves probability between copy+same and copy+changed leaving every cell unchanged. If one imposed the additional assumption that copying is independent of change, the specific null direction above is no longer freely available; then $D_C=cD$ and $u=c+ab(1-c)D$ can identify $c$ when $1-abD\ne0$ and $D$ was independently identified.

## 3. What breaks it, and what a real test must do

- **Carried receiver error:** If new acquisition really happens but its sign error is always $E_1=E_0$ under a stable state, it gives $Y=X$. Its full $(X,Y,Z)$ law equals literal copy+same when the witness is the same independent true later path; both candidate and cache can have exactly the advertised marginal error rates. Distinct ADC read receipts or marginal calibration errors don't imply independent receiver errors. This is a different mechanism from fresh independent noise.
- **Copied witness:** If $Z$ is also replayed from the old physical epoch when $H=1$, moving copy mass between same and changed leaves the full data identical, even with perfect nominal witness accuracy. A deterministic replay of a saved digitizer output is not an independent read. See [protocol](PROTOCOL.md) for keeping the physical state and the sample/delivery path separate.
- **Weak calibration or limited data:** With truly known $a,b,z$, perturbing $(u,v,t)$ changes $c$ by $(\Delta u+(b/z)(\Delta t-\Delta v))/(1-b^2)$. Thus being just below the perfect-candidate boundary can still be poorly conditioned. Finite interval code combines separate calibration uncertainty with pilot-sample errors; conservative boxes may be broad even on a clean simulated run. No sample count, calibration quality or state/noise generalization guarantee has been inferred for the field.

Earlier [Q7 freshness-phase cycling](https://github.com/20171806011/EM-FloatFormer/commit/88e7d1a5bb2f8a7a10e4df0b528cdeb1ea856765) designs a deterministic live-vs-stale *analog* test; [the change witness](https://github.com/20171806011/EM-FloatFormer/commit/9c631d62044b2679c2e9008ff33500ec11b73caa) analyzes Gaussian innovation versus carried error; [crossed calibration](https://github.com/20171806011/EM-FloatFormer/commit/8f455e39c61f8f66f43d7286b9580978230f4d64) recovers that residual covariance with switched references. [Q7 archive provenance](https://github.com/20171806011/EM-FloatFormer/commit/91769b208d3d0fba92f522429f42026084eb221e) distinguishes physical support from time/frequency recalculation. [M8 staleness](https://github.com/20171806011/EM-FloatFormer/commit/249a929fab1d94d383e7375335c57481d22fc294) and [lineage lifetime](https://github.com/20171806011/EM-FloatFormer/commit/3ef5400b12d721094364edd146a003c9f1619509) ask when a cached fact is usable, not how a known one-bit mixture decomposes. This test requires one **genuine always-live matched sign** for the audit, not multiple active re-reads of the candidate. It distinguishes joint proportions under genuine private noise, not deadlines, age, or voltage interference. No rig and no real RF trace were used here. [The CTTC release](https://zenodo.org/records/4895133) documents one point-to-point receiver, not a separate late digitizer. [The DICHASUS calibration documentation](https://dichasus.github.io/datasets/data/dichasus-cf1x-part2/) supplies matched receiver CSI and externally observed robot positions, not controlled stable/changed phase-bit labels with qualified private bit errors. They cannot be substituted for this four-cell benchmark without extra receipts.

[PROTOCOL.md](PROTOCOL.md) describes an executable acquisition/holdout/sham design and a standard-library analyzer. [BENCH_SYNTHETIC.jsonl](BENCH_SYNTHETIC.jsonl) is explicitly marked synthetic: it demonstrates the blind/sealed-stage computations, not measured hardware effects. It uses 16,384 synthetic calibration episodes and 16,384 synthetic evaluation episodes. Independent exact arithmetic checked **5,376 complete mixture inversions** and **975 attainable pair-only interval examples**, including endpoint reliabilities and full-law aliases.

Reproduce:
```sh
python3 -B exact.py | cmp - EXACT.json
sh replay.sh | cmp - BENCH_SYNTHETIC.jsonl
python3 -B guard_check.py | cmp - GUARDS.txt
sh replay_lean.sh | cmp - LEAN_CHECK.txt
sha256sum -c SHA256SUMS
```

Lean 4.36.0 and pinned mathlib compile and independently kernel-replay **20 declarations**, including full sign-law expansion, moment sufficiency, inversion, sharp pair-only bound, all-cell ambiguity including at perfect reliability, and nondegenerate live support. Six synthetic guard mutations reject a bad commitment, leaked label, wrongly timed or reused witness, the perfect-candidate boundary, or a false copy label. [LEAN_CHECK.txt](LEAN_CHECK.txt) records standard axioms only. Finite-sample concentration under declared independent episodes, instrumentation, digital lineage verification, and the proposed calibration design are not formalized by that file.
