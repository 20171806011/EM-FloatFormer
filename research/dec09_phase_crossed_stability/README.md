# A frozen phase bank transfers to a late complementary target only under a crossed-support audit

The [exact sealed phase-bank result](https://github.com/20171806011/EM-FloatFormer/commit/f009ac536a5d4c558cab7d6204bc99ef8a4644a3) concerns complete QPSK support and exact recovery at minimum width. It does not by itself certify transfer from a near-perfect validation score on real, correlated recordings. Here the same input-switch proof gives an auditable stability theorem at **any** width, and a full-support counterexample at the original \(3m\)-bit width. Under independent endpoints and balanced occupied codes, the two phase families even have identical posterior pair-dispersion laws. With correlated endpoints, validation can approach perfection while optimum late-target joint accuracy approaches zero, despite uniform code occupancy, uniform marginals and positive mass on every input pair.

## 1. Interface and actual crossing test

The two endpoint records are \(X,Y\), including any locally available attributes. They give calibrated wrapped phase vectors \(x(X),y(Y)\in\mathbb T^m\), in a common known reference frame. The deterministic frozen bank is
\[
     C(X,Y)=F(X)\oplus G(Y)\ \in \{0,1\}^k,
\]
where \(\oplus\) is XOR of one-bit signed slots. The decoder after the cut sees **only** \(C\), plus the named task. No raw coordinates, source IDs, tags or noise seeds reach it unless charged inside \(C\). One known task is \(S=x+y\), the late task is \(B=x-y\). For error tolerances use the maximum of the circular geodesic distances on all m components. A joint failure means at least one component exceeds tolerance; it is not the average per-component failure. The same argument works for any translation-invariant, sign-symmetric metric on the torus, including chordal metrics.

Let \(P\) be the actual deployment pair law and \(p_c=P(C=c)\). First draw \(c\) with probability \(p_c\), **not uniformly over occupied words**. Then, independently from \(P(\cdot\mid C=c)\), draw two pairs \((X,Y),(X',Y')\). Equivalently, draw the first independent witness pair under \(P\), then draw an independent second pair matched on its whole word. Call this paired law \(L\); let \(Q\) be the distribution of either crossed pair \((X,Y')\), \((X',Y)\). The crossed pairs need not have the \(P\) distribution. XOR and the wrapped phase identities give
\[
 C(X,Y')=C(X',Y),\qquad
 S(X,Y')-S(X',Y)=B(X,Y)-B(X',Y') .
\]
These use neither approximate plan coordinates nor independence between \(X\) and \(Y\). Code equality is exact at the frozen binary interface.

Let \(h\) be the fixed known-task decoder and let \(e_{12},e_{21}\) be its two error distances on the crossed pairs. Since both are compared with the same \(h\) output, translation invariance and the triangle inequality give \(d(B,B')\le e_{12}+e_{21}\). For each positive-probability \(c\), a representative \(b_c\) drawn randomly from \(B\mid C=c\) has expected conditional risk equal to the two-draw dispersion; hence some **deterministic** representative is no worse for the chosen objective. It can differ between metrics or tolerances. This proves
\[
\begin{aligned}
 \inf_g P[d(B,g(C))>2t]
 &\le L[d(B,B')>2t] \\
 &\le L[\max(e_{12},e_{21})>t]
 \ \le 2 Q[d(S,h(C))>t],\\
\inf_g \mathbb E_P d(B,g(C))^2
 &\le \mathbb E_L d(B,B')^2
 \le 4\mathbb E_Q d(S,h(C))^2.
\end{aligned}
\]
The last line uses \((e_{12}+e_{21})^2\le2e_{12}^2+2e_{21}^2\), and both crossings have the same marginal. No late-host computational capability is inferred from the existence of \(g\). The \(2Q\) coefficient can be attained for failure (Section 3).

If truth coordinates themselves can differ from the calibrated labels by at most \(j_X,j_Y\), the guarantee against labeled \(S\) transfers to true \(B\) at tolerance \(2t+j_X+j_Y\) by another triangle inequality. If only a fraction \(\nu\) of deployment cases exceed these calibration bounds, add \(\nu\) to the late failure bound, not an independence assumption. Local jitter and local code faults can instead be included in \(X,Y\) with the true phases used directly, provided crossings still have a physical coordinate interpretation. A common epoch error is not independent local jitter.

## 2. When the ordinary validation score suffices

Suppose \(P=P_X\otimes P_Y\). Let \(M\) be the *unnormalized* independent two-pair measure restricted to equal original code words. Swapping the two Y endpoints is a measure-preserving involution for \(M\): the endpoint product measure is invariant, and equality of original codes is equivalent to equality of crossed codes. Write \(T\) for this swap and \(d\) for its crossed word. On the matched event, \(L\) and \(T_*L\) have densities \(1/p_c\) and \(1/p_d\) relative to \(M\), while \(M\) has mass \(\sum_c p_c^2\). Thus:

* The conditional two-draw distance distributions of \(S\) and \(B\), averaged with weights proportional to \(p_c^2\), are exactly equal even when occupied words are imbalanced. This is an equality of the pooled distributions, not a per-code equality.
* With uniformly occupied words, \(L=T_*L\) itself. Then \(Q=P\), and the exact dispersion equality holds under actual deployment weighting \(p_c\).
* More generally let \(\tau=\|L-T_*L\|_{\rm TV}\), with TV defined as supremum absolute probability difference. If \(M_{c,d}\) is the mass of the ordered original/crossed words under \(M\), then
\[
 \tau=\tfrac12\sum_{c,d}M_{c,d}|1/p_c-1/p_d|
 \le 1-\frac{\sum_c p_c^2}{p_{\max}}.
\]
  This follows since both normalized densities are at least \(1/p_{\max}\), so their overlap is at least the subtracted term. Zero masses never appear on a supported transition. Equality of the laws follows even with unequal occupancies if every legal transition joins words with equal occupancy. In particular if \(K\) words are occupied and \(p_{\max}\le(1+\gamma)/K\), then \(\tau\le\gamma/(1+\gamma)\) without a lower occupancy assumption. The deployment tail bound sharpens to
\[
       \inf_g P[d(B,g(C))>2t]\le 2P[d(S,h(C))>t]+\tau.
\]
  Indeed \(L[d(B,B')>2t]=(T_*L)[d(S,S')>2t]\), and under \(L\) the latter event is bounded by the union of the two ordinary known-task errors.

For complex unit phasors coordinatewise, use mean coordinate squared chord distance and allow the late predictor to output any complex vector, including magnitudes below one. Its optimum is the posterior mean; its optimal mean square error is half the expected conditional pair squared chord distance, since the pair is conditionally independent. Hence the two optimal risks are **exactly equal** if product support has balanced codes, and differ by at most \(2\tau\) in the normalized mean square metric (per-coordinate squared chord distance is at most 4). This equality is not asserted for outputs constrained to the unit circle or for restricted late computation. For such outputs the representative theorem still applies. Independent but unbalanced inputs can give different squared losses, as the exact replay shows.

An additional explicit coverage certificate is useful when every occupied class is adequately sampled. With \(a,b\) the mass functions of \(F(X),G(Y)\) under the product law, \(p_z=\sum_v a(v)b(z\oplus v)\), and
\[
 \frac{dQ}{dP}(X,Y)=
 \sum_{z:p_z>0}\frac{b(z\oplus F(X))\,a(z\oplus G(Y))}{p_z}.
\]
Fix the displayed crossed endpoints; for every \(z\), the two unshown independent endpoints must have the corresponding local codes, and matching is reweighted by \(1/p_z\). The numerator summed over \(z\) is \(p_{C(X,Y)}\). Thus the density is between \(p_{C(X,Y)}/p_{\max}\) and \(p_{C(X,Y)}/p_{\min}\), where the minimum is over positive masses. This gives a multiplicative tail bound \(2(p_{\max}/p_{\min}) P[d(S,h(C))>t]\) at tolerance \(2t\), and the analogous factor \(4(p_{\max}/p_{\min})\) for metric-square risk. Use this or the additive certificate rather than treating balance as proof of independence.

If deployment instead mixes a fraction \(\eta\) of arbitrary cases into an independently justified product-clean law with balance defect \(\tau_{\rm clean}\), applying the clean transfer and counting each contaminated late case as a failure gives \(2P[d(S,h(C))>t]+(1-\eta)\tau_{\rm clean}+\eta\). This requires a clean fraction identifiable by the design or a justified upper bound on contamination. It is not valid merely because the one observed score is high.

## 3. Full-support, perfectly balanced counterexample at \(3m\) bits

In one mode use \(\mathbb Z_4\) (one tick is \(\pi/2\)) and keep exactly these three separated bits:
\[
  c_0=\mathbf 1_{y\in\{1,2\}},\quad
  c_1=\mathbf 1_{x\in\{1,2\}},\quad
  c_2=(x\bmod2)\oplus(y\bmod2).
\]
Serialize \(c=c_0+2c_1+4c_2\). The product law \(P_{\rm ind}\) gives mass \(1/16\) to every pair. Define \(P_{\rm corr}\) by the following rule: when \(c<4\), give mass \(1/8\) only to the state with \(S=0\) and zero to its other state; when \(c\ge4\), give each of its two states \(1/16\). The exact table is:

| code | cells \((x,y)\) under product law | known-task decoder |
|---:|---|---:|
| 0 | (0,0), (3,3) | 0 |
| 1 | (0,2), (3,1) | 0 |
| 2 | (1,3), (2,0) | 0 |
| 3 | (1,1), (2,2) | 0 |
| 4 | (0,3), (3,0) | 3 |
| 5 | (0,1), (3,2) | 1 |
| 6 | (1,0), (2,3) | 1 |
| 7 | (1,2), (2,1) | 3 |

Both endpoint marginals and the eight-word distribution are uniform in both laws. At \(c<4\) the two product states have the same \(B\) but different \(S\); at \(c\ge4\) the two states share \(S\) but have antipodal \(B\). Thus \(B\mid C\) is *identical* between regimes; product per-family MAP success is \(3/4\), while correlated \(S\) is **exact** and the correlated late target still fails \(1/4\). Under this correlated law the controlled crossing has old-task error \(1/8\), exactly the crossed mass of points never seen in ordinary validation; the two-direction union is \(1/4\). This saturates both inequalities there.

Concatenate independent modes **within each regime**, then mix entire recordings:
\(P_\eta=(1-\eta)P_{\rm corr}^{\otimes m}+\eta P_{\rm ind}^{\otimes m}\) with \(0<\eta\le1\). This law has full \(16^m\)-pair support and exactly uniform occupancy of every \(3m\)-bit word. Since \(B\mid C\) is unchanged and factorizes, its exact minimum joint failure is \(1-(3/4)^m\). The displayed \(S\) decoder remains MAP: in a product code cell the \(S\) values on the ambiguous modes are uniformly split, and the correlated mass goes to one of these maxima. Therefore its exact joint failure is \(\eta[1-(3/4)^m]\). The joint late failure can approach one with arbitrarily small ordinary old-task failure. For sufficiently small nonzero tolerances the antipodal targets still cannot be covered by one output; this is not a tie at an infinitesimal boundary. For example, take old tolerance \(t<\pi/4\) and late tolerance \(2t<\pi/2\) under wrapped max-distance; then the same exact-error optima hold, since all ambiguities per word are antipodal on some component.

## 4. How to use this with recordings

1. Freeze the phase normalization, epoch matching, bit functions, known-target decoder and held-out family **before** auditing. Test this result only on an interface whose actual implementation factorizes. Resampling only the displayed words, or a bank with an early joint learned feature, does not implement these crossings.
2. Predeclare the population \(P\) by held-out sessions or independently sampled parent labels. Preserve gauge, units, source/epoch lineage, and admissible pair semantics. For an independently randomized acquisition design, estimate \(p_{\max},p_{\min}\) only over a prespecified occupied code support, with finite-sample uncertainty; a one-off empirical near-uniform histogram is not a proof. Otherwise use the direct crossing test: starting with independent witness pairs sampled according to the true deployment word masses, produce both coordinate-swapped pairs with independent, resettable coherent references, and evaluate the fixed decoder against their separately calibrated **known-task** phases.
3. Record **both** the ordinary \(P\) score and the crossed \(Q\) score, plus both-direction union failure and unsupported mass. On a correlated archive, synthetically re-pairing raw endpoint records is only admissible when the physical target is defined and its truth can be checked. Count unsupported crossed events in the conservative union failure upper bound; do not silently discard them, resample until good, or impute a truth. Report genuinely new compatible pairs separately from arithmetic replay. Within-license synthetic pairs test this mathematical fixture, not a new RF result.
4. If crossing draws are independent outer trials, the predeclared crossed union indicator admits ordinary one-sided binomial confidence bounds on the associated population failure. Pairs repeatedly made from the same records are not independent trials; split by independent sessions or use an applicable grouped analysis. Rare code classes can limit whether direct sampling is practicable. A successful audit certifies that the tested representation **contains** enough information under the stated loss. To certify a specific late host, separately implement and blind-test its readout; a valid representation may still be computationally inaccessible.

## 5. Reproduction and scope

Run:
```sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true PhaseStability.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

The integer checker enumerates all 39,711 choices of three distinct nonconstant normalized sign-separable slots of two one-mode QPSK records, including 2,827 banks balanced on their occupied words. It does 635,376 exact density-ratio checks and verifies matched/crossed dispersion, TV and old/late errors. It verifies the full-support counterexample directly up to three modes, and an independent 32-tick synthetic case with independent \(\pm1\)-tick local jitter and a \(1/16\) signed-lane fault. There the optimum known-phase failure at tolerance 2 ticks and late-phase failure at 4 ticks are both \(1/16\). No host or hardware run was done.

Lean 4.19.0 checks 16 declarations, including the arbitrary vector XOR crossing equivalence, crossed wrapped-phase difference, independent integer product-weight invariance, tolerance inequality and one-mode counterexample counts (marginals, occupancy, unchanged late conditional mass, MAP counts and crossed failure). The general probability identities, torus metric interpretation, arbitrary-m product law and confidence/sampling design are written arguments, not an end-to-end formalized probability development. The axioms output contains only standard Lean axioms and no placeholders.
