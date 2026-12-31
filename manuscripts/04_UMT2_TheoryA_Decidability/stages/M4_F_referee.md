# Specialist referee F — exact fixed rational rate

**Scope.** This is the second specialist review, not a full M4 pass or a review of the external source theorem. I used the local deterministic-encoder, worst-pair, expected total loss model (EMFA_U, lines 115–137). Line numbers below refer to the following UTF-8 snapshots:

| section | stage | SHA-256 |
|---|---|---|
| 3 | `M2_20_compiler.md` | `1f45e7fa2a7e9161b90c6bff0fd9f791895fb6c7ade3a3563185f1bf7ee512b8` |
| 4 | `M2_30_entropy.md` | `493d29e4eb11281a8c66ec3e94b5f6788a340c23cc9ed8d7f171fac90a1ac12c` |
| 5 | `M2_40_rigidity.md` | `def963df5d4268e3bc1fa14ed323d7b79b8362ed2c07a269e3fe2ac75c9e3437` |
| 6 | `M2_50_fixed.md` | `87b9ac7369c8abd12d80aba2d2c579d97a7f721bb77fcadfbfc377bc0ad0c09c` |

**Verdict.** I find the strengthened theorem correct in this model, including the effective modulus uniform in the moving target $r_t\in[r_0/2,r_0]$. No numerical or logical obstruction survived. Two details deserve explicit wording: when changing $r_t$, change the normalization of the entire table, not the normalized budget $1/4$; when passing to a deterministic mask, extend every previously inactive center by a fixed symbol before testing directions. The extra edit count is in **positions**, not scalar fields. I give the full coupling below. A further consequence of the proof is that **no finite block realizes rate $r_t$ exactly**, even if $v=1$ (section 7 below). Thus “attaining” in line 5 must mean equality of asymptotic rates, never finite block attainment.

## 1. Lines 1–26: scaling and completeness

Write $r=r_t$ throughout, using the original $r_0$ only in $h$, the allowed range of $r$, and the uniform constants. In the unscaled table the allowed average loss is $P_0-r$; divide every price by $4(P_0-r)$ to make the normalized budget $1/4$.

* **9–14.** From §3.3, $1<Z_s<2$, $d_s<1$, $\delta_\ell\le 1/(8q)$. With $y=2^{-h}$, $y<Z_b=2y/Z_s<2y<1$ and $0<p_0=(Z_b-y^2)/(1-y^2)<Z_b$. The tilted normalization is exactly $p_0+(1-p_0)y^2$ and its mean price is $d_b<2hy<1$. The inequalities use the **new** cost $2h$; the old lower bound $d_b\ge h/2$ is unusable here. A multiple of the reduced denominator changes neither relation.
* **15–20.** Since $l\ge1$, $k\ge5$ and $S_a=64q(2^l-1)$, $0<lk-2<r_a<lk<B$. In particular $B<C<2B$. Also $h-1<C_b<h$, so $r_f>lk+h-3>r_0$. The two logarithms cancel in $P_0=B+lk+h-1$ and $r_f=P_0-B-d_s-d_b$ is rational. The proof never needs to compare an irrational $C_s$ numerically.
* **22–25.** Even after padding the main choices, $\max(P_0,2qB+2h)\le4(P_0-r)$: the difference for the active upper bound is $(4-2q)B+4(lk-1)+2h-4r>0$. Each row has a zero active response because the specified main support has at least two members and the buffer admits a zero guess. For any correlated posterior, the active product choices minimize the two expected costs separately. Maximizing over questions commutes with capping by a constant because $z\mapsto\min(P_0,z+g_b)$ is nondecreasing and $g_b$ ignores the question. This is a Bayes calculation, not an assumption that a decoder chooses modes in advance. The input translations of §3.2 transport ordered questions, the buffer translation transports the guess, and the extra global action remains fixed. These permutations act transitively on individual inputs.
* **26.** Apply only the **unscaled counting argument** of §3.5, with the new tilt and $D_{\rm a}=B+d_s+d_b$. The old normalization by $4D_{\rm a}$ need not bound all prices here and is not used. At error fraction $\alpha$, take types rounding down *all* counts except one zero-price symbol. Add $\lceil n\epsilon\alpha/D_{\rm a}\rceil$ frozen sites before passing to the repetition limit. The active code exponent obtained as $\alpha\to0$ is at most
  \[
  \log(M_0N)-[4k+\log T+\log Z_s+d_s+\log(NZ_b)+d_b]=r_f.
  \]
  Write $r/r_f=a/b$. For an active block length $m$ costing at most $mD_{\rm a}$, use $a$ copies and $(b-a)m$ passive letters without record-dependent labels. The total is at most $bm(P_0-r)$ exactly; the log label rate is $a/b$ of the active rate. This works along the near-optimal active block sequence and does not require a single finite model or one finite code attaining the limiting rate.

**Compact integer size bound.** One can avoid building the buffer denominator merely to define $D_1$. Write $Z_s=P\,2^{-S_a}$ with $P=\prod_\ell(2^{a_\ell}+q-1)<2^{S_a+1}$. Then
\[
 p_0=\frac{2^{1+h+S_a}-P}{(2^{2h}-1)P}.
\]
Taking the displayed (possibly unreduced) denominator, or the reduced one, permits
$D_1=(4+l)k+16(B+1)+2h+S_a+1$, since $M_0N<2^{D_1}$. For a further multiplier $m$, add its bit length if needed. This bounds the modulus without representing $2^{2h}$; it does not make the output table small.

## 2. Lines 28–62: testing the nonlinear minimum

* **30–44.** Take $p_i(x)=\mathcal L(Y_i\mid X=x)$ under the uniform counting law on the feasible family, never conditioning on the coordinate $X_i$ alone. For a best buffer guess the probability $t$ of its zero-cost interval is $1-b_p/(2h)$. Separating this interval from its complement gives
  \[
   H(p)\le1+t\log(Np_0)+(1-t)\log(N(1-p_0)).
  \]
  Therefore $C_b-l_p\ge t\log(1/p_0)-1\ge tC_b-1$. Also $l_p\le C_b$ by support size and $l_p\le b_p$ by Gibbs for the optimizing translate. All these bounds allow ties.
* **45–52.** When $\theta=1$ the first branch inequality is Gibbs. In the second the slack before paying $H_0$ is $C-g+C_b-l_p\ge -B+(h-1)/2-1\ge H_0$. When $\theta=0$, $b_p-l_p$ is at least both $h/2-1$ and $C_b-l_p$. Averaging yields $h/4-1/2+(C_b-l_p)/2\ge C+H_0+J_p$. This proves the active-branch inequality for a passive type. The other branch has slack $3(C_b-l_p)/4\ge0$. No interpolated or smoothed minimum is substituted.
* **52–62.** For a main-word posterior $\lambda$, let $g$ be the main Bayes price at its current coordinate marginal, and $\beta=E_\lambda\theta_i$. Lift by the **same full kernel** $Y\mid X$ used above. Then $g_b(\sum_x\lambda_x p_i(x))\ge\sum_x\lambda_x b_{p_i(x)}$, since a minimum of linear functions is concave. Only now take the minimum of the two branch *lower bounds*. Their common part is $E_\lambda(l_p+J_p)+C+\beta(g-C)$; the smaller extra charge is $H_0\min(\beta,1-\beta)$. Each lift is supported on the feasible family, so its sum of actual Bayes costs is at most $n(P_0-r)$ by finite minimax. For any ensemble of such $\lambda$ averaging to the law of $X$, subtracting the common $l_p,C,J_p$ terms and collecting the correlation deficit gives
  \[
  n(P_0-r-C+\log(NZ_b))-H(Y\mid X)-\Gamma
   = H(X)-n\log M_0+ns-\Gamma.
  \]
  This is precisely (6.1). In particular, the hypothetical active decision for a single conditional law $p_i(x)$ is not asserted to be the action of the real decoder; it is just the deterministic statistic $\theta_i(x)$. The penalty survives randomization and joint dependence on the requested string.

## 3. Lines 64–82: the two-copy mask calculation

* **66–68, transport.** Conditional on the entire raw word $R$, $S_i(R)$ is fixed. For ordinary active tag steps the residual rows and columns after reserving half the independent mass off-diagonal are $p_j(1+p'_j)/2$ and $p'_j(1+p_j)/2$. Each is at most $5/32$, and the residual mass is $(1+\sum p_jp'_j)/2\ge1/2$. A residual diagonal atom can be exchanged against mass outside its row and column since their summed residual demands are strictly below this total. This gives an exact zero-diagonal completion. With mean-zero variance-one $f,g$, the loss from omitting the independent diagonal in $E(f-g)^2$ is at most $2\sum_jp_jp'_j(f_j^2+g_j^2)\le1$. Hence the coupled expectation is at least $(2-1)/2=1/2$, or correlation $\le3/4$. Negating one function gives absolute correlation $\le3/4$. Zero variance is trivial.
* **68, tensorization along histories.** Ordinary active signal steps have bound $1/3$ by the disjoint deviations calculation of §4.3. Exceptional and passive steps use conditional independence. For each copy expand the desired terminal function in martingale differences in its *own* history, still conditioning on $R$. Each difference has conditional mean zero given the joint past because each prescribed next marginal depends on its own past only. Unequal-time terms vanish and equal-time terms are bounded by the maximal conditional correlation and Cauchy–Schwarz. This argument controls functions depending on the full ordered signals **and tags**, even though the couplings chosen may depend on both pasts. Arbitrary off-diagonal tag matching without the reserve would not suffice.
* **70–72.** For the bit with smaller conditional probability $m_i$, the conditional disagreement is at least $2(1-3/4)m_i(1-m_i)\ge m_i/4$. At a realized pair, $\bar\theta_i$ equals $1/2$ on disagreement and an endpoint otherwise; its expected distance to $S_i$ is $m_i$. The replacement cost is thus at most $2B m_i$ since $|g-C|\le2B$. There is no independence assumption on $g$ here. The penalty pays that cost and leaves at least $p_i^{\rm diff}$ because $H_0/2-8B\ge1$.
* **72–82.** The shared raw word makes every differing pair of main letters eligible for the pair question. The lower bound on $g_i$ is $B[Z_i\ne Z'_i]+\frac12\sum_\ell a_\ell[A_{\ell i}\ne A'_{\ell i}]$; it remains valid when the two letters coincide. For active steps the signal and tag slacks in §4.2 add up to this charge in expectation plus $\log T-B+\log Z_s$ minus the two-sided average conditional entropies. Subtracting $C$ from the charge therefore leaves the slacks plus those entropies minus $\log T+lk$. At passive steps there is no charge, so the corresponding nonnegative entropy deficits remain. The conditional indicators $S_i(R)$ are the **same on both histories**, which makes this entropy chain calculation valid. The raw deficit is $4nk-H(R)$ and $\Gamma$ remains on the left of (6.1). Rearranging yields (6.2), with each term nonnegative, hence $s\ge0$ on every label.

## 4. Lines 84–115: the mask cannot encode a hidden description

* **86–92, positive density.** Put $a=E\sum_i S_i(R)$. The mask mismatch is at most $4ns$ by (6.2). All passive conditional entropy deficits and the raw deficit together are at most $ns$; even a completely deterministic active site contributes at most $lk+\log T$ additional deficit. Thus $n\log M_0-H(X)\le ns+(lk+\log T)a$. For the buffer, $\Gamma$ pays the conditional total correlation and one quarter of the deficits when $\theta=0$, so
  \[
    n\log N-H(Y\mid X)\le 4ns+\log N(a+4ns).
  \]
  Adding and using $H(X,Y)=\log|\mathcal B|$ gives $n(r+s)\le(5+4\log N)ns+(lk+\log T+\log N)a$. With $0\le s\le u^2\le u$ and $r\ge r_0/2$, this implies (6.3). If the target were zero, the argument would not force any active coordinates.
* **94–102, mode freezing.** For each active signal step the two history modes can differ only at an exceptional step. For their common conditional-on-raw mode law $p$, summing the correlation estimates for individual symbol indicators gives $\Pr(\text{differ}\mid R)\ge(1-\tfrac34)(1-\sum_jp_j^2)\ge(1-\max_j p_j)/4$. Choose the most frequent mode with fixed tie breaking. Summed changes to this raw-dependent center cost at most $4ns$. From (6.2) the sum of first-side divergences on ordinary active signals and **all** passive signals is at most $2ns$ (target the history noise law or uniform, respectively). Pinsker and Cauchy–Schwarz give TV sum $\le n\sqrt l\,u$ on those steps. Adding exceptional steps and center changes gives at most $n(\sqrt l+1+4)u$. The analogous tag bound is $2nu$ and the raw bound is $2nu$. Maximal couplings and a union bound yield expected main **position** distance $\le n(l+9)u$.
  
  A finite independent seed can implement the conditional true raw kernel given a uniform ideal raw word. Keep that seed and raw pair while coupling the true scalar kernels to the specified ideal laws sequentially. Each ideal marginal conditional on the joint previous steps depends only on the raw pair and seed, so the ideal coordinates have the required conditional product law. There is no substitution of an approximately uniform input *inside* an arbitrary center map. On active signals Gibbs gives $H(p)\le\log Z_\ell+a_\ell(\delta_\ell+\mathrm{TV}(p,N_\ell(c)))$. Tags, passive signals and raw coordinates are charged their full log sizes. Summing gives (101) with the conservative factor $S_a(l+5)$.
* **104–109, mixed sites.** Choose Latin lists independently for **all** uniform ideal raw slots and use independent kernel seeds. At each signal slot disjoint errors with probabilities $\delta_\ell$ for the $q$ roles, ignoring errors for passive roles, preserve every active marginal; passive signals are separate independent uniforms. Distinct tags are jointly sampled per position with uniform individual marginals. The one-role lift conditions on ideal data including the seed. In particular the true raw word in each lift is the one used to determine its mask. The Lipschitz loss for replacing weights and the minimum penalty is at most $4ns(2B+H_0)$. If no discrepancy occurs at a coordinate, the ideal probe is a question of the table on its exact posterior. Otherwise its lost height is at most $2B$; the expected number of such positions is at most $qn(l+9)u$.
  
  Move $r_a E\sum_i S_i$ from the entropy bound to the left; $-C+r_a=-B-d_s$. This gives precisely $E_0$. Conditional on the ideal raw and seed tuples, an all-active site has nonnegative expected $H_i-B-d_s$: a Latin center contributes zero after subtracting the noise mean, a non-Latin center contributes at least $a_\ell(1/q-2\delta_\ell)\ge a_\ell/(2q)$, which absorbs any negative $\epsilon\psi_i$. If every center is Latin, the flags are all one, so $\psi_i\ge0$ even on an invalid marker. An all-passive site contributes zero. A mixed site contributes at least $H_0/q-2B>1$ pointwise. Hence the mixed count is at most $nE_0u$ in expectation. The all-active estimate is conditional in expectation over noise, not a pointwise assertion about a noisy field.
* **111–115, deterministic set.** For the first two Latin roles the coordinate-pair operator has eigenvalues $(-1/(q-1))^j$ and independent seeds contribute zero on nonconstant seed components. The largest *upper* eigenvalue off constants is bounded by $(q-1)^{-2}$; the negative eigenvalue $-1/(q-1)$ is harmless. Applied to the centered mask function it gives disagreement at least $2(1-(q-1)^{-2})p_i(1-p_i)$. Disagreement implies a mixed site. Since $\min(p_i,1-p_i)\le2\Pr(\text{disagree})$, rounding yields one fixed $S$ with $E|S\triangle S(R)|\le2nE_0u$. At $u\le u_0$, (6.3) gives $a/n\ge r_0/(4D_1)$, and the rounding cost per site is at most $r_0/(8D_1)$. Thus $m=|S|\ge cn>0$. The set is fixed under the **one-role law**, not reselected for each future probe.

## 5. Lines 117–134: shorter-block extraction

**A fully specified lifting order for line 119.** This is the place most vulnerable to a hidden change of maps or a factor of $l$.

1. Fix the raw-dependent centers once. Extend them at every $S_i(R)=0$ by a fixed symbol (or any fixed function of $R$). Identify the ordered positions of $S$ with $[m]$. Let $V$ be the uniform raw word on those positions. Augment the kernel seed $\xi$ by an independent uniform filling of $S^c$. The full ideal raw word and $\xi$ determine $R$, hence define center functions of $(V,\text{augmented seed})$ on every field in $S$. This definition is independent of the test direction.
2. Choose **any** allowed joint raw law on $S$ with one-role uniform product marginals. Draw independent augmented seeds. Build the forced-mask ideal words with disjoint signal errors and distinct tags on $S$, uniform signals elsewhere and individually uniform tags everywhere. In each role conditional on its full raw data and seed the forced signal and tag laws are products.
3. For a single role couple its forced law back to the original ideal law. Preserve every unchanged position identically; where the masks differ, regenerate the entire signal vector under the old prescription, keeping tags. Conditional product structure makes this an exact kernel. It costs at most one unequal **main letter per changed position**, not one per signal. Then apply the original ideal-to-true conditional kernel, including its original seed and raw data. Apply these kernels separately to each role. The resulting posterior ensemble has the required true mean and the one-role expected position edit bound $n(l+9+2E_0)u$. It is not necessary that the old ideal law after this operation still have disjoint errors across roles. The probe comparison uses the *forced* words.
4. Discard the nonnegative penalty and $\Gamma$ in (6.1). Replacing $r_a a$ by $r_a m$ costs at most $2BnE_0u$ since $r_a<B$. Replacing the $\bar\theta$ weights by $1_S$ costs at most $2Bn(4s+2E_0u)$. The probe replacement loss on $S$ is at most $2Bqn(l+9+2E_0)u$. Thus a valid coefficient in front of $nu$ is
   \[
   1+S_a(l+5)+2BE_0+2B(4+2E_0)+2Bq(l+9+2E_0)
    =E_0-4H_0+(6B+4Bq)E_0\le E_2 .
   \]
   In particular the omission of a factor $l$ is correct for the positional comparison; it would not be correct for a scalar-row edit count.

**124–134.** Divide by $m\ge cn$. Since $H_i-B-d_s$ is exactly the bracket in (4.4), §5 applies to the fixed length-$m$ maps, with input error $(E_2/c)u$. Its defect bound is linear in this error; the constant $L_*$ obtained by setting the §4.4 parameter to one dominates the coefficient because the multiplier in §4.4 was at least one. For $0<s\le u_0^2$ use $u=\sqrt s$; for $s>u_0^2$ the term $1/u_0$ suffices. The limiting argument at zero is valid (and section 7 rules zero out for finite labels). Hence
\[
 |\mathcal B|\le (M_0N)^n\,2^{-n(r+((1-v)/L_F)^2)} .
\]
Any cover needs at least the full word count divided by this upper bound. The conclusion holds for *every* length and hence the rate infimum. Together with the exact-budget upper construction it proves the stated equivalence simultaneously for the family of normalizations. It does not say that a single table has several different yes rates.

## 6. Cross-check of inherited interfaces in §§3–5

I did not take the conclusion of P as a black box: the new buffer prevents doing so.

| Stage lines | Attempted failure and result |
|---|---|
| §3, 14–51 | Odd slopes are invertible modulo a power of two and distinct slopes agree in at most $q/2$ positions. Two different data cannot both match $q-1$ roles. Even a test without generators has a marker, hence $l\ge1$. A difference of two color terms can have size two, which is allowed in $K$. |
| §3, 55–75 | Padding must duplicate paid choices; an all-zero action would destroy the contact. On a $b$-letter uniform contact the question earns exactly $H$, and on an arbitrary marginal at most $H$. Raw/signal translations change only marker intercepts, and tag permutations preserve distinctness. |
| §3, 79–104 | The common signal tilt bounds hold by comparison with the full geometric tails. Only the cyclic **form** of the later buffer is inherited. No use of the old $h$, $d_b$, $H_*$ or denominator normalization is legitimate without substitution. |
| §3, 108–124 | The per-field excess $\Pr[A\ne C]+V(p_C)-V(p_A)$ is nonnegative by TV. At a pair, a nonzero center flag leaves excess at least $1-3/q-1/2>1/4$. At near-pure or near-uniform probe signals the conflicting-center margins are at least $1-4/q$ or $1/4-2/q$. A Latin marker missing its true affine match costs at least two mismatches, leaving excess $1/q$. These absorb $2\epsilon K$. At general posterior mass $u=b\min p$, the normalized extracted contact is within TV $1-u$ preserving conditional centers; $3S_a+32\epsilon K$ is below every height. No posterior factorization is needed. |
| §3, 128–136 | Transport notation $P_u=P_vP_w$ gives $P_u^\top P_v=P_w^\top$, and $b_w=P_wc_w$ cancels the signed color terms. A proper 3-coloring of nonloop cycle edges marks exactly fixed points. Error types relative to each raw word give distinct records. The corrected rule flooring all but one zero-cost count is necessary to maintain the buffer type exponent. |
| §4, 11–24 | Gibbs and the divergence estimates hold as stated; in F we replace (4.1) by (6.1) and do not transport the old uncapped rate bound. |
| §4, 28–50 | On ordinary signal steps the disagreement charge is exactly the average divergence correction. On exceptional steps independence gives a slack at least $a_\ell/8-k\ge1$. A concentrated exceptional tag gives at least $\log T/8-1/2-B\ge1$. The low-correlation reserve in F preserves the required off-diagonal charge. |
| §4, 54–92 | The conditional-history martingale argument and seed kernel are dimension-free. For pure or Latin empirical tuples one error raises $V$ by $1/q$ leaving the flag unchanged. Non-Latin empirical laws have $V\ge0$ before noise. A coupling with at most one error has expected TV change $\delta_\ell$. Only one-role marginals are used to pay later replacements. |
| §5, 7–22 | The spectral lower bound for the residual is $-\lambda^3$, giving $e_0\le 2q\eta$. In the rectangle argument the two projected edge differences are independent; alternating-sum failure costs $16e_0$ and paired approximation failures cost at most $128e_0$. With the two marginal truncations this gives $W_S W_T\le272e_0$. The random split then costs at most $1500e_0$ off the best coordinate. For $\eta<1/(10^5 q^2)$ the resulting prediction error is below the mass of any output symbol, so the predictor is surjective and a permutation. |
| §5, 26–46 | The all-Latin conditional estimate absorbs $\epsilon K$ and yields the collision bound. In descending weight repair a wrong-slot target is at most $w-1$ and a right-slot target at most $2w-1$. This controls the number moved by the current positive excess, whose multiplicative growth is at most $1+w$. The four single-column deficit tests bound the signed perturbation by $4\epsilon KlG P_+$ **before** repair; this is absorbed by $A P_+/q$. |
| §5, 50–58 | After repair the main differences cancel in expectation over errors. Moving the marker is detected with probability $1/2$ under independent masks. A non-affine permutation misses every affine candidate in at least two symbols, so pays on the no-error event. The fixed affine datum cannot be reselected under new probe directions. |
| §5, 62–89 | Complementing both comparison columns reverses the summed cross terms. The isolated matrix entries of each summand are $0,\pm1$; domination by the largest distinct binary weight forbids cancellation. Testing row signs and a fair bit vector gives at most $4m\nu$ nonzero rows. This controls actual permutation relations in the stated order. Literal inverse/prefix error is at most $16\lvert w\rvert\nu$. The fixed-point square controls false positives, and multiplying each of the three color matrices by the all-ones vector controls false negatives. |
| §5, 91–97 | The amplification of input error through (5.1), (5.3)–(5.6) is homogeneous linear, with dimension-free constants. Restriction to the deterministic subset loses the factor $1/c$ exactly once. |

## 7. Additional strict finite-block consequence

Suppose a finite feasible family had $s=0$. By (6.2), $\Gamma=0$ and $\theta_i(X)=S_i(R)$ almost surely for every $i$. There is positive expected active count: otherwise both entropy deficits in section 4 would be zero, contradicting $n(r+s)>0$. Vanishing conditional total correlation implies that for every $x$ of positive mass the conditional buffer law is a product of its marginals (the deficit is an average divergence to those products). Because the family has the uniform counting law, this same conditional law is uniform on a finite fiber. A product uniform on its support has each marginal uniform on its own support, by fixing any positive-probability values of the other factors.

For any buffer guess the Gibbs tilt is strictly positive on the full buffer and nonuniform, because $0<p_0<1$ and $2h>0$. Consequently every such conditional marginal has **strict** Gibbs inequality $l_p<b_p$. In the two-copy posterior at an active coordinate the two types are both active, so $\bar\theta_i=1$. The active branch lower bound in (6.1) is then strict by the strict Gibbs inequality; the passive branch exceeds that same common bound by at least $H_0>0$. Thus their minimum is strict there. Such coordinates occur with positive probability, so (6.1) is strict for the pair ensemble, making (6.2) strict as well. This contradicts $s=0$.

Therefore all finite feasible labels have $s>0$, and $n^{-1}\log K_n>r$ at every finite $n$. This does **not** yield a positive rate gap uniformly in $n$; it confirms why the upper proof requires an asymptotic sequence even for yes instances.

## 8. Reproducible finite adversarial checks

The following block was executed with `python -B -X utf8 -`, assertions enabled. It uses only exact integer and rational arithmetic. Results: 15 parameter envelopes (including very small and very large rational targets), 6 reduced cyclic tilts, 8,100 exact tag transports, 19,683 independently seeded Boolean masks and 1,984 single-error outcomes passed. The small $h$ tilts isolate the normalization identity, not the large-price inequalities; the $q=3$ grid isolates the mask eigenvalue bound, not the $q\ge32$ coloring lemma. These computations neither enumerate the enormous full tables nor certify the universal quantifiers by sampling.

```python
from fractions import Fraction as F
from itertools import product
from math import ceil
assert __debug__

# Full symbolic price envelopes for W empty, W={s}, W={s,ss}.
# No 2**h or 2**S_a is formed here.
npar=0
for q,l,K in [(32,1,7),(32,7,2048),(256,10,131073)]:
    k=q.bit_length()-1
    Sa=64*q*((1<<l)-1)
    B=100*(Sa+K+1)
    for r in [F(1,10**80),F(1,7),F(1),F(35,3),F(10**100)]:
        h=(1<<14)*q*B+ceil(4*r)
        D=(4+l)*k+16*(B+1)+2*h+Sa+1
        H=F(h,8)
        P=B+l*k+h-1
        assert h>4 and h+l*k-3>r and l*k-2>0 and B>l*k
        assert P<=2*q*B+2*h<=4*(P-r)
        assert H/2-8*B>=1 and H/q-2*B>1
        for cs in (l*k-1,l*k):
            C=B+cs
            cb=P-C
            assert C<=2*B and h-1<=cb<=h
            assert F(h,4)-F(1,2)>=C+H
            assert F(cb,2)-1+C-2*B>=H
            for g in (0,B,2*B):
                for theta,grid in [(1,(0,h)),(0,(h,2*h))]:
                    for b in grid:
                        lp=min(F(b),F(cb),F(b*cb,2*h)+1)
                        J=(1-theta)*(cb-lp)/4
                        rhs=lp+C+theta*(g-C)+J
                        assert g+b>=rhs+(1-theta)*H and P>=rhs+theta*H
        E0=1+Sa*(l+5)+4*(2*B+H)+2*B*q*(l+9)
        E2=E0*(1+8*B+4*B*q)
        u=min(1,r/(4*(5+4*D)),r/(16*D*E0))
        assert (r/2-(5+4*D)*u)/D-2*E0*u>=r/(8*D)>0
        assert 1+Sa*(l+5)+2*B*E0+2*B*(4+2*E0)+2*B*q*(l+9+2*E0)<=E2
        npar+=1
print('price envelopes:',npar)

# Reduced examples to check the new tilt and cyclic denominators.
for h in (4,5,6):
    z=F(3,2)
    y=F(1,1<<h)
    Z=2*y/z
    p=(Z-y*y)/(1-y*y)
    assert 0<p<Z and y<Z<2*y
    for mult in (1,3):
        N=p.denominator*mult
        L=p.numerator*mult
        costs=[0]*L+[2*h]*(N-L)
        total=sum(1<<(2*h-b) for b in costs)
        db=2*h*(1-p)*y*y/Z
        assert total*y*y==N*Z and F(2*h*(N-L),total)==db<1
        for r in (0,1,L,N-1):
            assert sum(1<<(2*h-b) for b in costs[r:]+costs[:r])==total
print('small cyclic tilts: 6')

# Tag reserve in units of 1/128, with marginals in units of 1/8.
I=range(6)
A=[v for v in product(range(3),repeat=6) if sum(v)==8]
for a,b in product(A,repeat=2):
    row=[t*(8+s) for t,s in zip(a,b)]
    col=[s*(8+t) for t,s in zip(a,b)]
    assert max(t+s for t,s in zip(row,col))<=40<64<=sum(row)==sum(col)
    mat=[[0]*6 for _ in I]
    for i,j in product(I,repeat=2):
        d=min(row[i],col[j])
        mat[i][j]+=d; row[i]-=d; col[j]-=d
    for i in I:
        while mat[i][i]:
            j,k=next((j,k) for j,k in product(I,repeat=2)
                     if i not in (j,k) and mat[j][k])
            d=min(mat[i][i],mat[j][k])
            mat[i][i]-=d; mat[j][k]-=d
            mat[i][k]+=d; mat[j][i]+=d
    for i,j in product(I,repeat=2):
        if i!=j: mat[i][j]+=a[i]*b[j]
    assert all(sum(mat[i])==16*a[i] and sum(mat[j][i] for j in I)==16*b[i]
               and mat[i][i]==0 for i in I)
print('tag transports:',len(A)**2)

# The eigenspace bound alone holds for q=3: all Boolean masks on
# a 3x3 raw grid with a fresh independent fair seed bit in each role.
grid=list(product(range(3),repeat=2))
edges=[(i,j) for i,x in enumerate(grid) for j,y in enumerate(grid)
       if x[0]!=y[0] and x[1]!=y[1]]
nmask=0
for f in product(range(3),repeat=9):
    p=F(sum(f),18)
    # f[x]/2 is the success probability after averaging the seed.
    diff=F(sum(f[i]*(2-f[j]) for i,j in edges),2*len(edges))
    assert diff>=F(3,2)*p*(1-p) and min(p,1-p)<=2*diff
    nmask+=1
print('seeded masks:',nmask)

# q=32: every one-error outcome at a pure or Latin center.
q=32
def vf(t):
    counts=[t.count(i) for i in range(q)]
    d=F(sum(abs(c-1) for c in counts),2*q)
    return min(1-F(max(counts),q),d-F(1,q)),min(1,max(0,2-4*d))
tested=0
for a in [[0]*q,list(range(q))]:
    v,f=vf(a)
    for i,b in product(range(q),repeat=2):
        if b!=a[i]:
            t=a[:]; t[i]=b
            assert vf(t)==(v+F(1,q),f)
            tested+=1
print('prototype errors:',tested)
```
