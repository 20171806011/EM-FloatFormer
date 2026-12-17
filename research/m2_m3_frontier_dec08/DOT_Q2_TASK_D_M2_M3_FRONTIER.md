<!-- Dot2API Archival Provenance -->
- **Task**: Q2 / Task D — Q2 (Task D): M2 临界射线 κ=1 指数 3/5↔2/3 精确闭合 与 M3 一般有限位重编码器信息论下界
- **Dot2API Task ID**: `task_f343b7442532587261e99a357a850b3b`
- **Subagent Engine**: ChatGPT Dot (`astral-6.2`, `reasoning_effort=ultra`)
- **Target Branch**: `research/dec08-dot-task-d-m2-m3-frontier`
- **Base Commit**: `9d08ff19961789367523affd08db7d6b885d714f`
- **Completed At (UTC)**: `2026-12-08T21:36:35.582793Z`

---

# Q2 审稿结论（新结果，两条线不能混淆）
- **M2：把 3/5 下界推广到了一个真正依赖消息的动作类。** 每个消息可选自己的正/反向仿射动作，或满足统一导数界和重数界的单调动作；3/5 下界保持。若平均逆斜率平方比 1 多一个固定正量，则该受限类的指数反而**恰为 1**。一般可测动作的结论仍未知：平动作的真实编码格会让原 Fourier 导数估计失效，但这不否定任意协议的 3/5 下界。固定 a=t 的 [3/5,2/3] 未闭合。
- **M3：如果要求只服务零点附近这一扇连续问题窗，旧 5/12 宽度不是信息论极限。** 在动作有上限 A、半宽足够宽（ρ≥32768 rA/σ）时，任意可测编码的最优消息数恰为 Θ(max(r⁻¹,ρ/r²))；对 N~r^(−11/6)，最大半宽为 Θ(ε^(1/12))，即便允许原模型所有 a∈[0,1]。本下界在较窄窗内还有两题版本；估算可用不含观测的编码兑现。**同一编码还得同时回答远题 1 和中间窗时，不能占用这里的结论。** 
- 主审阅读了两份固定提交并独立复跑全部 Python 校验。另用 Lean 4.19 内核核对四条离散骨架（窗口排除阈值、保证留存质量、共同有效集、整数同分母化后的剪切恒等式）；它们不是连续测度/Fourier 定理的端到端形式化。只文字回传，未改仓库。

# Q2 | One-read affine critical noise and curved query windows

Pinned public inputs: [P4](https://github.com/20171806011/EM-FloatFormer/blob/9d08ff19961789367523affd08db7d6b885d714f/research/m2_action_resolution/DOT_ASTRAL62_ULTRA_P4_KAPPA_BAND.md), [P1](https://github.com/20171806011/EM-FloatFormer/blob/8f06b01487ac38363ecce9be8a152829d96f2b15/research/m3_query_windows/DOT_ASTRAL62_ULTRA_P1_WINDOW_LOWER.md); [Fourier Eq. (8)](https://github.com/20171806011/EM-FloatFormer/blob/885645a099e7cd806c4ecad82e83618ed1a2e664/research/m2_m3_sharp_closure/M2_SHARP.md); [wide-cloud argument](https://github.com/20171806011/EM-FloatFormer/blob/ff28dde18c3ac8bcd97bd5a3a90e76f164cdf337/research/dec02_m3_math/CRITICAL_CLOUD.md), [maximal-bin selection](https://github.com/20171806011/EM-FloatFormer/blob/a0bc89a0aa88005b08dbe67992fd2c699f0efc3f/research/m3_grid_frontier/THEORY.md). Written results, no full Lean formalization. No external push. Throughout N is the number of messages, B_bits=ceil(log2 N), not the old Gaussian guard parameter.

## I. Critical affine M2: message-dependent regular actions, and failure of the method on flat schedules

Source (S,V,Z) as in P4, bounded density and bounded support, Z independent uniform on [0,1]. Uniform t on [0,1] is only a test distribution against the per-query Bayes risk guarantee. T=Z−tS, Y=V−a_m(t)S+rG and E MSE≤r² at every t. Seeds are independent of source, t and noise; freeze all before the density argument, average afterwards. N messages, unrestricted measurable coding/reading. Suppose a_m maps [0,1] to [0,1], is C², and uniformly in m,seed,r, |a'_m|≥l>0. Suppose for almost every (ωv,ωz) each level of a_m(t)ωv+tωz has at most J regular preimages uniformly in m,seed,r. Affine increasing/decreasing schedules of nonvanishing slope qualify; the zero-frequency exceptions form a null set.

**Claim 1.** All such protocols require N≥c(l,J) r^(−6/5) [log(1/r)]^(−3/10). This strictly extends the 3/5 coefficient converse to a message-dependent regular class, but does not improve the fixed a=t numeric interval [3/5,2/3]. Moreover let δ=E[c²]−1, c=1/a'_M(t). If δ≥δ₀>0 uniformly then N≥c(δ₀,l,J) r⁻². A direct stored quantization of S,Z ignoring the read gives O(r⁻²) for a prescribed admissible schedule (or any nonempty schedule class containing that schedule independently of its message assignment). In particular a prescribed affine slope |k| bounded away from both zero and one has exact first coefficient 1, whereas critical unit slopes have the open interval. A sufficient source/message-independent condition for matching upper and lower, for all protocols in a class, is E_t c_m²≥1+δ₀ for every message. The sharper averaged bound is a lower bound for every protocol satisfying it; no such average is automatically assumed after changing encoders.

*Derivation.* D=(M,all shared/frozen seeds,t,Y); W=V−aS, Q=Z−tS−cW, L=E[G|D,Q] and η=E[c²L²]. T=Q+cY−crG. Since each action is monotone and lies in [0,1], E_t|a'_m|≤1, thus E_t c²≥1 by convexity on positive numbers; M is independent of t. The exact conditional-variance decomposition of Bayes risk is
r²(Ec²−η)+E Var(Q−crL|D).
Budget implies E Var(Q−crL|D)≤r²(η−δ), η≥δ. Applying the L² triangle inequality to conditional residuals gives mmse(Q|D)≤4r²η. Genying S,V,t,seeds,G reconstructs D given M; a quantizer for Q then yields N reconstructions for Z (add tS+cW message by message). Uniform scalar quantization distortion ≥1/(12N²), hence η≥1/(48N²r²).

For unnormalized message density w_m(q,y;t) use the shear from Eq. (8) with c=1/a'. In frequencies (ζ,ξ) transform at fixed t to (ωv,ωz)=(ξ−cζ,ζ), determinant one. ωs=−a_m(t)ωv−tωz, with derivative at fixed (ωv,ωz) equal to −a'_m ξ. The derivative Fourier factor ξ² exp(−r²ξ²) is bounded by C|(d/dt)ωs|/(lr). Coarea with regular multiplicity ≤J, and Plancherel summed over the disjoint encoder cells, prove Σ∫|∂_y w_m|²≤C J/(lr). The c depends on t but no derivative of c enters after the fixed-t shear. Consequently for any strip |Q−E[Q|D]|≤w, |Y|≤K₀ (fixed support enlargement), E[|L|; strip]≤C sqrt(N r w), since L w_m=−r∂_y w_m and strip volume O(Nw).

Assume N≤r⁻² (otherwise immediate), so η≥r²/48. Bound |c|≤1/l. Set X=cL, truncate |X| at A=C_l sqrt(log(1/r)). Jensen's inequality and the Gaussian exponential moments, e.g. E exp(l²X²/4)≤sqrt 2, imply the weighted squared-mass tail o(r²) when C_l is large. The |Y|>K₀ contribution is o(r²) by bounded fourth moments and the Gaussian tail beyond the bounded mean support. Set w=4rA: off the Q-strip the truncated E X² contribution is ≤A²·4r²η/w²=η/4. Inside, X²≤A|X|≤A|L|/l. Thus η≤C_l,J A^(3/2) sqrt(Nr²); combine with η≥1/(48N²r²). This is the asserted exponent. If δ≥δ₀>0 choose a sufficiently large constant A depending on δ₀,l, replacing o(r²) by ≤δ₀/8; get η≤C_(δ₀,l,J) sqrt(Nr²), and conclude N≳r⁻². Without a δ gain, the two scalar inequalities alone cannot improve the 3/5 coefficient: ignoring logarithms, they are simultaneously tight as abstract scalar inequalities at N=r^(−6/5), η of order r^(2/5). This is NOT an example of an achieving physical encoder.

**Where the uniform L² derivative lemma actually fails.** At the legal flat action a=0, allow ANY bounded oracle gain c(t), retain Q=Z−tS−c(t)V. Independent uniform S,V on [0,L₀], Z on [0,1], k=2πj/L₀, r=1/k. One message cell of an actual binary code is {cos(kV)≥0}. The integral of e^(−ikv) on that cell, normalized by L₀, is exactly 1/π. Thus on |ωv−k|≤d and |ζ|≤d the modulus of the cell Fourier transform at (−tζ,ωv,ζ) has a fixed positive lower bound by the finite first moments and product structure, uniformly in t and j for small fixed d>0. On this box ξ=ωv+c(t)ζ=k+O(1), ξ² exp(−r²ξ²)≳r⁻². Its area is constant. Plancherel gives ∫dt dqdy |∂_y w_1|²≳r⁻², contradicting any general O(r⁻¹) extension of Eq. (8). It is a counterexample to the analytic estimate, NOT to an unrestricted 3/5 converse or a valid low-risk protocol. Even at fixed a=t there is no new upper/lower exponent closing [3/5,2/3].

## II. Curved M3: sharp wide-window-only result with no restriction on the encoder

S,V in [0,ln2], Z in [0,1], joint density ≤K (including the model's uniform product prior), F=s+exp(s), T_t=Z−tF(S), Y=V−a(M,t)S+σG. r=√ε, σ=√r; geometry works also for independent r and 0<σ≤1. For [−ρ,ρ] (or just [0,ρ]) take 0≤ρ≤1. The archived model clips to t∈[0,1], so the clipped zero window is [0,ρ]. Action range [0,A], 0≤A≤1. Signed actions in a bounded interval also work with its diameter in place of A and a bounded shear range.

**Claim 2 (continuum exclusion).** If ρ≥C r A/σ, then the optimal window-only alphabet is Θ(max{1/r,ρ/r²}), constants dependent on source density bound and fixed geometry, independent of r,ρ,A. Radius zero and A=0 included using direct identical-action reasoning. Thus if a generic budget N has N≥C/r and Nr²≫rA/σ (and Nr²≤1), its maximal stand-alone radius is Θ(Nr²), with saturation at radius one. In particular an alphabet of order r^(−11/6) yields radius Θ(r^(1/6))=Θ(ε^(1/12)). If N=r^(−11/6) times a polylog factor, retain that same factor in Nr² when giving non-exponent orders. This applies to **every** original physical a∈[0,1], hence in particular to A=O(σ/H); H asymptotic to (σ sqrt(log(1/r)))^(1/3) tends to zero. The old r/H=Θ(ε^(5/12)log^(−1/6)) obstruction applies to the frozen eight-field architecture conditional on small local actions, not to all measurable codes on the near-window-only problem. For simultaneous windows around 0,σ,1 the direct window-only upper code and sharp radius do not apply. No matching arbitrary-codec middle regime for that separate triple-window problem is shown.

*Easy upper bound.* Store Z with bin width r/2 and F(S) with width r/(2ρ) and ignore Y. O((1/r)(1+ρ/r)) messages suffice even pointwise with no noise. If ρ=0 store Z alone.

*Continuum lower bound, without a distant query.* Test with t uniform in [0,ρ]. Condition on all independent seeds. Conditional RMS over fresh Gaussian noise is good when ≤32r. The total bad (seed,state,t) mass is ≤1/1024. For a state x and its message m push the uniform query law through a_m/A to μ_m on [0,1]; divide only if A>0. Keep a primary t when its own conditional RMS is good, and at EVERY dyadic ancestor J of a_m(t)/A, μ_m(J)≥|J|/16 and the mass of bad queries mapped into J is ≤μ_m(J)/4. Use a consistent half-open partition, including endpoint 1 in the last bin. The maximal failing dyadic intervals for the first condition are disjoint and their total μ_m mass is ≤1/16. The maximal failing intervals for the second condition are disjoint for each x and their mass is ≤4 times the bad-query mass at x. Thus total removed mass is ≤1/16+5/1024. Fubini fixes t₀ at which retained joint (seed,state) mass exceeds 0.9. Positive mass, not uniform conditional success at every state, is all we need.

Fix a seed and message. Bin W₀=v−a_m(t₀)s in rows of width σ; since A≤1 the number is O(1/σ). For two retained states in the same row put x=|s₁−s₂|>0. Choose the dyadic ancestor of width h=2^(−j) with h≤min(1,σ/(Ax))<2h (at value 1 use h=1). In that ancestor the queries good at both states have normalized t-mass at least h/32, hence include two physical t values separated by ≥ρ h/64. No ordering relation between time and action is needed. For every such query the physical mean difference is ≤σ+A h x≤2σ. Two Gaussian laws at this distance have overlap at least α=2Φ(−1); multiplying pointwise sum-of-squares bound by minimum density shows risk₁+risk₂≥α(target₁−target₂)²/2. Thus each target difference has magnitude ≤120r. Subtract at the two queries, and use F'≥2, to obtain ρ h x≤7680r, hence ρ min(x,σ/A)≤15360r. Therefore ρ≥32768 r A/σ forces x≤15360r/ρ, including the case x=0. Also t₀ good with means at distance ≤σ, so |Δz|≤120r+ρ·3x=O(r). The (s,W₀,z) shear has unit determinant; each retained row has volume at most Cσ(r/ρ)r. Summing rows, taking source density bound, summing messages and integrating seeds prove N≥cρ/r². In the A=0 case all actions coincide: take h=1 and apply the same pair argument. Separately condition on s,v,seeds,G at t=0; N possible message-dependent reconstructions cover good z by N intervals of length O(r). The bounded joint density and unconditional Markov give N≳1/r, even without independence. The lower bound is Bayes with a fixed bounded density; hence it also constrains minimax-state codecs on the full box. The direct upper is already uniform in states.

*Two-query bound at every width, no continuum assumptions.* Let fixed queries 0,ρ have action separation at most D (can be much smaller than A). Then N≳max(1/r, ρ/[r²(1+D/σ)]). To see this, in each fixed seed/message use variables (s,w=v−a₀s,z); for the two test decoders use fresh noises G₀,G₁. Each decoder's marginal risk bound is unchanged; simultaneous |errors|≤4r has probability at least 7/8 by a union bound. Drop the cell-membership restriction when upper-bounding good probability. At fixed w,G₀,y₁, the possible z lie in a length-8r interval, and for each such z the possible s form an interval of length ≤4r/ρ (F'≥2). The y₁-density envelope over all s∈[0,ln2] is a translated Gaussian envelope over centers of total length ≤D ln2, with integral 1+D ln2/(sqrt(2π)σ). Integrate G₀,w (bounded range), sum m and average seeds. In particular D=O(σ) gives exact stand-alone Θ(max(1/r,ρ/r²)) at every radius, independent of which common [0,1] offset is used. This proof alone does NOT give that matching order for A=σ/H, because then D/σ can diverge as 1/H.

*Smaller-window construction (not claimed optimal).* Assume the action cap A>0; ρ≤c rA/σ and [−ρ,ρ]. Set b=r/(8σ) and a_mid=A/2; partition s into bins of width h=min(1,sqrt(r/(8ρ))) with left endpoint s_i, d_i=F'(s_i), k_i=F(s_i)−d_i s_i. Send i and Q=Z−bV+b a_mid S at precision r/4. Use a=a_mid+t d_i/b which stays in [0,A] when ρ≤bA/6. Output Qhat+bY−t k_i. Its error is quantization error plus bσG+t(F(S)−d_iS−k_i), with Taylor remainder bounded by h² since F''≤2. Thus RMS<r, deterministically in the source. Since b=√r/8 is bounded in the original M3 scaling, N≲r⁻¹(1+sqrt(ρ/r)). In particular a transition in one fixed code does not preclude doing better than direct quantization below the wide-window exclusion threshold.

*Unbounded 'any finite action' is not an invariant condition.* Constants here apply to a fixed prescribed physical bound; for [0,A] with a constant A>1 the shear row count gets a factor O(1+A) and the same exponents apply at sufficiently small r. If one may choose arbitrarily large finite A=A(r) at each resolution, that is a different problem: send only Z quantized at width r/2, read with a=A and estimate S=clip((ln2/2−Y)/A,[0,ln2]). RMS(S error)≤sqrt((ln2)²/4+σ²)/A, uniformly in states. Thus A≥6ρ sqrt((ln2)²/4+σ²)/r gives window RMS≤r, using Θ(1/r) messages; the z-only fundamental lower bound still applies. This is outside the sensor's original [0,1] action domain.

## Reproduction and limitations

Run python3 audit.py; deterministic checks include exact rational target and normalized dyadic guard identities and common-good selection, scalar exponent balance and Fourier shear identity, and two Gaussian/square-wave numerical sanity checks. They test finite reductions and do not certify continuum probability, coarea, supremum over measurable policies, or the full asymptotic theorems. No spend, remote edit or formal proof claimed.

## audit.py
```python
"""Finite sanity checks only. Python 3 stdlib, no data downloads."""
from fractions import Fraction as F
from math import log, pi, cos, sin, exp, sqrt, ceil, erf
from random import Random
import json
rng=Random(20261208)
# Exact Fourier shear, including sign reversal and nonconstant linear derivative.
ns=0
for deriv in [F(i,6) for i in range(-10,11) if i]:
 for xi in [F(i,3) for i in range(-6,7)]:
  for zeta in [F(i,5) for i in range(-7,8)]:
   c=1/deriv; wv=xi-c*zeta; wz=zeta
   assert deriv*wv+wz==deriv*xi
   ns+=1
# Exact critical scalar boundary, with r=x^-5.
for x in range(2,65):
 r=F(1,x**5); N=x**6; eta=F(1,x*x)
 assert eta*N*N*r*r==1 and eta*eta==N*r*r
# For each test the schedule is constant on n equal half-open *time intervals*.
# Thus normalized mass is count/n; exact span includes width of an interval.
n=256; depth=8; denom=2**depth
maxtests=0; pairs=0
for trial in range(90):
 actions=[rng.randrange(denom) if trial%3 else (j*137)%denom for j in range(n)]
 if trial%3==1: actions=[(a//8)*8 for a in actions]
 # Several state bad sets, intentionally with action/time correlation.
 bads=[{j for j in range(n) if (actions[j]+17*j+q*11+trial)%31<q%5} for q in range(8)]
 groups={}
 for j,ai in enumerate(actions):
  for d in range(depth+1):
   key=(d,ai>>(depth-d)); groups.setdefault(key,set()).add(j)
 def path(j):
  return [(d,actions[j]>>(depth-d)) for d in range(depth+1)]
 retained=[]
 for bad in bads:
  sparse={key for key,g in groups.items() if 16*len(g)*(2**key[0])<n}
  fail={key for key,g in groups.items() if 4*len(g&bad)>len(g)}
  lost1={j for j in range(n) if sparse.intersection(path(j))}
  lost2={j for j in range(n) if fail.intersection(path(j))}
  assert 16*len(lost1)<=n and len(lost2)<=4*len(bad)
  retained.append(set(range(n))-bad-lost1-lost2)
  maxtests+=1
 for _ in range(80):
  i,j=rng.sample(range(len(bads)),2)
  together=retained[i]&retained[j]
  if not together: continue
  k=rng.choice(sorted(together)); d=rng.randrange(depth+1)
  parent=groups[path(k)[d]]; good=parent-bads[i]-bads[j]
  assert 32*len(good)*(2**d)>=n
  assert max(good)+1-min(good)>=len(good)
  assert max(actions[t] for t in parent)-min(actions[t] for t in parent)<denom//(2**d)
  pairs+=1
# Square-wave V Fourier coefficient, normalized over each period; midpoint integral.
L=log(2); k=2*pi*17/L; r=1/k
pts=65536
coeff=sum(cos(2*pi*(i+.5)/pts) for i in range(pts) if cos(2*pi*(i+.5)/pts)>=0)/pts
assert abs(coeff-1/pi)<1e-8
q=(2*(1-(1+erf(1/sqrt(2)))/2))
assert sqrt(4096/q)<120 and 32768>2*15360
# Curved tangent predictor and uniformly bounded action on symmetric interval.
case=0
for e in (8,12,16,24,32):
 r=2**-e; sigma=sqrt(r); b=r/(8*sigma)
 for A in (.1,.5,1):
  rho=b*A/6; h=min(1,sqrt(r/(8*rho)))
  for _ in range(1000):
   s,v,z=L*rng.random(),L*rng.random(),rng.random()
   s0=int(s/h)*h; t=(2*rng.random()-1)*rho
   d=1+exp(s0); ki=s0+exp(s0)-d*s0; a0=A/2; a=a0+t*d/b
   assert 0<=a<=A
   Q=z-b*v+b*a0*s
   Qhat=round(Q/(r/4))*(r/4)
   noiseless_err=Qhat+b*(v-a*s)-t*ki - (z-t*(s+exp(s)))
   assert abs(noiseless_err-(Qhat-Q+t*(s+exp(s)-d*s-ki)))<2e-15
   assert noiseless_err**2+(b*sigma)**2<r**2
   case+=1
print(json.dumps(dict(exact_shear_cases=ns,exact_scalar_balances=63,maximal_deletion_checks=maxtests,common_good_dyadic_pairs=pairs,gaussian_overlap=q,overlap_constant=sqrt(4096/q),binary_cell_fourier=coeff,curved_symmetric_predictor=case),indent=2))
```
实跑：
```json
{
  "exact_shear_cases": 3900,
  "exact_scalar_balances": 63,
  "maximal_deletion_checks": 720,
  "common_good_dyadic_pairs": 7200,
  "gaussian_overlap": 0.31731050786291415,
  "overlap_constant": 113.6155425993328,
  "binary_cell_fourier": 0.3183098863057005,
  "curved_symmetric_predictor": 15000
}
```
## WindowCore.lean 与真实输出
```lean
import Std
namespace WindowCore
theorem width_exclusion (rho x s a r k : Nat) (ha : 0 < a)
    (hwide : k*r*a < rho*s)
    (hpair : rho * min (a*x) s ≤ k*r*a) :
    rho*x ≤ k*r := by
  have hsmall : a*x < s := by
    by_cases h : a*x < s
    · exact h
    · rw [Nat.min_eq_right (by omega)] at hpair
      omega
  rw [Nat.min_eq_left (Nat.le_of_lt hsmall)] at hpair
  have hh : (rho*x)*a ≤ (k*r)*a := by
    calc
      (rho*x)*a = rho*(a*x) := by ac_rfl
      _ ≤ (k*r)*a := hpair
  by_cases h : rho*x ≤ k*r
  · exact h
  · have hlt : k*r < rho*x := by omega
    have hm := Nat.mul_lt_mul_of_pos_right hlt ha
    omega

theorem retained_mass (d fail bad : Nat)
    (hf : 16*fail ≤ d) (hb : 1024*bad ≤ d) :
    10*(fail+5*bad) ≤ d := by omega

theorem paired_mass (n b1 b2 : Nat)
    (h1 : 4*b1 ≤ n) (h2 : 4*b2 ≤ n) :
    n ≤ 2*(n-b1-b2) := by omega

theorem shear_determinant (a c d wi wz xi : Int)
    (hx : xi = wi+c*wz) (hc : a*c = d) :
    -a*wi-d*wz = -a*xi := by
  have h : (-a) * (c*wz) = -(d*wz) := by
    rw [Int.neg_mul, ← Int.mul_assoc, hc]
  rw [hx, Int.mul_add, h]
  omega
#print axioms width_exclusion
#print axioms retained_mass
#print axioms paired_mass
#print axioms shear_determinant
end WindowCore
```
```text
lean --trust=0 -DwarningAsError=true WindowCore.lean
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
'WindowCore.width_exclusion' depends on axioms: [propext, Quot.sound]
'WindowCore.retained_mass' depends on axioms: [propext, Quot.sound]
'WindowCore.paired_mass' depends on axioms: [propext, Quot.sound]
'WindowCore.shear_determinant' depends on axioms: [propext, Quot.sound]
```
