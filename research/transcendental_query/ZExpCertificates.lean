import RationalFiber
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
namespace ExpCertificates
open TranscendentalFiber
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
noncomputable section

def eSum (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, 1/(i.factorial:ℚ)
def tail (n : ℕ) : ℚ := (n+1:ℚ)/((n.factorial:ℚ)*n)

theorem exp_interval (n : ℕ) (hn : 0<n) :
    (eSum n:ℝ)≤Real.exp 1 ∧ Real.exp 1≤((eSum n+tail n:ℚ):ℝ) := by
  have hl:=Real.sum_le_exp_of_nonneg (show (0:ℝ)≤1 by norm_num) n
  have hu:=Real.exp_bound' (show (0:ℝ)≤1 by norm_num) (show (1:ℝ)≤1 by norm_num) hn
  constructor
  · simpa [eSum] using hl
  · simpa [eSum,tail] using hu

theorem interval_residual (n : ℕ) (hn : 0<n) (p q : ℤ) (hq : 0≤q) (M : ℚ)
    (hl : -(1/(2*M))≤(q:ℚ)*(eSum n-2)-p)
    (hu : (q:ℚ)*(eSum n+tail n-2)-p≤1/(2*M)) :
    |(q:ℝ)*(Real.exp 1-2)-p|≤((1/(2*M):ℚ):ℝ) := by
  have hh:=exp_interval n hn
  have hqr : (0:ℝ)≤q := by exact_mod_cast hq
  have hlR : -((1/(2*M):ℚ):ℝ)≤(q:ℝ)*((eSum n:ℝ)-2)-p := by exact_mod_cast hl
  have huR : (q:ℝ)*(((eSum n+tail n:ℚ):ℝ)-2)-p≤((1/(2*M):ℚ):ℝ) := by exact_mod_cast hu
  rw [abs_le]
  constructor <;> nlinarith

theorem query_range : Real.exp 1-2 ∈ Set.Icc (0:ℝ) 1 := by
  constructor <;> linarith [Real.exp_one_gt_d9,Real.exp_one_lt_d9]

/-- Exact certificate at r=2^-32, uniform over every numerator and 1<=n<=M. -/
theorem exp_gap_32 (a b : ℤ) (hb : 0<b) (hbM : (b:ℝ)≤512) :
    1/(2*(8544:ℝ))≤|(a:ℝ)-(Real.exp 1-2)*b| := by
  have he:=interval_residual 11 (by norm_num) 6137 8544 (by norm_num) 512
    (by norm_num [eSum,tail,Finset.sum_range_succ,Nat.factorial])
    (by norm_num [eSum,tail,Finset.sum_range_succ,Nat.factorial])
  apply certified_gap (Real.exp 1-2) 512 6137 8544 (1001) (-719) a b
    (by norm_num) (by norm_num) (by norm_num) _ hb hbM
  norm_num at he ⊢
  exact he

theorem scale_conditions_32 (H Δ : ℝ) (hH : (1:ℝ)/65536≤H)
    (hΔ : Δ≤(1:ℝ)/34359738368) :
    4*((1:ℝ)/512)≤H*512 ∧ 2*Δ<H/(2*8544) := by
  constructor <;> nlinarith

/-- Exact certificate at r=2^-64, uniform over every numerator and 1<=n<=M. -/
theorem exp_gap_64 (a b : ℤ) (hb : 0<b) (hbM : (b:ℝ)≤131072) :
    1/(2*(398959:ℝ))≤|(a:ℝ)-(Real.exp 1-2)*b| := by
  have he:=interval_residual 15 (by norm_num) 286565 398959 (by norm_num) 131072
    (by norm_num [eSum,tail,Finset.sum_range_succ,Nat.factorial])
    (by norm_num [eSum,tail,Finset.sum_range_succ,Nat.factorial])
  apply certified_gap (Real.exp 1-2) 131072 286565 398959 (190435) (-136786) a b
    (by norm_num) (by norm_num) (by norm_num) _ hb hbM
  norm_num at he ⊢
  exact he

theorem scale_conditions_64 (H Δ : ℝ) (hH : (1:ℝ)/4294967296≤H)
    (hΔ : Δ≤(1:ℝ)/147573952589676412928) :
    4*((1:ℝ)/131072)≤H*131072 ∧ 2*Δ<H/(2*398959) := by
  constructor <;> nlinarith

/-- Exact certificate at r=2^-128, uniform over every numerator and 1<=n<=M. -/
theorem exp_gap_128 (a b : ℤ) (hb : 0<b) (hbM : (b:ℝ)≤8589934592) :
    1/(2*(196677847971:ℝ))≤|(a:ℝ)-(Real.exp 1-2)*b| := by
  have he:=interval_residual 23 (by norm_num) 141270124258 196677847971 (by norm_num) 8589934592
    (by norm_num [eSum,tail,Finset.sum_range_succ,Nat.factorial])
    (by norm_num [eSum,tail,Finset.sum_range_succ,Nat.factorial])
  apply certified_gap (Real.exp 1-2) 8589934592 141270124258 196677847971 (-10622799089) (7630163553) a b
    (by norm_num) (by norm_num) (by norm_num) _ hb hbM
  norm_num at he ⊢
  exact he

theorem scale_conditions_128 (H Δ : ℝ) (hH : (1:ℝ)/18446744073709551616≤H)
    (hΔ : Δ≤(1:ℝ)/2722258935367507707706996859454145691648) :
    4*((1:ℝ)/8589934592)≤H*8589934592 ∧ 2*Δ<H/(2*196677847971) := by
  constructor <;> nlinarith

/-- Exact certificate at r=2^-256, uniform over every numerator and 1<=n<=M. -/
theorem exp_gap_256 (a b : ℤ) (hb : 0<b) (hbM : (b:ℝ)≤36893488147419103232) :
    1/(2*(122501544009741683039:ℝ))≤|(a:ℝ)-(Real.exp 1-2)*b| := by
  have he:=interval_residual 35 (by norm_num) 87990633020373456003 122501544009741683039 (by norm_num) 36893488147419103232
    (by norm_num [eSum,tail,Finset.sum_range_succ,Nat.factorial])
    (by norm_num [eSum,tail,Finset.sum_range_succ,Nat.factorial])
  apply certified_gap (Real.exp 1-2) 36893488147419103232 87990633020373456003 122501544009741683039 (-60195061159370501504) (43237018593756699167) a b
    (by norm_num) (by norm_num) (by norm_num) _ hb hbM
  norm_num at he ⊢
  exact he

theorem scale_conditions_256 (H Δ : ℝ) (hH : (1:ℝ)/340282366920938463463374607431768211456≤H)
    (hΔ : Δ≤(1:ℝ)/926336713898529563388567880069503262826159877325124512315660672063305037119488) :
    4*((1:ℝ)/36893488147419103232)≤H*36893488147419103232 ∧ 2*Δ<H/(2*122501544009741683039) := by
  constructor <;> nlinarith

/-- Actual continuous-source fiber at this precision, with no oracle gap premise. -/
theorem actual_fiber_32 (s s' z z' H Δ θz θf : ℝ) (K D : ℤ)
    (hs : s ∈ Set.Icc (0:ℝ) (Real.log 2))
    (hs' : s' ∈ Set.Icc (0:ℝ) (Real.log 2)) (hss : s≤s')
    (ha : s'-s≤(1:ℝ)/512)
    (hΔ : 0<Δ) (hΔu : Δ≤(1:ℝ)/34359738368)
    (hH : (1:ℝ)/65536≤H) (hperiod : H=Δ*(K:ℝ))
    (hT : A2Curvature.target 1 (Real.exp 1-2) s' z'=A2Curvature.target 1 (Real.exp 1-2) s z)
    (hz : (⌊(z'+θz)/Δ⌋:ℤ)%K=(⌊(z+θz)/Δ⌋:ℤ)%K)
    (hf : (⌊(A2Curvature.F 1 s'+θf)/Δ⌋:ℤ)%(D*K)=(⌊(A2Curvature.F 1 s+θf)/Δ⌋:ℤ)%(D*K)) :
    s'-s≤Δ := by
  have hc:=scale_conditions_32 H Δ hH hΔu
  apply ordered_target_fiber (Real.exp 1-2) s s' z z' H ((1:ℝ)/512) Δ 512
    (1/(2*8544)) θz θf K D query_range hs hs' hss ha hΔ
    (by linarith) hperiod (by linarith) (by linarith) hc.1 _
    (fun a b hb hbM => exp_gap_32 a b hb hbM) hT hz hf
  simpa [div_eq_mul_inv] using hc.2

/-- Actual continuous-source fiber at this precision, with no oracle gap premise. -/
theorem actual_fiber_64 (s s' z z' H Δ θz θf : ℝ) (K D : ℤ)
    (hs : s ∈ Set.Icc (0:ℝ) (Real.log 2))
    (hs' : s' ∈ Set.Icc (0:ℝ) (Real.log 2)) (hss : s≤s')
    (ha : s'-s≤(1:ℝ)/131072)
    (hΔ : 0<Δ) (hΔu : Δ≤(1:ℝ)/147573952589676412928)
    (hH : (1:ℝ)/4294967296≤H) (hperiod : H=Δ*(K:ℝ))
    (hT : A2Curvature.target 1 (Real.exp 1-2) s' z'=A2Curvature.target 1 (Real.exp 1-2) s z)
    (hz : (⌊(z'+θz)/Δ⌋:ℤ)%K=(⌊(z+θz)/Δ⌋:ℤ)%K)
    (hf : (⌊(A2Curvature.F 1 s'+θf)/Δ⌋:ℤ)%(D*K)=(⌊(A2Curvature.F 1 s+θf)/Δ⌋:ℤ)%(D*K)) :
    s'-s≤Δ := by
  have hc:=scale_conditions_64 H Δ hH hΔu
  apply ordered_target_fiber (Real.exp 1-2) s s' z z' H ((1:ℝ)/131072) Δ 131072
    (1/(2*398959)) θz θf K D query_range hs hs' hss ha hΔ
    (by linarith) hperiod (by linarith) (by linarith) hc.1 _
    (fun a b hb hbM => exp_gap_64 a b hb hbM) hT hz hf
  simpa [div_eq_mul_inv] using hc.2

/-- Actual continuous-source fiber at this precision, with no oracle gap premise. -/
theorem actual_fiber_128 (s s' z z' H Δ θz θf : ℝ) (K D : ℤ)
    (hs : s ∈ Set.Icc (0:ℝ) (Real.log 2))
    (hs' : s' ∈ Set.Icc (0:ℝ) (Real.log 2)) (hss : s≤s')
    (ha : s'-s≤(1:ℝ)/8589934592)
    (hΔ : 0<Δ) (hΔu : Δ≤(1:ℝ)/2722258935367507707706996859454145691648)
    (hH : (1:ℝ)/18446744073709551616≤H) (hperiod : H=Δ*(K:ℝ))
    (hT : A2Curvature.target 1 (Real.exp 1-2) s' z'=A2Curvature.target 1 (Real.exp 1-2) s z)
    (hz : (⌊(z'+θz)/Δ⌋:ℤ)%K=(⌊(z+θz)/Δ⌋:ℤ)%K)
    (hf : (⌊(A2Curvature.F 1 s'+θf)/Δ⌋:ℤ)%(D*K)=(⌊(A2Curvature.F 1 s+θf)/Δ⌋:ℤ)%(D*K)) :
    s'-s≤Δ := by
  have hc:=scale_conditions_128 H Δ hH hΔu
  apply ordered_target_fiber (Real.exp 1-2) s s' z z' H ((1:ℝ)/8589934592) Δ 8589934592
    (1/(2*196677847971)) θz θf K D query_range hs hs' hss ha hΔ
    (by linarith) hperiod (by linarith) (by linarith) hc.1 _
    (fun a b hb hbM => exp_gap_128 a b hb hbM) hT hz hf
  simpa [div_eq_mul_inv] using hc.2

/-- Actual continuous-source fiber at this precision, with no oracle gap premise. -/
theorem actual_fiber_256 (s s' z z' H Δ θz θf : ℝ) (K D : ℤ)
    (hs : s ∈ Set.Icc (0:ℝ) (Real.log 2))
    (hs' : s' ∈ Set.Icc (0:ℝ) (Real.log 2)) (hss : s≤s')
    (ha : s'-s≤(1:ℝ)/36893488147419103232)
    (hΔ : 0<Δ) (hΔu : Δ≤(1:ℝ)/926336713898529563388567880069503262826159877325124512315660672063305037119488)
    (hH : (1:ℝ)/340282366920938463463374607431768211456≤H) (hperiod : H=Δ*(K:ℝ))
    (hT : A2Curvature.target 1 (Real.exp 1-2) s' z'=A2Curvature.target 1 (Real.exp 1-2) s z)
    (hz : (⌊(z'+θz)/Δ⌋:ℤ)%K=(⌊(z+θz)/Δ⌋:ℤ)%K)
    (hf : (⌊(A2Curvature.F 1 s'+θf)/Δ⌋:ℤ)%(D*K)=(⌊(A2Curvature.F 1 s+θf)/Δ⌋:ℤ)%(D*K)) :
    s'-s≤Δ := by
  have hc:=scale_conditions_256 H Δ hH hΔu
  apply ordered_target_fiber (Real.exp 1-2) s s' z z' H ((1:ℝ)/36893488147419103232) Δ 36893488147419103232
    (1/(2*122501544009741683039)) θz θf K D query_range hs hs' hss ha hΔ
    (by linarith) hperiod (by linarith) (by linarith) hc.1 _
    (fun a b hb hbM => exp_gap_256 a b hb hbM) hT hz hf
  simpa [div_eq_mul_inv] using hc.2
end
end ExpCertificates
#print axioms ExpCertificates.exp_interval
#print axioms ExpCertificates.interval_residual
#print axioms ExpCertificates.query_range
#print axioms ExpCertificates.exp_gap_32
#print axioms ExpCertificates.scale_conditions_32
#print axioms ExpCertificates.actual_fiber_32
#print axioms ExpCertificates.exp_gap_64
#print axioms ExpCertificates.scale_conditions_64
#print axioms ExpCertificates.actual_fiber_64
#print axioms ExpCertificates.exp_gap_128
#print axioms ExpCertificates.scale_conditions_128
#print axioms ExpCertificates.actual_fiber_128
#print axioms ExpCertificates.exp_gap_256
#print axioms ExpCertificates.scale_conditions_256
#print axioms ExpCertificates.actual_fiber_256
