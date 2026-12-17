import OrbitLower
import Mathlib.Tactic

namespace JointDegree
open PolynomialAddress Set Polynomial

noncomputable def localCache (v z u c wmin tau delta B : ℝ) (K : ℤ) : ℤ×ℤ×ℤ×ℤ :=
  (⌊(z-c*v-wmin)/tau⌋,⌊(z/2)/delta⌋%K,⌊((z-u)/2)/delta⌋%K,⌊z/B⌋)

/-- Actual coarse coordinate and both signed residues survive, but the added block must match. -/
theorem same_block_cache {v z u c wmin tau delta B H : ℝ} {K j : ℤ}
    (hc : c≠0) (hd : delta≠0) (hH : H=(K:ℝ)*delta)
    (hblock : (⌊(z+2*H*j)/B⌋ : ℤ)=⌊z/B⌋) :
    localCache (v+2*H*j/c) (z+2*H*j) u c wmin tau delta B K=
      localCache v z u c wmin tau delta B K := by
  have ha : ((z+2*H*j)/2)/delta=(z/2)/delta+(K*j:ℤ) := by
    rw [hH]; push_cast; field_simp <;> ring
  have hb : (((z+2*H*j)-u)/2)/delta=((z-u)/2)/delta+(K*j:ℤ) := by
    rw [hH]; push_cast; field_simp <;> ring
  unfold localCache
  rw [orbit_preserves_W z v H c (j:ℝ) hc,ha,hb,hblock]
  rw [Int.floor_add_intCast,Int.floor_add_intCast]
  simp [Int.add_emod]

/-- The center is computable from the complete message, not the true state. -/
theorem centered_mean_bound {v z zc W Wq s s0 c t B tau h : ℝ}
    (hc : 2≤c) (ht : t∈Icc (0:ℝ) 1) (hB : 0≤B) (htau : 0≤tau)
    (hh : 0≤h) (hW : W=z-c*v) (hz : |z-zc|≤B/2)
    (hw : |W-Wq|≤tau/2) (hs : |s-s0|≤h) :
    |(v-t*s)-((zc-Wq)/c-t*s0)|≤B/4+tau/4+h := by
  have hc0 : 0<c := by linarith
  have hid : (v-t*s)-((zc-Wq)/c-t*s0)=
      (z-zc)/c-(W-Wq)/c-t*(s-s0) := by rw [hW]; field_simp <;> ring
  have h1 : |(z-zc)/c|≤B/4 := by
    rw [abs_div,abs_of_pos hc0]
    apply (div_le_iff₀ hc0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hc hB]
  have h2 : |(W-Wq)/c|≤tau/4 := by
    rw [abs_div,abs_of_pos hc0]
    apply (div_le_iff₀ hc0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hc htau]
  have h3 : |t*(s-s0)|≤h := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul ht.2 hs (abs_nonneg _) (by norm_num)).trans (by simp)
  rw [hid]
  exact (abs_sub _ _).trans (by linarith [abs_sub ((z-zc)/c) ((W-Wq)/c)])

theorem centered_range {B tau h : ℝ} (hB : 0≤B) (ht : tau≤B) (hh : h≤B) :
    B/4+tau/4+h≤2*B := by linarith

/-- The changed coarse precision still controls the UNCUT Gaussian tail coefficient. -/
theorem changed_tail_coefficient {tau H sigma U : ℝ}
    (ht : 0≤tau) (hH : 0≤H) (hs : 0≤sigma) (hU : 1≤U)
    (htH : 4*tau≤H) (hsH : 12*sigma*U≤H) :
    4*(tau+H)^2+36*sigma^2*(U+1)≤(27/4:ℝ)*H^2 := by
  have h1 : 4*(tau+H)^2≤(25/4:ℝ)*H^2 := by nlinarith
  have hsq : (12*sigma*U)^2≤H^2 := (sq_le_sq₀ (by positivity) hH).mpr hsH
  have hu : U+1≤2*U^2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hu (show 0≤36*sigma^2 by positivity)
  nlinarith

theorem changed_tail_budget {tau H sigma U r tail : ℝ}
    (hH : H≤1) (hH0 : 0≤H) (hr : 0≤r)
    (hc : 4*(tau+H)^2+36*sigma^2*(U+1)≤(27/4:ℝ)*H^2)
    (hb : tail≤(4*(tau+H)^2+36*sigma^2*(U+1))*r^2/128) : tail≤r^2/16 := by
  have hs : H^2≤1 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg r)
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg r)]

/-- Shifted Gaussian Taylor ratio; the global remainder/moment assembly is written. -/
theorem centered_degree_ratio {n omega M sigma : ℝ} (hn : 0<n)
    (ho : 0≤omega) (hM : 0≤M) (hs : 0≤sigma)
    (hm : 12*omega*M≤n) (hv : 288*sigma^2*omega^2≤n) :
    3*omega*(M+sigma*Real.sqrt (2*n))/n≤1/2 := by
  have hsqrt := Real.sq_sqrt (show 0≤2*n by positivity)
  have hid : (12*omega*sigma*Real.sqrt (2*n))^2=288*sigma^2*omega^2*n := by
    calc
      _ = 144*omega^2*sigma^2*(Real.sqrt (2*n))^2 := by ring
      _ = _ := by rw [hsqrt]; ring
  have hm2 := mul_le_mul_of_nonneg_right hv hn.le
  have hb : 12*omega*sigma*Real.sqrt (2*n)≤n := by
    nlinarith [Real.sqrt_nonneg (2*n)]
  apply (div_le_iff₀ hn).mpr
  nlinarith

/-- Counted blocks weaken the old orbit lower bound by exactly the displayed B factor. -/
theorem block_degree_lower {G L H B d : ℝ} (hL : 0<L) (hH : 0<H) (hB : 0<B)
    (hg : L/48≤G) (hcap : G≤3*L*H*d/B) : B/(144*H)≤d := by
  have hb := (le_div_iff₀ hB).mp hcap
  have hm := mul_le_mul_of_nonneg_right hg hB.le
  apply (div_le_iff₀ (by positivity : 0<144*H)).mpr
  have h : L*B≤L*(144*H*d) := by nlinarith
  simpa [mul_comm,mul_left_comm,mul_assoc] using (mul_le_mul_left hL).mp h

theorem exponent_tradeoff (a b : ℝ) :
    (a-b)/2=2*(1-(1-a/4+b/2))+b/2 := by ring

theorem family_frontier {a b : ℝ} (hb : 0≤b) :
    2*(1-(1-a/4+b/2))≤(a-b)/2 := by linarith

theorem endpoint_forces_original_exponents {a b : ℝ} (ha : a≤1/2) (hb : 0≤b)
    (hbudget : 1-a/4+b/2≤7/8) : a=1/2 ∧ b=0 ∧ (a-b)/2=1/4 := by
  constructor
  · linarith
  constructor <;> linarith

theorem positive_tag_exceeds_budget {a b : ℝ} (ha : a≤1/2) (hb : 0<b) :
    (7/8:ℝ)<1-a/4+b/2 := by linarith

theorem fifteen_sixteenths_example :
    (1-(1/4:ℝ)/4+0/2=15/16) ∧ (((1/4:ℝ)-0)/2=1/8) := by norm_num

/-- The endpoint argument also allows vanishing budget slack and precision-varying parameters. -/
theorem slack_endpoint {a b eta : ℝ} (ha : a≤1/2) (hb : 0≤b)
    (hbudget : 1-a/4+b/2≤7/8+eta) :
    b≤2*eta ∧ 1/2-4*eta≤a ∧ 1/4-2*eta≤(a-b)/2 := by
  constructor
  · linarith
  constructor <;> linarith

end JointDegree
#print axioms JointDegree.same_block_cache
#print axioms JointDegree.centered_mean_bound
#print axioms JointDegree.centered_range
#print axioms JointDegree.changed_tail_coefficient
#print axioms JointDegree.changed_tail_budget
#print axioms JointDegree.centered_degree_ratio
#print axioms JointDegree.block_degree_lower
#print axioms JointDegree.exponent_tradeoff
#print axioms JointDegree.family_frontier
#print axioms JointDegree.endpoint_forces_original_exponents
#print axioms JointDegree.positive_tag_exceeds_budget
#print axioms JointDegree.fifteen_sixteenths_example

#print axioms JointDegree.slack_endpoint
