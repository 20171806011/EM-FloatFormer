import AddressUpper
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

namespace PolynomialAddress
open MeasureTheory Set Polynomial A2Curvature

/-- The actual coarse coordinate is unchanged along the repeated-cache orbit. -/
theorem orbit_preserves_W (z v H c k : ℝ) (hc : c≠0) :
    (z+2*H*k)-c*(v+2*H*k/c)=z-c*v := by field_simp; ring

theorem orbit_sensor_difference (z v H c k a s : ℝ) :
    ((v+2*H*k/c)-a*s)-(v-a*s)=2*H*k/c := by ring

theorem orbit_half_coordinates (z u H k : ℝ) :
    (z+2*H*k)/2=z/2+H*k ∧
    ((z+2*H*k)-u)/2=(z-u)/2+H*k := by constructor <;> ring

/-- Signed-floor residue invariance, including negative fine coordinates. -/
theorem floor_residue_period (x Δ : ℝ) (hΔ : Δ≠0) (K j : ℤ) :
    (⌊(x+(K:ℝ)*Δ*j)/Δ⌋ : ℤ)%K=(⌊x/Δ⌋ : ℤ)%K := by
  have hid : (x+(K:ℝ)*Δ*j)/Δ=x/Δ+(K*j:ℤ) := by push_cast; field_simp
  rw [hid,Int.floor_add_intCast]
  simp [Int.add_emod,Int.mul_emod]

/-- A genuine interior three-dimensional family of original states. -/
theorem interior_orbit_v {c w z : ℝ} (hc : c∈Icc (2:ℝ) 3)
    (hw : w∈Icc (-(1/4):ℝ) 0) (hz : z∈Icc (1/4:ℝ) (3/4)) :
    (z-w)/c∈Icc (1/12:ℝ) (1/2) := by
  have hp : 0<c := by linarith [hc.1]
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith [hc.2,hw.2,hz.1]
  · apply (div_le_iff₀ hp).mpr
    linarith [hc.1,hw.1,hz.2]

/-- Density after the v=(z-w)/c affine change, conditional on s. -/
theorem transformed_density {s v c : ℝ} (hs : s∈Icc (0:ℝ) (Real.log 2))
    (hv : v∈Icc (0:ℝ) (Real.log 2)) (hc : c∈Icc (2:ℝ) 3) :
    (1/3:ℝ)≤Real.exp (s+v)/c ∧ Real.exp (s+v)/c≤2 := by
  have hp : 0<c := by linarith [hc.1]
  have hlo : 1≤Real.exp (s+v) := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ)≤s+v by linarith [hs.1,hv.1])
  have hhi := QuadraticReadout.source_density_bound hs.2 hv.2
  constructor
  · exact (le_div_iff₀ hp).mpr (by linarith [hc.2])
  · exact (div_le_iff₀ hp).mpr (by linarith [hc.1])

/-- Actual positive-volume box in (s,w,z), not a single fixed orbit. -/
theorem interior_box_volume (L : ℝ) (hL : 0≤L) :
    (volume.prod (volume.prod volume))
      (Icc (0:ℝ) L ×ˢ (Icc (-(1/4):ℝ) 0 ×ˢ Icc (1/4:ℝ) (3/4)))=
      ENNReal.ofReal (L/8) := by
  rw [Measure.prod_prod,Measure.prod_prod]
  simp only [Real.volume_Icc,sub_zero]
  norm_num
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/4)]
  rw [← ENNReal.ofReal_mul hL]
  congr 1
  ring

/-- Bias errors much smaller than one cache period force a large secant. -/
theorem orbit_secant {px py x y zx zy H c : ℝ}
    (hxy : x<y) (hc : 2≤c) (hgap : 2*H≤zy-zx)
    (hid : zy-zx=c*(y-x))
    (ex : |px-zx|≤H/4) (ey : |py-zy|≤H/4) :
    (3/2:ℝ)*(y-x)≤py-px := by
  have ex' := abs_le.mp ex
  have ey' := abs_le.mp ey
  have hm := mul_le_mul_of_nonneg_right hc (show 0≤y-x by linarith)
  nlinarith

/-- Every gap between good plateaus contains an actual derivative-level root. -/
theorem root_between_good (p : ℝ[X]) {x y : ℝ} (hxy : x<y)
    (hs : p.derivative.eval x≤1/4)
    (hsec : (3/2:ℝ)*(y-x)≤p.eval y-p.eval x) :
    ∃u∈Ioo x y,(p.derivative-C (1/2:ℝ)).eval u=0 := by
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (fun z => p.eval z)
    (fun z => p.derivative.eval z) hxy p.continuous.continuousOn
    (fun z _ => p.hasDerivAt z)
  have hvlarge : (3/2:ℝ)≤p.derivative.eval v := by
    rw [he]
    exact (le_div_iff₀ (sub_pos.mpr hxy)).mpr hsec
  obtain ⟨u,hu,huval⟩ := intermediate_value_Icc hv.1.le
    p.derivative.continuous.continuousOn
    (show (1/2:ℝ)∈Icc (p.derivative.eval x) (p.derivative.eval v) by constructor <;> linarith)
  have hux : x<u := by
    rcases eq_or_lt_of_le hu.1 with h | h
    · subst u
      linarith
    · exact h
  refine ⟨u,⟨hux,hu.2.trans_lt hv.2⟩,?_⟩
  simp only [eval_sub,eval_C,huval,sub_self]

/-- Any ordered finite set of good states on one actual cache orbit has <=d points. -/
theorem orbit_good_count (p : ℝ[X]) {n d : ℕ} (hd : 1≤d) (hp : p.natDegree≤d)
    (x : Fin (n+1)→ℝ) (hx : StrictMono x)
    (hs : ∀i,p.derivative.eval (x i)≤1/4)
    (hsec : ∀i : Fin n,(3/2:ℝ)*(x i.succ-x i.castSucc)≤
      p.eval (x i.succ)-p.eval (x i.castSucc)) : n+1≤d := by
  classical
  let q := p.derivative-C (1/2:ℝ)
  have hnz : q≠0 := by
    intro hq
    have he := congrArg (fun f : ℝ[X] => f.eval (x 0)) hq
    simp only [q,eval_sub,eval_C,eval_zero] at he
    linarith [hs 0]
  have hex : ∀i : Fin n,∃u∈Ioo (x i.castSucc) (x i.succ),q.eval u=0 := by
    intro i
    exact root_between_good p (hx i.castSucc_lt_succ) (hs i.castSucc) (hsec i)
  choose u hu hr using hex
  have hmono : StrictMono u := by
    intro i j hij
    have hm : x i.succ≤x j.castSucc := hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    exact (hu i).2.trans_le hm |>.trans (hu j).1
  have hn : n≤q.natDegree := by
    by_contra h
    have hh : q.natDegree<Fintype.card (Fin n) := by simpa using (Nat.lt_of_not_ge h)
    exact hnz (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hmono.injective hr hh)
  have hder : p.derivative.natDegree≤d-1 :=
    (Polynomial.natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp 1)
  have hqdegree : q.natDegree≤d-1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hder (by simp))
  omega

/-- Arithmetic of the positive-volume orbit decomposition, after its written Fubini step. -/
theorem orbit_mass_capacity {G L H d : ℝ}
    (hG : G≤2*(L*(1/4)*(2*H))*d) : G≤L*H*d := by nlinarith

theorem orbit_degree_lower {G L H d : ℝ} (hL : 0<L) (hH : 0<H)
    (hgood : L/48≤G) (hcap : G≤L*H*d) : 1/(48*H)≤d := by
  apply (div_le_iff₀ (by positivity : 0<48*H)).mpr
  nlinarith

theorem original_good_mass {P B G L : ℝ}
    (hP : L/24≤P) (hB : B≤L/48) (hG : P-B≤G) : L/48≤G := by linarith

theorem critical_bad_budget {r σ H L B : ℝ} (hr : 0<r) (hσ : 0<σ)
    (hH : σ≤H) (hcrit : σ^2=r) (hrL : 32*r≤L/48)
    (hB : B≤16*r^2/H^2+16*r^2/σ^2) : B≤L/48 := by
  have hH0 : 0<H := hσ.trans_le hH
  have hsq : σ^2≤H^2 := (sq_le_sq₀ hσ.le hH0.le).mpr hH
  have hm := div_le_div_of_nonneg_left (show 0≤16*r^2 by positivity)
    (sq_pos_of_pos hσ) hsq
  have heq : 16*r^2/σ^2=16*r := by rw [hcrit]; field_simp
  rw [heq] at hm hB
  linarith

end PolynomialAddress
#print axioms PolynomialAddress.orbit_preserves_W
#print axioms PolynomialAddress.orbit_sensor_difference
#print axioms PolynomialAddress.orbit_half_coordinates
#print axioms PolynomialAddress.floor_residue_period
#print axioms PolynomialAddress.interior_orbit_v
#print axioms PolynomialAddress.transformed_density
#print axioms PolynomialAddress.interior_box_volume
#print axioms PolynomialAddress.orbit_secant
#print axioms PolynomialAddress.root_between_good
#print axioms PolynomialAddress.orbit_good_count
#print axioms PolynomialAddress.orbit_mass_capacity
#print axioms PolynomialAddress.orbit_degree_lower
#print axioms PolynomialAddress.original_good_mass
#print axioms PolynomialAddress.critical_bad_budget
