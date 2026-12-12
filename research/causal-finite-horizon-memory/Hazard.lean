import Charges
noncomputable section
namespace Marginal.Horizon

variable {K : Tuning} {δ x y u c s w : ℝ}

def hazard (K : Tuning) (δ : ℝ) : Register K → ℝ → ℝ
  | .inl z, x => if miss K z.val.1 z.val.2 x ≤ 2*δ/3 then
      tick K δ*max 0 (z.val.1-4) else 1
  | .inr j, x => low K δ (grid K j) x

theorem hazard_nn (b : Budget K δ) (i : Register K) (x : ℝ) :
    0 ≤ hazard K δ i x := by
  cases i with
  | inl z =>
    rw [hazard]; split
    · exact mul_nonneg (tick_pos b).le (le_max_left _ _)
    exact zero_le_one
  | inr j => exact potential_nonneg _ _ _ _ _

theorem young_exact (z : Young K) (ok : hazard K δ (.inl z) x < 1) :
    miss K z.val.1 z.val.2 x ≤ 2*δ/3 ∧
    hazard K δ (.inl z) x = tick K δ*max 0 (z.val.1-4) := by
  rw [hazard] at ok ⊢
  split at ok
  next e => exact ⟨e,ite_eq_left e⟩
  linarith

theorem good_report (b : Budget K δ) (i : Register K) (x1 : x ≤ 1)
    (ok : hazard K δ i x < 1) : |report K i-x| ≤ δ := by
  cases i with
  | inl z =>
    rw [report]
    have v := plate K z.property.size z.property.right x1
    unfold tolAt at v
    linarith [b.better,K.pos,(young_exact z ok).1]
  | inr j => exact low_detect b (grid_bounds K j).1 ok

theorem new_young (_b : Budget K δ) (a : Full K.p 0 1 (tolAt K) s w)
    (one : 1 ≤ s+w) (young : s ≤ countAt K) :
    ∃ i : Register K, ∀ y, miss K s w y ≤ 2*δ/3 →
      hazard K δ i y = tick K δ*max 0 (s-4) := by
  have j : Active K.p 0 1 (tolAt K) (countAt K) s w :=
    ⟨a,fits_count K a.size.1 young,one,by simpa using young⟩
  exact ⟨.inl ⟨(s,w),j⟩,fun _ h => ite_eq_left h⟩

theorem free_anchor (b : Budget K δ) (hu : 0 < u) (u1 : u ≤ 1)
    (cap : invAge K.p u ≤ 4) :
    ∃ i : Register K, ∀ y, |u-y| ≤ 2*δ/3 → hazard K δ i y = 0 := by
  have p := dim_pos K
  obtain ⟨s,w,a,j,k⟩ := largest 0 p zero_lt_one (tol_pos K) (inv_pos K.p hu)
  have t := j.trans cap
  obtain ⟨i,e⟩ := new_young b a ((inv_cap _ hu u1).trans k.le) (by linarith [b.long])
  refine ⟨i,?_⟩
  intro y d
  have n := phi_anti p a.size.1 j
  have m := phi_anti p (inv_pos K.p hu) k.le
  rw [phi_inv p hu] at n m
  rw [e y,max_eq_left (by linarith : s-4 ≤ 0),mul_zero]
  apply (miss_iff K).mpr
  obtain ⟨l,r⟩ := abs_le.mp d
  exact ⟨by linarith,by linarith,by linarith⟩

theorem paid_reload (b : Budget K δ) (h : 1/4 ≤ c) (cc : c ≤ 1/2) (i : Register K) :
    ∃ μ : Dist (Register K), ∀ x, 0 < x → x ≤ 1 → hazard K δ i x < 1 →
      avg μ (fun j => hazard K δ j (loadAt K.p c x)) ≤ hazard K δ i x+tick K δ := by
  obtain ⟨z,m⟩ := report_bounds K i
  let u := loadAt K.p c (report K i)
  have p := dim_pos K
  have l : 0 < u := phi_pos _ _
  have eq : u^K.p=(report K i)^K.p/2+c := by
    rcases eq_or_lt_of_le z with e|e
    · unfold u
      rw [← e,load_zero p (by linarith),zero_pow p.ne']
      ring
    exact load_pow p (by linarith) e
  have u1 : u ≤ 1 := by
    have f : (report K i)^K.p ≤ 1 := by simpa using pow_le_pow_left₀ z m K.p
    exact le_of_pow_le_pow_left₀ p.ne' zero_le_one
      (show u^K.p ≤ (1:ℝ)^K.p by rw [one_pow]; linarith)
  have cap : invAge K.p u ≤ 4 := by
    rw [invAge,div_le_iff₀ (pow_pos l _)]
    linarith [pow_nonneg z K.p]
  obtain ⟨j,q⟩ := free_anchor b l u1 cap
  refine ⟨atom j,?_⟩
  intro x hx x1 ok
  have d : |u-loadAt K.p c x| ≤ 2*δ/3 :=
    (load_distance K.dim h cc z m hx x1).trans (by linarith [good_report b i x1 ok])
  rw [at_atom,q _ d]
  exact add_nonneg (hazard_nn b _ _) (tick_pos b).le

end Marginal.Horizon
#print axioms Marginal.Horizon.hazard_nn
#print axioms Marginal.Horizon.young_exact
#print axioms Marginal.Horizon.good_report
#print axioms Marginal.Horizon.new_young
#print axioms Marginal.Horizon.free_anchor
#print axioms Marginal.Horizon.paid_reload
