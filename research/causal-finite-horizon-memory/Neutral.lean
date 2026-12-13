import Segments
noncomputable section
namespace Marginal
variable (K : Tuning) {x u v h θ a b s w : ℝ}

theorem drift_contract (hx : 0 < x) (hu : 0 < u) (u1 : u ≤ 1)
    (hh : 0 ≤ h) (err : u-x ≤ h) :
    glide K.p 1 u-glide K.p 1 x ≤ h := by
  simpa using attenuation (dim_pos K) le_rfl hx hu u1
    (show (0:ℝ) ≤ 0 by norm_num) (by simpa using hh) err

theorem unit_bump (h : Full K.p 0 1 (tolAt K) s w) :
    Patch K.p 0 1 (tolAt K) (s+1) w := by
  obtain ⟨a,u⟩ := h.loc
  obtain ⟨b,v⟩ := shrink_period h.depth
  exact ⟨h.depth,⟨a-b,by push_cast; linarith⟩,later h.size (tol_pos K).le (by linarith)⟩

theorem miss_contract (h : fits K.p (tolAt K) s w) (one : 1 ≤ s+w)
    (z : 0 < a) (left : a ≤ s+1) (right : s+1+w ≤ a+b)
    (hx : 0 < x) (x1 : x ≤ 1) :
    miss K a b (glide K.p 1 x) ≤ miss K s w x := by
  have e := miss_low K s w x
  obtain ⟨_,i,j⟩ := (miss_iff K).mp (le_refl (miss K s w x))
  have p := dim_pos K
  have h0 := zero_lt_one.trans_le one
  have m := drift_contract K hx (phi_pos _ _) (phi_cap p one) e i
  have n := drift_contract K (phi_pos _ _) hx x1 e j
  rw [glide,inv_phi p h0] at m
  have k : glide K.p 1 (phi K.p s) = phi K.p (s+1) := by
    rw [glide,inv_phi p h.1]
  rw [k] at n
  rw [miss_iff]
  have amin := phi_anti p z left
  have bmin := phi_anti p (show 0 < s+w+1 by linarith) (show s+w+1 ≤ a+b by linarith)
  exact ⟨e,by linarith,by linarith⟩

theorem young_step (y : Young K) :
    ∃ i : Register K, ∀ x, 0 < x → x ≤ 1 →
      bank K i (glide K.p 1 x) ≤ bank K (.inl y) x := by
  obtain ⟨a,b,h,l,r⟩ := promote (dim_pos K) zero_lt_one (tol_pos K)
    (unit_bump K y.property.toFull)
  obtain ⟨i,e⟩ := install K h (by linarith [y.property.right])
  refine ⟨i,?_⟩
  intro x hx x1
  have g := miss_contract K y.property.size y.property.right h.size.1 l r hx x1
  exact (e _ ((glide_small (dim_pos K) zero_le_one hx).trans x1)).trans
    (escrow_mono K (miss_low K _ _ _) g)

theorem binary_variance (hh : 0 < h) (lo : 0 ≤ θ) (hi : θ ≤ 1)
    (z : a+h ≤ u) (vdef : v=a+θ*h) (x : ℝ) :
    (1-θ)*((a-x)^2+h*a) + θ*((a+h-x)^2+h*(a+h)) ≤ (v-x)^2+h*u := by
  subst v
  have c := mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) (sq_nonneg h)
  have d := mul_nonneg (sq_nonneg θ) (sq_nonneg h)
  linarith [mul_le_mul_of_nonneg_left z hh.le,
    mul_nonneg (sq_nonneg (1-θ)) (sq_nonneg h)]

theorem randomized_grid (i : Level K) (z : 0 ≤ v) (hi : v ≤ grid K i) :
    ∃ μ : Dist (Register K), ∀ x, avg μ (fun j => bank K j x) ≤
      (v-x)^2+mesh K*grid K i := by
  rcases eq_or_lt_of_le hi with e|e
  · refine ⟨atom (.inr i),?_⟩
    intro x
    rw [at_atom,e]
    exact le_rfl
  obtain ⟨j,a,b⟩ := floor_level K z (hi.trans (grid_bounds K i).2)
  have h := mesh_pos K
  have ij : j.val < i.val := by
    have d : (j.val:ℝ)*mesh K < i.val*mesh K := a.trans_lt e
    exact_mod_cast lt_of_mul_lt_mul_right d h.le
  let k : Level K := ⟨j.val+1,by omega⟩
  have f : grid K k=grid K j+mesh K := by
    unfold grid k
    dsimp
    rw [Nat.cast_succ]
    ring
  have m : grid K j + mesh K ≤ grid K i := by
    rw [← f]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show k.val ≤ i.val from ij)) h.le
  let y := (v-grid K j)/mesh K
  have lo : 0 ≤ y := div_nonneg (sub_nonneg.mpr a) h.le
  have up : y ≤ 1 := (div_le_iff₀ h).mpr (by simpa using b)
  have d : v=grid K j+y*mesh K := by unfold y; field_simp; ring
  refine ⟨mix (.inr j) (.inr k) y lo up,?_⟩
  intro x
  rw [at_mix,bank,bank,f]
  exact binary_variance h lo up m d x

theorem low_step (i : Level K) :
    ∃ μ : Dist (Register K), ∀ x, 0 < x → x ≤ 1 →
      avg μ (fun j => bank K j (glide K.p 1 x)) ≤ bank K (.inr i) x := by
  obtain ⟨z,b⟩ := grid_bounds K i
  rcases eq_or_lt_of_le z with e|e
  · refine ⟨atom (.inr i),?_⟩
    intro x hx _
    rw [at_atom,bank,bank,← e]
    have h : 0 < glide K.p 1 x := phi_pos _ _
    nlinarith [glide_small (dim_pos K) zero_le_one hx]
  have d := glide_small (dim_pos K) zero_le_one e
  obtain ⟨μ,h⟩ := randomized_grid K i (show 0 ≤ glide K.p 1 (grid K i) from (phi_pos _ _).le) d
  refine ⟨μ,?_⟩
  intro x hx x1
  have q := drift_contract K hx e (b.trans (edge_cap K)) (abs_nonneg _) (le_abs_self (grid K i-x))
  have w := drift_contract K e hx x1 (abs_nonneg (grid K i-x)) (by linarith [neg_le_abs (grid K i-x)])
  have l := pow_le_pow_left₀ (abs_nonneg _)
    (abs_sub_le_iff.mpr (And.intro q w)) 2
  rw [sq_abs,sq_abs] at l
  exact (h _).trans (add_le_add_left l _)

theorem neutral_plan (i : Register K) :
    ∃ μ : Dist (Register K), ∀ x, 0 < x → x ≤ 1 →
      avg μ (fun j => bank K j (glide K.p 1 x)) ≤ bank K i x := by
  cases i with
  | inl z =>
    obtain ⟨j,h⟩ := young_step K z
    exact ⟨atom j,fun x a b => (at_atom _ _).trans_le (h x a b)⟩
  | inr j => exact low_step K j

end Marginal
#print axioms Marginal.drift_contract
#print axioms Marginal.unit_bump
#print axioms Marginal.miss_contract
#print axioms Marginal.young_step
#print axioms Marginal.binary_variance
#print axioms Marginal.randomized_grid
#print axioms Marginal.low_step
#print axioms Marginal.neutral_plan
