import Hazard
noncomputable section
namespace Marginal.Horizon
variable {K : Tuning} {δ x s w v : ℝ}

theorem spend_bounds (b : Budget K δ) (s : ℝ) (h : countAt K ≤ s+1) :
    offer K δ ≤ tick K δ*max 0 (s-4)+tick K δ := by
  have q : tick K δ*(countAt K-4) = offer K δ :=
    div_mul_cancel₀ _ (by linarith [b.long] : countAt K-4 ≠ 0)
  have z : countAt K-4 ≤ max 0 (s-4)+1 := by linarith [le_max_right 0 (s-4)]
  linarith [mul_le_mul_of_nonneg_left z (tick_pos b).le]

theorem exchange (b : Budget K δ) (a : Full K.p 0 1 (tolAt K) s w)
    (one : 1 ≤ s+w) (old : countAt K ≤ s) :
    ∃ i : Register K, ∀ y, y ≤ 1 → miss K s w y ≤ 2*δ/3 →
      hazard K δ i y ≤ offer K δ := by
  have z : roof K s ≤ border K :=
    (phi_anti (dim_pos K) (count_pos K) (old.trans (le_max_right 1 s))).trans_eq
      (phi_inv (dim_pos K) (edge_pos K))
  obtain ⟨i,l,d⟩ := floor_level K (show 0 < roof K s from phi_pos _ _).le z
  refine ⟨.inr i,?_⟩
  intro y y1 e
  apply low_admit b (grid_bounds K i).2
  have r := abs_le.mp (plate K a.size one y1)
  have g := narrow K
  unfold tolAt at r g
  rw [abs_le]
  constructor <;> linarith [r.1,r.2,b.better,K.pos]

theorem paid_young (b : Budget K δ) (z : Young K) :
    ∃ i : Register K, ∀ x, 0 < x → x ≤ 1 → hazard K δ (.inl z) x < 1 →
      hazard K δ i (glide K.p 1 x) ≤ hazard K δ (.inl z) x+tick K δ := by
  obtain ⟨s,w,a,l,r⟩ := promote (dim_pos K) zero_lt_one (tol_pos K)
    (unit_bump K z.property.toFull)
  have one : 1 ≤ s+w := by linarith [z.property.right]
  rcases le_total s (countAt K) with keep|drop
  · obtain ⟨j,q⟩ := new_young b a one keep
    refine ⟨j,?_⟩
    intro x hx x1 ok
    obtain ⟨d,g⟩ := young_exact z ok
    have u := miss_contract K z.property.size z.property.right a.size.1 l r hx x1
    rw [q _ (u.trans d),g]
    have t : max 0 (s-4) ≤ max 0 (z.val.1-4)+1 :=
      max_le (by linarith [le_max_left 0 (z.val.1-4)])
        (by linarith [le_max_right 0 (z.val.1-4)])
    linarith [mul_le_mul_of_nonneg_left t (tick_pos b).le]
  obtain ⟨j,q⟩ := exchange b a one drop
  refine ⟨j,?_⟩
  intro x hx x1 ok
  obtain ⟨d,g⟩ := young_exact z ok
  have u := miss_contract K z.property.size z.property.right a.size.1 l r hx x1
  have h := (glide_small (dim_pos K) zero_le_one hx).trans x1
  rw [g]
  exact (q _ h (u.trans d)).trans (spend_bounds b _ (drop.trans l))

theorem spin (b : Budget K δ) (i : Level K) (z : 0 ≤ v) (hi : v ≤ grid K i) :
    ∃ μ : Dist (Register K), ∀ x y, |v-y| ≤ |grid K i-x| →
      avg μ (fun j => hazard K δ j y) ≤ low K δ (grid K i) x := by
  rcases eq_or_lt_of_le hi with e|e
  · refine ⟨atom (.inr i),?_⟩
    intro x y h
    rw [at_atom,hazard]
    rw [e] at h
    exact pot_mono h
  obtain ⟨j,a,d⟩ := floor_level K z (hi.trans (grid_bounds K i).2)
  have h := mesh_pos K
  have ij : j.val < i.val := by
    have m : (j.val:ℝ)*mesh K < i.val*mesh K := a.trans_lt e
    exact_mod_cast lt_of_mul_lt_mul_right m h.le
  let k : Level K := ⟨j.val+1,by omega⟩
  have f : grid K k=grid K j+mesh K := by
    unfold grid k; dsimp; rw [Nat.cast_succ]; ring
  have m : grid K j + mesh K ≤ grid K i := by
    rw [← f]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k.val ≤ i.val from ij)) h.le
  let α := (v-grid K j)/mesh K
  have lo : 0 ≤ α := div_nonneg (sub_nonneg.mpr a) h.le
  have up : α ≤ 1 := (div_le_iff₀ h).mpr (by simpa using d)
  have r : v=grid K j+α*mesh K := by unfold α; field_simp; ring
  refine ⟨mix (.inr j) (.inr k) α lo up,?_⟩
  intro x y g
  rw [at_mix,hazard,hazard,f]
  exact low_mix b lo up m r g

theorem paid_grid (b : Budget K δ) (i : Level K) :
    ∃ μ : Dist (Register K), ∀ x, 0 < x → x ≤ 1 →
      avg μ (fun j => hazard K δ j (glide K.p 1 x)) ≤ hazard K δ (.inr i) x := by
  obtain ⟨z,a⟩ := grid_bounds K i
  rcases eq_or_lt_of_le z with e|e
  · obtain ⟨μ,f⟩ := spin b i le_rfl z
    refine ⟨μ,?_⟩
    intro x hx _
    apply f
    have k : 0 < glide K.p 1 x := phi_pos _ _
    rw [← e,zero_sub,zero_sub,abs_of_neg (neg_neg_of_pos k),abs_of_neg (neg_neg_of_pos hx)]
    linarith [glide_small (dim_pos K) zero_le_one hx]
  obtain ⟨μ,f⟩ := spin b i (show 0 ≤ glide K.p 1 (grid K i) from (phi_pos _ _).le)
    (glide_small (dim_pos K) zero_le_one e)
  refine ⟨μ,?_⟩
  intro x hx x1
  apply f
  have q := drift_contract K hx e (a.trans (edge_cap K)) (abs_nonneg _) (le_abs_self (grid K i-x))
  have w := drift_contract K e hx x1 (abs_nonneg (grid K i-x)) (by linarith [neg_le_abs (grid K i-x)])
  exact abs_sub_le_iff.mpr ⟨q,w⟩

end Marginal.Horizon
#print axioms Marginal.Horizon.spend_bounds
#print axioms Marginal.Horizon.exchange
#print axioms Marginal.Horizon.paid_young
#print axioms Marginal.Horizon.spin
#print axioms Marginal.Horizon.paid_grid
