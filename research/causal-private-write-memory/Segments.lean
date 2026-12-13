import Bands

noncomputable section
namespace Marginal
variable (K : Tuning) {s w x u v b t : ℝ}

def miss (s w x : ℝ) :=
  max 0 (max (phi K.p (s+w)-x) (x-phi K.p s))

def escrow (d : ℝ) := (d+2*tolAt K)^2 + mesh K*border K

def bank : Register K → ℝ → ℝ
  | .inl z, x => escrow K (miss K z.val.1 z.val.2 x)
  | .inr i, x => (grid K i-x)^2 + mesh K*grid K i

theorem miss_iff {d : ℝ} :
    miss K s w x ≤ d ↔ 0 ≤ d ∧ phi K.p (s+w)-x ≤ d ∧ x-phi K.p s ≤ d := by
  simp only [miss,max_le_iff]

theorem miss_low (s w x : ℝ) : 0 ≤ miss K s w x := le_max_left _ _

theorem escrow_mono (z : 0 ≤ u) (e : u ≤ v) : escrow K u ≤ escrow K v := by
  unfold escrow
  have h := tol_pos K
  exact add_le_add_left (pow_le_pow_left₀ (by positivity) (add_le_add_left e _) _) _

theorem escrow_small (d : ℝ) (dd : 0 ≤ d) (j : d ≤ 2*|u-x|/3) :
    escrow K d ≤ 2/3*(u-x)^2 + K.δ^2/3 := by
  apply (escrow_mono K dd j).trans
  unfold escrow tolAt
  have z := sq_abs (u-x)
  linarith [sq_nonneg (2/3*|u-x|-K.δ/4),area K,sq_nonneg K.δ]

theorem plate (h : fits K.p (tolAt K) s w) (one : 1 ≤ s+w) (x1 : x ≤ 1) :
    |roof K s-x| ≤ miss K s w x + tolAt K := by
  have a : (0:ℝ) < max 1 s := zero_lt_one.trans_le (le_max_left _ _)
  have b : max 1 s ≤ s+w := max_le one (le_add_of_nonneg_right h.2.1.le)
  have g := later h (tol_pos K).le (le_max_right 1 s)
  have err := (interval_error (dim_pos K) (tol_pos K) g (phi_pos _ _) (phi_pos _ _) b
    (phi_law (dim_pos K) a) (phi_law (dim_pos K) (a.trans_le b))
    (add_le_add_left (le_max_right _ _) _)).2
  obtain ⟨nn,l,r⟩ := (miss_iff K).mp (le_refl (miss K s w x))
  unfold roof
  rw [abs_sub_le_iff]
  refine ⟨by linarith,?_⟩
  rcases le_total 1 s with z|z
  · rw [max_eq_right z]; linarith [tol_pos K]
  rw [max_eq_left z,phi_one (dim_pos K)]
  linarith [tol_pos K]

theorem bank_covers (i : Register K) (x1 : x ≤ 1) :
    (report K i-x)^2 ≤ bank K i x := by
  cases i with
  | inl z =>
    let d := miss K z.val.1 z.val.2 x
    have h : |roof K z.val.1-x| ≤ d+tolAt K :=
      plate K z.property.size z.property.right x1
    have q : |roof K z.val.1-x| ≤ d+2*tolAt K := by linarith [tol_pos K]
    have y := pow_le_pow_left₀ (abs_nonneg _) q 2
    rw [sq_abs] at y
    exact y.trans (le_add_of_nonneg_right (mul_nonneg (mesh_pos K).le (edge_pos K).le))
  | inr i => exact le_add_of_nonneg_right (mul_nonneg (mesh_pos K).le (grid_bounds K i).1)

theorem floor_level (hx : 0 ≤ x) (e : x ≤ border K) :
    ∃ i : Level K, grid K i ≤ x ∧ x-grid K i ≤ mesh K := by
  let k := ⌊x/mesh K⌋₊
  have h := mesh_pos K
  have a : (k:ℝ) ≤ x/mesh K := Nat.floor_le (div_nonneg hx h.le)
  rw [le_div_iff₀ h] at a
  have b : (k:ℝ) ≤ strips K :=
    le_of_mul_le_mul_right ((a.trans e).trans_eq (mesh_end K).symm) h
  have kn : k ≤ strips K := by exact_mod_cast b
  have d : x < ((k:ℝ)+1)*mesh K := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one _)
  exact ⟨⟨k,by omega⟩,a,show x-(k:ℝ)*mesh K ≤ mesh K by linarith⟩

/-- Keep an aligned young record, or convert once into a low grid label.
    The selected successor works uniformly for all true arguments. -/
theorem install (h : Full K.p 0 1 (tolAt K) s w) (one : 1 ≤ s+w) :
    ∃ i : Register K, ∀ x, x ≤ 1 → bank K i x ≤ escrow K (miss K s w x) := by
  rcases le_total s (countAt K) with high|low
  · have ok : Active K.p 0 1 (tolAt K) (countAt K) s w :=
      ⟨h,fits_count K h.size.1 high,one,by simpa using high⟩
    exact ⟨.inl ⟨(s,w),ok⟩,fun _ _ => le_rfl⟩
  have a : roof K s ≤ border K := by
    have z := phi_anti (dim_pos K) (count_pos K) (low.trans (le_max_right 1 s))
    exact z.trans_eq (phi_inv (dim_pos K) (edge_pos K))
  obtain ⟨i,y,z⟩ := floor_level K (show 0 ≤ roof K s from (phi_pos _ _).le) a
  refine ⟨.inr i,?_⟩
  intro x x1
  have b := plate K h.size one x1
  rw [abs_sub_le_iff] at b
  have q : |grid K i-x| ≤ miss K s w x+2*tolAt K := by
    rw [abs_sub_le_iff]; constructor <;> linarith [narrow K,tol_pos K]
  have g := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs] at g
  exact add_le_add g (mul_le_mul_of_nonneg_left (y.trans a) (mesh_pos K).le)

theorem start_at (hu : 0 < u) (u1 : u ≤ 1) :
    ∃ i : Register K, ∀ x, x ≤ 1 → bank K i x ≤ escrow K |u-x| := by
  obtain ⟨s,w,h,a,b⟩ := largest 0 (dim_pos K) zero_lt_one (tol_pos K) (inv_pos K.p hu)
  obtain ⟨i,z⟩ := install K h ((inv_cap _ hu u1).trans b.le)
  refine ⟨i,?_⟩
  intro x hx
  have k := phi_anti (dim_pos K) h.size.1 a
  have m := phi_anti (dim_pos K) (inv_pos _ hu) b.le
  rw [phi_inv (dim_pos K) hu] at k m
  apply (z x hx).trans (escrow_mono K (miss_low K _ _ _) ?_)
  rw [miss_iff]
  exact ⟨abs_nonneg _,by linarith [le_abs_self (u-x)],
    by linarith [neg_le_abs (u-x)]⟩

end Marginal
#print axioms Marginal.miss_iff
#print axioms Marginal.miss_low
#print axioms Marginal.escrow_mono
#print axioms Marginal.escrow_small
#print axioms Marginal.plate
#print axioms Marginal.bank_covers
#print axioms Marginal.floor_level
#print axioms Marginal.install
#print axioms Marginal.start_at
