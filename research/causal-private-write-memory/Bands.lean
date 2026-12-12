import PrivateLower
noncomputable section
namespace Marginal

structure Tuning where
  p : ℕ
  δ : ℝ
  dim : 2 ≤ p
  pos : 0 < δ
  top : δ < 1

variable (K : Tuning)
def border (K : Tuning) := cutAt K.p K.δ
def countAt (K : Tuning) := targetSize K.p K.δ
def tolAt (K : Tuning) := K.δ/16
def strips (K : Tuning) := ⌈64*countAt K⌉₊
def mesh (K : Tuning) := border K / strips K

theorem dim_pos : 0 < K.p := lt_of_lt_of_le (by decide) K.dim
theorem edge_pos : 0 < border K := (cut_bounds K.dim K.pos K.top).1
theorem edge_cap : border K ≤ 1 := (cut_bounds K.dim K.pos K.top).2.1
theorem edge_law : border K^K.p*border K^2 = K.δ^2 := cut_law K.p K.pos
theorem count_pos : 0 < countAt K := inv_pos K.p (edge_pos K)
theorem count_big : 1/K.δ ≤ countAt K :=
  one_div_le_one_div_of_le (pow_pos (edge_pos K) K.p) (cut_bounds K.dim K.pos K.top).2.2.2
theorem count_one : 1 ≤ countAt K := inv_cap K.p (edge_pos K) (edge_cap K)
theorem tol_pos : 0 < tolAt K := by unfold tolAt; linarith [K.pos]
theorem strips_pos : (0:ℝ) < strips K := by
  have h := count_pos K
  exact lt_of_lt_of_le (show 0 < 64*countAt K by positivity) (Nat.le_ceil _)
theorem mesh_pos : 0 < mesh K := div_pos (edge_pos K) (strips_pos K)
theorem mesh_end : (strips K:ℝ)*mesh K = border K := by
  have h := strips_pos K
  unfold mesh
  field_simp

theorem area : mesh K*border K ≤ K.δ^2/64 := by
  have a := edge_pos K
  have n := strips_pos K
  have b : 64*(1/(border K)^K.p) ≤ (strips K:ℝ) := Nat.le_ceil _
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at b
  rw [← edge_law K,mesh]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg (border K))]

theorem narrow : mesh K ≤ tolAt K := by
  have e : K.δ ≤ border K := (cut_bounds K.dim K.pos K.top).2.2.1
  apply le_of_mul_le_mul_right _ K.pos
  unfold tolAt
  nlinarith [mul_le_mul_of_nonneg_left e (mesh_pos K).le,area K]

theorem fits_count {s : ℝ} (h : 0 < s) (e : s ≤ countAt K) :
    tolAt K^K.p*s ≤ 1 := by
  have b := edge_pos K
  have hd : K.δ ≤ border K := (cut_bounds K.dim K.pos K.top).2.2.1
  have a : tolAt K ≤ border K := by unfold tolAt; linarith [K.pos]
  have z := mul_le_mul (pow_le_pow_left₀ (tol_pos K).le a K.p) e h.le (pow_nonneg b.le K.p)
  exact z.trans_eq (show border K^K.p*countAt K=1 by
    change border K^K.p*(1/border K^K.p)=1
    field_simp)

abbrev Young (K : Tuning) :=
  {z : ℝ × ℝ // Active K.p 0 1 (tolAt K) (countAt K) z.1 z.2}

def indexYoung (z : Young K) := laneIndex K.p (tolAt K) 1 (countAt K) z.val.1 z.val.2
theorem index_young : Function.Injective (indexYoung K) := by
  intro x y e
  obtain ⟨a,b⟩ := lane_injective (dim_pos K) (tol_pos K) zero_lt_one x.property y.property e
  exact Subtype.ext (Prod.ext a b)

noncomputable instance youngSize : Fintype (Young K) := Fintype.ofInjective _ (index_young K)
abbrev Level (K : Tuning) := Fin (strips K+1)
abbrev Register (K : Tuning) := Young K ⊕ Level K

def grid (i : Level K) : ℝ := i.val*mesh K
def roof (s : ℝ) := phi K.p (max 1 s)

def report : Register K → ℝ
  | .inl z => roof K z.val.1
  | .inr i => grid K i

theorem grid_bounds (i : Level K) : 0 ≤ grid K i ∧ grid K i ≤ border K := by
  have b : (i.val:ℝ) ≤ strips K := by exact_mod_cast (show i.val ≤ strips K by omega)
  exact ⟨mul_nonneg (by positivity) (mesh_pos K).le,
    (mul_le_mul_of_nonneg_right b (mesh_pos K).le).trans_eq (mesh_end K)⟩

theorem report_bounds (i : Register K) : 0 ≤ report K i ∧ report K i ≤ 1 := by
  cases i with
  | inl z => exact ⟨(phi_pos _ _).le,phi_cap (dim_pos K) (le_max_left _ _)⟩
  | inr i => exact ⟨(grid_bounds K i).1,(grid_bounds K i).2.trans (edge_cap K)⟩

theorem register_count : (Fintype.card (Register K):ℝ) ≤ (69+512*K.p)*countAt K := by
  have a : Fintype.card (Young K) ≤ Fintype.card (LaneBin K.p (tolAt K) (countAt K)) :=
    Fintype.card_le_of_injective _ (index_young K)
  rw [Fintype.card_sum] at a
  have b : (Fintype.card (Young K):ℝ) ≤
      (Fintype.card (Bin (countAt K)):ℝ) + Fintype.card (Bin (span K.p (tolAt K))) := by
    exact_mod_cast a
  have h := tol_pos K
  have c := bin_size (count_pos K).le
  have d := bin_size (show 0 ≤ span K.p (tolAt K) by unfold span; positivity)
  have e : (strips K:ℝ) ≤ 64*countAt K+1 :=
    (Nat.ceil_lt_add_one (show 0 ≤ 64*countAt K by have t := count_pos K; positivity)).le
  have f : span K.p (tolAt K) ≤ 512*K.p*countAt K := by
    have t := K.pos
    unfold span tolAt
    calc
      _ = 512*K.p*(1/K.δ) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (count_big K) (by positivity)
  rw [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith [count_one K]

end Marginal
#print axioms Marginal.dim_pos
#print axioms Marginal.edge_pos
#print axioms Marginal.edge_cap
#print axioms Marginal.edge_law
#print axioms Marginal.count_pos
#print axioms Marginal.count_big
#print axioms Marginal.count_one
#print axioms Marginal.tol_pos
#print axioms Marginal.strips_pos
#print axioms Marginal.mesh_pos
#print axioms Marginal.mesh_end
#print axioms Marginal.area
#print axioms Marginal.narrow
#print axioms Marginal.fits_count
#print axioms Marginal.index_young
#print axioms Marginal.grid_bounds
#print axioms Marginal.report_bounds
#print axioms Marginal.register_count
