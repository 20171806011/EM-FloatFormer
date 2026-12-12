import DecisionDual
import CellLottery

open Finset
noncomputable section
namespace Active
open scoped Classical

section PairGeometry

variable {I : Type} [Fintype I]

def fieldAt (D : I → I → ℝ) (p : I → ℝ) (i : I) :=
  ∑ j, p j * D i j

def spread (D : I → I → ℝ) (p : I → ℝ) :=
  ∑ i, p i * fieldAt D p i

def potential (D : I → I → ℝ) (v p : I → ℝ) :=
  spread D p - 2 * ∑ i, p i * v i

theorem potential_max [Nonempty I] (D : I → I → ℝ) (v : I → ℝ) :
    ∃ p ∈ simplex I, ∀ r ∈ simplex I, potential D v r ≤ potential D v p := by
  have hc : Continuous (potential D v) := by
    apply Continuous.sub
    · exact continuous_finsetSum univ (fun i _ => (continuous_apply i).mul
        (continuous_finsetSum univ (fun j _ => (continuous_apply j).mul continuous_const)))
    · exact continuous_const.mul
        (continuous_finsetSum univ (fun i _ => (continuous_apply i).mul continuous_const))
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨p,hp,hm⟩ := (simple_compact I).exists_isMaxOn
    ⟨_,single_simple i⟩ hc.continuousOn
  exact ⟨p,hp,fun _ hr => hm hr⟩

def toward (p : I → ℝ) (i : I) (t : ℝ) (j : I) : ℝ :=
  (1-t)*p j + if i = j then t else 0

theorem toward_simple (p : I → ℝ) (hp : p ∈ simplex I)
    (i : I) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : toward p i t ∈ simplex I := by
  constructor
  · intro j
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hp.1 j))
      (by split <;> simp [ht])
  · simp only [toward,sum_add_distrib,← mul_sum,hp.2,mul_one,sum_ite_eq,mem_univ,ite_true]
    ring

theorem toward_mean (p u : I → ℝ) (i : I) (t : ℝ) :
    (∑ j, toward p i t j * u j) = (1-t)*(∑ j, p j * u j) + t*u i := by
  simp only [toward,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,
    mem_univ,ite_true,mul_assoc,← mul_sum]

theorem spread_expansion (D : I → I → ℝ) (sym : ∀ i j, D i j = D j i)
    (p : I → ℝ) (i : I) (t : ℝ) :
    spread D (toward p i t) =
      (1-t)^2 * spread D p + 2*t*(1-t)*fieldAt D p i + t^2*D i i := by
  have h (j : I) : fieldAt D (toward p i t) j =
      (1-t)*fieldAt D p j + t*D i j := by
    unfold fieldAt
    rw [toward_mean,sym j i]
  unfold spread
  rw [toward_mean]
  simp only [h,mul_add,sum_add_distrib]
  have aux (u : I → ℝ) (s : ℝ) :
      (∑ j, p j * (s*u j)) = s*(∑ j, p j * u j) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [aux (fieldAt D p),aux (D i)]
  rw [show (∑ j, p j * D i j) = fieldAt D p i from rfl]
  ring

theorem field_unit (D : I → I → ℝ) (hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (p : I → ℝ) (hp : p ∈ simplex I) (i : I) :
    0 ≤ fieldAt D p i ∧ fieldAt D p i ≤ 1 := by
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg (hp.1 j) (hD i j).1
  · exact le_trans (sum_le_sum fun j _ => mul_le_of_le_one_right
      (hp.1 j) (hD i j).2) hp.2.le

theorem spread_stationary (D : I → I → ℝ) (sym : ∀ i j, D i j = D j i)
    (hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (v p : I → ℝ) (hp : p ∈ simplex I)
    (hm : ∀ r ∈ simplex I, potential D v r ≤ potential D v p) (i : I) :
    fieldAt D p i - v i ≤ spread D p - ∑ j, p j * v j := by
  by_contra! hc
  let gap := fieldAt D p i - v i - (spread D p - ∑ j, p j * v j)
  have hg : 0 < gap := sub_pos.mpr hc
  let t := min (gap/2) (1/2)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have hu : t ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have lt : t < gap := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have nn : 0 ≤ spread D p := sum_nonneg fun j _ =>
    mul_nonneg (hp.1 j) (field_unit D hD p hp j).1
  have coef : 0 ≤ spread D p - 2 * fieldAt D p i + D i i + 2 := by
    linarith [(field_unit D hD p hp i).2,(hD i i).1]
  have htst := hm _ (toward_simple p hp i ht.le hu)
  unfold potential at htst
  rw [toward_mean,spread_expansion D sym] at htst
  have lower := mul_nonneg (sq_nonneg t) coef
  have pos := mul_pos ht (sub_pos.mpr lt)
  unfold gap at pos
  linarith

theorem geometric_lottery [Nonempty I] (D : I → I → ℝ)
    (sym : ∀ i j, D i j = D j i) (hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (R : I → I → ℝ) (v : I → ℝ) (hR : ∀ i j, R i j ≤ v j + D i j) :
    ∃ p ∈ simplex I, ∀ i, (∑ j, p j * R i j) - v i ≤ spread D p := by
  obtain ⟨p,hp,hm⟩ := potential_max D v
  refine ⟨p,hp,fun i => ?_⟩
  have hb := sum_le_sum (s := univ)
    (fun j _ => mul_le_mul_of_nonneg_left (hR i j) (hp.1 j))
  simp only [mul_add,sum_add_distrib] at hb
  have hs := spread_stationary D sym hD v p hp hm i
  unfold fieldAt at hs
  linarith

theorem spread_witness [Nonempty I] (D : I → I → ℝ)
    (sym : ∀ i j, D i j = D j i) (hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) :
    ∃ p ∈ simplex I, (∀ r ∈ simplex I, spread D r ≤ spread D p) ∧
      (∀ i, fieldAt D p i ≤ spread D p) ∧
      (∀ i, 0 < p i → fieldAt D p i = spread D p) := by
  obtain ⟨p,hp,hm⟩ := potential_max D (fun _ => 0)
  have up (i : I) : fieldAt D p i ≤ spread D p := by
    simpa using spread_stationary D sym hD (fun _ => 0) p hp hm i
  refine ⟨p,hp,fun r hr => ?_,up,fun i hi => ?_⟩
  · simpa [potential] using hm r hr
  · have eq : (∑ j, p j * (spread D p - fieldAt D p j)) = 0 := by
      rw [show (∑ j, p j * (spread D p - fieldAt D p j)) =
          ∑ j, (p j * spread D p - p j * fieldAt D p j) from
          sum_congr rfl (fun _ _ => by ring),sum_sub_distrib,← sum_mul,hp.2,one_mul]
      exact sub_self _
    have hh := (sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hp.1 j) (sub_nonneg.mpr (up j)))).mp eq i (mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hi.ne')).symm

theorem spread_bound [Nonempty I] (D : I → I → ℝ) (hD : ∀ i j, D i j ≤ 1)
    (diag : ∀ i, D i i = 0) (p : I → ℝ) (hp : p ∈ simplex I) :
    spread D p ≤ 1 - 1/(Fintype.card I : ℝ) := by
  have hi (i : I) : fieldAt D p i ≤ 1 - p i := by
    have step (j : I) : p j * D i j ≤ p j - (if i = j then p j else 0) := by
      by_cases h : i = j
      · subst j
        simp [diag]
      · simpa [h] using mul_le_of_le_one_right (hp.1 j) (hD i j)
    have hh := sum_le_sum (s := univ) (fun j _ => step j)
    simpa [fieldAt,sum_sub_distrib,hp.2] using hh
  calc
    _ ≤ ∑ i, (p i - p i ^ 2) := sum_le_sum (fun i _ =>
      le_trans (mul_le_mul_of_nonneg_left (hi i) (hp.1 i)) (by exact le_of_eq (by ring)))
    _ ≤ _ := by rw [sum_sub_distrib,hp.2]; exact sub_le_sub_left (sum_square_lb p hp.2) _

end PairGeometry

section ChannelGeometry
variable {I : Type} [Fintype I]

def symmetricNoise (e : ℝ) (c b : I) : ℝ :=
  if c = b then 1-e else e/((Fintype.card I : ℝ)-1)

theorem one_exception (c : I) (x y : ℝ) :
    (∑ b, if c = b then x else y) = x + ((Fintype.card I : ℝ)-1)*y := by
  have id (b : I) : (if c = b then x else y) = (if c = b then x-y else 0) + y := by
    split <;> ring
  simp only [id,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem noise_nonneg (e : ℝ) (he : 0 ≤ e ∧ e ≤ 1)
    (hn : 1 < (Fintype.card I : ℝ)) (c b : I) : 0 ≤ symmetricNoise e c b := by
  unfold symmetricNoise
  split
  · exact sub_nonneg.mpr he.2
  · exact div_nonneg he.1 (sub_nonneg.mpr hn.le)

theorem noise_row (e : ℝ) (hn : 1 < (Fintype.card I : ℝ)) (c : I) :
    (∑ b, symmetricNoise e c b) = 1 := by
  rw [show (∑ b, symmetricNoise e c b) = _ from
    one_exception c (1-e) (e/((Fintype.card I : ℝ)-1))]
  rw [mul_div_cancel₀ _ (sub_pos.mpr hn).ne']
  ring

theorem noise_col (e : ℝ) (hn : 1 < (Fintype.card I : ℝ)) (b : I) :
    (∑ c, symmetricNoise e c b) = 1 := by
  rw [← noise_row e hn b]
  apply sum_congr rfl
  intro c _
  simp only [symmetricNoise,eq_comm]

theorem noise_diff (e f : ℝ) (hn : 1 < (Fintype.card I : ℝ)) (c : I) :
    (∑ b, |symmetricNoise e c b - symmetricNoise f c b|) = 2*|e-f| := by
  have h (b : I) : |symmetricNoise e c b - symmetricNoise f c b| =
      if c = b then |e-f| else |e-f|/((Fintype.card I : ℝ)-1) := by
    unfold symmetricNoise
    split
    · rw [show 1-e-(1-f) = -(e-f) by ring,abs_neg]
    · rw [← sub_div,abs_div,abs_of_pos (sub_pos.mpr hn)]
  simp only [h]
  rw [one_exception,mul_div_cancel₀ _ (sub_pos.mpr hn).ne']
  ring

theorem noise_mixture (D : I → I → ℝ) (sym : ∀ i j, D i j = D j i)
    (p : I → ℝ) (hp : p ∈ simplex I) (j c b : I) :
    (∑ i, p i * symmetricNoise (D i j) c b) = symmetricNoise (fieldAt D p j) c b := by
  have eq : (∑ i, p i * D i j) = fieldAt D p j :=
    sum_congr rfl (fun i _ => by rw [sym i j])
  by_cases h : c = b
  · simp only [symmetricNoise,h,ite_true,mul_sub,mul_one,sum_sub_distrib,hp.2,eq]
  · simp only [symmetricNoise,ite_eq_right h,div_eq_mul_inv,← mul_assoc,← sum_mul,eq]

theorem noise_mode (hn : 1 < (Fintype.card I : ℝ)) {e : ℝ}
    (he : e ≤ 1 - 1/(Fintype.card I : ℝ)) (c b : I) :
    symmetricNoise e c b ≤ 1-e := by
  unfold symmetricNoise
  split
  · exact le_rfl
  · rw [div_le_iff₀ (sub_pos.mpr hn)]
    have h := (div_le_iff₀ (show 0 < (Fintype.card I : ℝ) by linarith)).mp
      (show 1/(Fintype.card I : ℝ) ≤ 1-e by linarith)
    linarith

theorem minimax_noise (D : I → I → ℝ) (sym : ∀ i j, D i j = D j i)
    (hD : ∀ i j, D i j ≤ 1) (diag : ∀ i, D i i = 0)
    (hn : 1 < (Fintype.card I : ℝ)) (p : I → ℝ) (hp : p ∈ simplex I)
    (j : I) (hstat : fieldAt D p j = spread D p)
    (c : I) (u : I → ℝ) (hu : u ∈ simplex I) :
    (∑ i, p i * ∑ b, u b * symmetricNoise (D i j) c b) ≤ 1-spread D p := by
  let _i : Nonempty I := ⟨c⟩
  have he := spread_bound D hD diag p hp
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ b, u b * symmetricNoise (spread D p) c b := by
      apply sum_congr rfl
      intro b _
      rw [← hstat,← noise_mixture D sym p hp,mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ ∑ b, u b * (1-spread D p) :=
      sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (noise_mode hn he c b) (hu.1 b)
    _ = _ := by rw [← sum_mul,hu.2,one_mul]

end ChannelGeometry

section NonuniformTransfer
variable {I A B Z : Type} [Fintype I] [Nonempty I]
    [Fintype A] [Nonempty A] [Fintype B] [Fintype Z]

/-- Word budgets are allowed to depend on the pair. D must dominate the
    individually capped prefix values. A shortest-path tightening can also
    be applied separately by the triangle inequality on the risks. -/
theorem geometric_feedback (n : ℕ) (P : I → Word A n → Z → ℝ)
    (trees : I → Tree A B n) (obs : Z → Word B n) (loss : I → Z → ℝ)
    (hl : ∀ i z, 0 ≤ loss i z ∧ loss i z ≤ 1)
    (positive : ∀ i w z, 0 ≤ P i w z)
    (normal : ∀ i j, (∑ z, P i (route n (trees j) (obs z)) z) = 1)
    (d : I → I → Word A n → ℝ) (hd : ∀ i j w, tv (P i w) (P j w) ≤ d i j w)
    (D : I → I → ℝ) (sym : ∀ i j, D i j = D j i)
    (hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (upper : ∀ i j, min 1 (cap (Fintype.card B) n 1 (d i j)) ≤ D i j) :
    let R := fun i j => ∑ z, P i (route n (trees j) (obs z)) z * loss j z
    ∃ p ∈ simplex I, ∀ i, (∑ j, p j * R i j) - R i i ≤ spread D p := by
  intro R
  apply geometric_lottery D sym hD
  intro i j
  have hdiff : R i j - R j j ≤ cap (Fintype.card B) n 1 (d i j) :=
    adaptive_bound n (P i) (P j) (trees j) obs (loss j) (hl j) (d i j) (hd i j)
  have h0 : 0 ≤ R j j := sum_nonneg fun z _ => mul_nonneg (positive _ _ _) (hl _ z).1
  have h1 : R i j ≤ 1 := by
    apply le_trans _ (normal i j).le
    exact sum_le_sum fun z _ => mul_le_of_le_one_right (positive _ _ _) (hl _ z).2
  have hh := le_trans (le_min (show R i j - R j j ≤ 1 by linarith) hdiff) (upper i j)
  linarith

theorem open_allowance {a b e f c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (h : |e-f| ≤ min 1 (c * b)) : (a/c) * |e-f| ≤ a*b := by
  calc
    _ ≤ (a/c) * (c*b) :=
      mul_le_mul_of_nonneg_left (le_trans h (min_le_right _ _)) (div_nonneg ha hc.le)
    _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']

end NonuniformTransfer
end Active

#print axioms Active.potential_max
#print axioms Active.toward_simple
#print axioms Active.toward_mean
#print axioms Active.spread_expansion
#print axioms Active.field_unit
#print axioms Active.spread_stationary
#print axioms Active.geometric_lottery
#print axioms Active.spread_witness
#print axioms Active.spread_bound
#print axioms Active.one_exception
#print axioms Active.noise_nonneg
#print axioms Active.noise_row
#print axioms Active.noise_col
#print axioms Active.noise_diff
#print axioms Active.noise_mixture
#print axioms Active.noise_mode
#print axioms Active.minimax_noise
#print axioms Active.geometric_feedback
#print axioms Active.open_allowance
