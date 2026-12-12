import PrefixCapacity

open Finset
noncomputable section
namespace Active

open scoped Classical

section Cell
variable {I : Type} [Fintype I] [Nonempty I]

theorem fill_level (v : I → ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ t : ℝ, (∑ i, max (t - v i) 0) = g := by
  let cost (S : Finset I) := (g + ∑ i ∈ S, v i) / S.card
  let pool := (univ : Finset I).powerset.filter (fun S => S.Nonempty)
  have all (S : Finset I) (hS : S.Nonempty) : S ∈ pool :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hS⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image pool cost ⟨univ,all _ univ_nonempty⟩
  have hS0 := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr (mem_filter.mp hS).2)
  let t := cost S
  have eq : t * S.card = g + ∑ i ∈ S, v i :=
    div_mul_cancel₀ _ hS0.ne'
  have upper (U : Finset I) : ∑ i ∈ U, (t - v i) ≤ g := by
    by_cases hU : U.Nonempty
    · have hu : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hU)
      have h := (le_div_iff₀ hu).mp (hmin U (all U hU))
      change t * U.card ≤ _ at h
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hU, sum_empty]; exact hg.le
  refine ⟨t,le_antisymm ?_ ?_⟩
  · have h := upper (univ.filter (fun i => 0 < t - v i))
    rw [sum_filter] at h
    refine le_trans (sum_le_sum fun i _ => ?_) h
    split
    · next hp => exact (max_eq_left hp.le).le
    · next hp => exact (max_eq_right (le_of_not_gt hp)).le
  · calc
      g = ∑ i ∈ S, (t - v i) := by
        rw [sum_sub_distrib,sum_const,nsmul_eq_mul]; linarith
      _ ≤ ∑ i ∈ S, max (t - v i) 0 := sum_le_sum (fun _ _ => le_max_left _ _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => le_max_right _ _)

theorem fill_distribution (v : I → ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ (p : I → ℝ) (t : ℝ), (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, t ≤ v i + g * p i) ∧ ∀ i, p i * (v i + g * p i) = p i * t := by
  obtain ⟨t, ht⟩ := fill_level v hg
  let p (i : I) := max (t - v i) 0 / g
  have pp (i : I) : g * p i = max (t - v i) 0 := mul_div_cancel₀ _ hg.ne'
  refine ⟨p,t,fun i => div_nonneg (le_max_right _ _) hg.le, ?_, ?_, ?_⟩
  · simp only [p,div_eq_mul_inv,← sum_mul,ht]
    exact mul_inv_cancel₀ hg.ne'
  · intro i
    rw [pp]
    linarith [le_max_left (t - v i) 0]
  · intro i
    rw [pp]
    rcases le_total 0 (t - v i) with hl | hl
    · rw [max_eq_left hl]; ring
    · simp [p,max_eq_right hl]

theorem sum_square_lb (p : I → ℝ) (hp : (∑ i, p i) = 1) :
    1 / (Fintype.card I : ℝ) ≤ ∑ i, p i ^ 2 := by
  let n : ℝ := Fintype.card I
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have h (i : I) : 2 * p i - 1 / n ≤ n * p i ^ 2 := by
    apply (mul_le_mul_iff_right₀ hn).mp
    rw [mul_sub, mul_div_cancel₀ _ hn.ne']
    nlinarith [sq_nonneg (n * p i - 1)]
  have ht := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib,← mul_sum, hp, sum_const,card_univ,nsmul_eq_mul,← mul_sum] at ht
  change 2 * 1 - n * (1 / n) ≤ _ at ht
  rw [mul_div_cancel₀ _ hn.ne'] at ht
  exact (div_le_iff₀ hn).mpr (by linarith)


/-- A common lottery over the specialists. No common informed value is assumed. -/
theorem cell_lottery (v : I → ℝ) (r : I → I → ℝ) (g : ℝ)
    (hg : 0 ≤ g) (diagonal : ∀ i, r i i ≤ v i)
    (transfer : ∀ i j, r i j ≤ v j + g) :
    ∃ p : I → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      ∀ i, (∑ j, p j * r i j) - v i ≤ g * (1 - 1 / (Fintype.card I : ℝ)) := by
  rcases hg.eq_or_lt with h | h
  · subst g
    obtain ⟨j,_,hm⟩ := exists_min_image univ v univ_nonempty
    refine ⟨fun k => if k = j then 1 else 0,fun k => by by_cases hk : k = j <;> simp [hk],by simp,?_⟩
    intro i
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, sub_nonpos]
    linarith [transfer i j,hm i (mem_univ i)]
  obtain ⟨p,t,hp,hs,ht,he⟩ := fill_distribution v h
  have hv : (∑ j, p j * v j) + g * (∑ j, p j ^ 2) = t := by
    calc
      _ = ∑ j, p j * (v j + g * p j) := by
        rw [mul_sum,← sum_add_distrib]
        exact sum_congr rfl (fun i _ => by ring)
      _ = ∑ j, p j * t := sum_congr rfl (fun j _ => he j)
      _ = t := by rw [← sum_mul,hs,one_mul]
  refine ⟨p,hp,hs,?_⟩
  intro i
  have hr (j : I) : p j * r i j ≤
      p j * v j + p j * g - (if j = i then p j * g else 0) := by
    by_cases hj : j = i
    · subst j
      simp only [ite_true,add_sub_cancel_right]
      exact mul_le_mul_of_nonneg_left (diagonal i) (hp i)
    · rw [ite_eq_right hj,sub_zero,← mul_add]
      exact mul_le_mul_of_nonneg_left (transfer i j) (hp j)
  have hsum := sum_le_sum (s := univ) (fun j _ => hr j)
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,hs,one_mul,sum_ite_eq',ite_eq_left (mem_univ i)] at hsum
  linarith [ht i, mul_le_mul_of_nonneg_left (sum_square_lb p hs) hg]

end Cell


section Synthesis
variable {I A B Z : Type} [Fintype I] [Nonempty I]
    [Fintype A] [Nonempty A] [Fintype B] [Fintype Z]

/-- Compress a family of specialists with an open-loop joint-law certificate.
    `normal` is precisely the total-mass condition for the selected feedback rows. -/
theorem adaptive_cell (n : ℕ) (P : I → Word A n → Z → ℝ)
    (trees : I → Tree A B n) (obs : Z → Word B n) (loss : I → Z → ℝ)
    (hl : ∀ i z, 0 ≤ loss i z ∧ loss i z ≤ 1)
    (positive : ∀ i w z, 0 ≤ P i w z)
    (normal : ∀ i j, (∑ z, P i (route n (trees j) (obs z)) z) = 1)
    (d : Word A n → ℝ) (hd : ∀ i j w, tv (P i w) (P j w) ≤ d w) :
    let R := fun i j => ∑ z, P i (route n (trees j) (obs z)) z * loss j z
    let g := min 1 (cap (Fintype.card B) n 1 d)
    ∃ p : I → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      ∀ i, (∑ j, p j * R i j) - R i i ≤ g * (1 - 1 / (Fintype.card I : ℝ)) := by
  intro R g
  have hdiff (i j : I) : R i j - R j j ≤ cap (Fintype.card B) n 1 d :=
    adaptive_bound n (P i) (P j) (trees j) obs (loss j) (hl j) d (hd i j)
  have h0 (i j : I) : 0 ≤ R i j :=
    sum_nonneg fun z _ => mul_nonneg (positive _ _ _) (hl _ z).1
  have h1 (i j : I) : R i j ≤ 1 := by
    apply le_trans _ (normal i j).le
    exact sum_le_sum fun z _ => mul_le_of_le_one_right (positive _ _ _) (hl _ z).2
  obtain ⟨x⟩ := (inferInstance : Nonempty I)
  have hg : 0 ≤ g := le_min zero_le_one (by linarith [hdiff x x])
  apply cell_lottery (fun i => R i i) R g hg (fun _ => le_rfl)
  intro i j
  rw [add_comm]
  apply sub_le_iff_le_add.mp
  exact le_min (by linarith [h1 i j, h0 j j]) (hdiff i j)

end Synthesis

end Active

#print axioms Active.fill_level
#print axioms Active.fill_distribution
#print axioms Active.sum_square_lb
#print axioms Active.cell_lottery
#print axioms Active.adaptive_cell
