import Late

/- Restricted random linear design: for each nonzero difference there is a cut
   on which its probe shifts vanish. Count only competitors crossing the
   threshold, then select ONE design simultaneously good for every word. -/
noncomputable section
namespace LateEvidence

open Finset

variable {Z W D J : Type} [Fintype Z] [Fintype W] [Fintype D] [Fintype J]
  [DecidableEq J]

theorem threshold_count {A : Type} [Fintype A] (trace hit : A → ℝ)
    (c β η : ℝ) (hβ : 0 < β)
    (hl : ∀ a, β * (c * hit a) ≤ trace a) (ht : ∑ a, trace a ≤ β * η) :
    c * ∑ a, hit a ≤ η := by
  apply le_of_mul_le_mul_left _ hβ
  rw [mul_sum,mul_sum]
  exact le_trans (sum_le_sum fun a _ => hl a) ht

def group (tag : D → J) (j : J) := univ.filter fun d => tag d = j

theorem cut_union (tag : D → J) (c : J → ℝ) (η : ℝ)
    (hit : W → D → ℝ)
    (hg : ∀ j, ((group tag j).card : ℝ) ≤ c j)
    (hr : ∀ d, c (tag d) * ∑ w, hit w d ≤ η)
    (hη : 0 ≤ η) :
    ∑ w, ∑ d, hit w d ≤ size J * η := by
  rw [sum_comm]
  let t (j : J) := ∑ d ∈ group tag j, ∑ w, hit w d
  have hpart : (∑ d, ∑ w, hit w d) = ∑ j, t j := by
    unfold t group
    simp only [sum_filter]
    rw [sum_comm (s:=univ) (t:=univ) (f := fun j d => if tag d = j then ∑ w, hit w d else 0)]
    simp
  have one (j : J) : t j ≤ η := by
    rcases (group tag j).eq_empty_or_nonempty with he|he
    · simpa [t,he] using hη
    have hc : 0 < c j := lt_of_lt_of_le (Nat.cast_pos.mpr (card_pos.mpr he)) (hg j)
    apply le_of_mul_le_mul_left _ hc
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hg j) hη)
    unfold t
    rw [mul_sum]
    calc
      _ ≤ ∑ _d ∈ group tag j, η := by
        apply sum_le_sum
        intro d hd
        have hj := (mem_filter.mp hd).2
        rw [←hj]
        exact hr d
      _ = _ := by simp
  rw [hpart]
  refine le_trans (sum_le_sum (s:=univ) fun j _ => one j) ?_
  simp [size]

theorem weighted_selection {A : Type} [Fintype A] [Nonempty A] (P : Z → ℝ)
    (risk : A → Z → ℝ) (δ : ℝ) (hp : ∀ z, 0 ≤ P z) (hm : ∑ z, P z = 1)
    (hr : ∀ z, ∑ a, risk a z ≤ size A * δ) :
    ∃ a, ∑ z, P z * risk a z ≤ δ := by
  have avg : (∑ a, ∑ z, P z * risk a z) ≤ size A * δ := by
    rw [sum_comm]
    calc
      _ ≤ ∑ z, P z * (size A * δ) := by
        apply sum_le_sum
        intro z _
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (hr z) (hp z)
      _ = _ := by rw [←sum_mul,hm,one_mul]
  by_contra! hc
  have hbad := sum_lt_sum_of_nonempty (univ_nonempty (α := A))
    (f:=fun _ => δ) (g:=fun a => ∑ z, P z * risk a z) (fun a _ => hc a)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hbad
  exact (not_lt.mpr avg) hbad

theorem joint_packing [Nonempty W] (tag : D → J) (c : J → ℝ) (η : ℝ)
    (P : Z → ℝ) (hit : W → Z → D → ℝ)
    (hg : ∀ j, ((group tag j).card : ℝ) ≤ c j)
    (hr : ∀ z d, c (tag d) * ∑ w, hit w z d ≤ size W * η)
    (hη : 0 ≤ η) (hp : ∀ z, 0 ≤ P z) (hm : ∑ z, P z = 1) :
    ∃ w, ∑ z, P z * (∑ d, hit w z d) ≤ size J * η := by
  apply weighted_selection P (fun w z => ∑ d, hit w z d) (size J * η) hp hm
  intro z
  rw [mul_left_comm]
  exact cut_union tag c (size W * η) (fun w d => hit w z d)
    hg (hr z) (mul_nonneg (positive_size W).le hη)

theorem packet_score (P clean corruption actual : Z → ℝ)
    (δ : ℝ) (hp : ∀ z, 0 ≤ P z)
    (hgood : ∑ z, P z * corruption z ≤ δ)
    (hpoint : ∀ z, clean z - 2 * corruption z ≤ actual z) :
    (∑ z, P z * clean z) - 2 * δ ≤ ∑ z, P z * actual z := by
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hgood
    (by norm_num : (0:ℝ) ≤ 2)) _) ?_
  rw [mul_sum,←sum_sub_distrib]
  exact sum_le_sum fun z _ => by
    rw [mul_left_comm 2 (P z), ←mul_sub]
    exact mul_le_mul_of_nonneg_left (hpoint z) (hp z)

end LateEvidence

