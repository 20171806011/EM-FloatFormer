import Spread
/- The pathwise randomized converse: the coarse split points in one
dyadic annulus are separated multiples, and only two can meet that annulus.
Also the elementary one-message decoding inequality for each fixed coin tape. -/
noncomputable section
namespace ReplayPath
open Finset ThresholdGrid

theorem midpoint_odd {x j h : ℕ} (hh : 0 < h) :
    h*(gap (2*x+1) (2*j)) ≤
      2 * gap (2*(x*h)) (2*((j-1)*h+(h-1)/2)+1) ∨ j=0 := by
  by_cases hj : j=0
  · exact Or.inr hj
  left
  have hm : (j-1)*h + h = j*h := by
    rw [←Nat.succ_mul,show (j-1).succ=j by omega]
  unfold gap
  rw [Nat.mul_add, Nat.mul_sub, Nat.mul_sub]
  simp only [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm h 2]
  rw [Nat.mul_assoc,Nat.mul_comm h x,Nat.mul_assoc 2 h j,Nat.mul_comm h j]
  simp only [Nat.mul_assoc]
  omega

theorem multiple_spacing {x y d : ℕ} (hx : d ∣ x) (hy : d ∣ y) (hxy : x<y) :
    x+d ≤ y := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  have hlt : u<v := by
    by_contra! hh
    exact Nat.not_le.mpr hxy (Nat.mul_le_mul_left d hh)
  have ht := Nat.mul_le_mul_left d (show u+1 ≤ v by omega)
  rw [Nat.mul_add,Nat.mul_one] at ht
  exact ht

theorem at_most_two {S : Finset ℕ} {x d : ℕ}
    (mult : ∀ j ∈ S, d ∣ j) (near : ∀ j ∈ S, gap (2*x+1) (2*j) < 2*d) :
    S.card ≤ 2 := by
  let side := fun j : ℕ => decide (x<j)
  have hs : S.card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn side
    · intro j _
      exact mem_univ _
    · intro i hi j hj he
      simp only [side,decide_eq_decide] at he
      have hi' := near i hi
      have hj' := near j hj
      unfold gap at hi' hj'
      rcases lt_trichotomy i j with hh | hh | hh
      · have := multiple_spacing (mult i hi) (mult j hj) hh
        omega
      · exact hh
      · have := multiple_spacing (mult j hj) (mult i hi) hh
        omega
  simpa using hs

theorem level_card {S : Finset ℕ} {x : ℕ} (u : ℕ)
    (scale : ∀ j ∈ S, ∃ t, 2^t ∣ j ∧ gap (2*x+1) (2*j) < 2^(t+1)) :
    (S.filter (fun j => 2^u ≤ gap (2*x+1) (2*j) ∧
      gap (2*x+1) (2*j)<2^(u+1))).card ≤ 2 := by
  apply at_most_two (x:=x) (d:=2^u)
  · intro j hj
    obtain ⟨hj',hh,_⟩ := mem_filter.mp hj
    obtain ⟨t,hm,hd⟩ := scale j hj'
    have h : u ≤ t := by
      by_contra! hlt
      have h' := Nat.pow_le_pow_right (show 0<2 by norm_num) (show t+1≤u by omega)
      omega
    exact dvd_trans (pow_dvd_pow 2 h) hm
  · intro j hj
    rw [←pow_succ']
    exact (mem_filter.mp hj).2.2

theorem good_rows {P m : ℕ} (enc dec : ℕ → ℕ) (he : ∀ x < P, enc x < m) :
    ((range P).filter fun x => dec (enc x) = x).card ≤ m := by
  rw [←card_range m]
  apply card_le_card_of_injOn enc
  · intro x hx
    exact mem_range.mpr (he _ (mem_range.mp (mem_filter.mp hx).1))
  intro x hx y hy heq
  obtain ⟨_,hh⟩ := mem_filter.mp hx
  obtain ⟨_,hh'⟩ := mem_filter.mp hy
  rw [←hh,←hh',heq]

theorem averaged_rows {C : Type} [Fintype C] {P m : ℕ}
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (hu : ∑ c, w c=1)
    (enc dec : C → ℕ → ℕ) (he : ∀ c, ∀ x < P, enc c x < m)
    (s : ℝ) (h : ∀ x < P, s ≤ ∑ c, if dec c (enc c x) = x then w c else 0) :
    (P:ℝ)*s ≤ m := by
  calc
    _ = ∑ _x ∈ range P, s := by rw [sum_const,nsmul_eq_mul,card_range]
    _ ≤ ∑ x ∈ range P, ∑ c, if dec c (enc c x) = x then w c else 0 :=
      sum_le_sum fun x hx => h x (mem_range.mp hx)
    _ ≤ ∑ c, (m:ℝ)*w c := by
      rw [sum_comm]
      apply sum_le_sum
      intro c _
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (good_rows _ _ (he c))) (hw c)
    _ = _ := by rw [←mul_sum,hu,mul_one]

end ReplayPath
