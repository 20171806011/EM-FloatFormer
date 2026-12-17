import Packing

/- Spaced rows in a shared future block.  No interval, threshold, or
independently randomized decoder is presumed in this deterministic inequality. -/
noncomputable section
namespace ThresholdGrid
open Finset

def separated (X : Finset ℕ) (h : ℕ) :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → h ≤ gap x y

theorem gap_triangle (x y z : ℕ) : gap x y ≤ gap x z + gap y z := by
  unfold gap
  omega

theorem grid_sep (P h r : ℕ) :
    separated ((range P).image fun k => k*h+r) h := by
  intro x hx y hy hxy
  rcases mem_image.mp hx with ⟨i,_,rfl⟩
  rcases mem_image.mp hy with ⟨j,_,rfl⟩
  by_cases hlt : i<j
  · have hm := Nat.mul_le_mul_right h (show i+1≤j by omega)
    rw [Nat.succ_mul] at hm
    unfold gap
    omega
  · have hj : j < i := by
      have hne : i≠j := by rintro rfl; contradiction
      omega
    have hm := Nat.mul_le_mul_right h (show j+1 ≤ i by omega)
    rw [Nat.succ_mul] at hm
    unfold gap
    omega

theorem few_close {X : Finset ℕ} {h m : ℕ} (sep : separated X h)
    (enc center : ℕ → ℕ) (he : ∀ x ∈ X, enc x < m) :
    (X.filter (fun x => 2*gap x (center (enc x)) < h)).card ≤ m := by
  rw [←card_range m]
  apply card_le_card_of_injOn enc
  · intro x hx
    exact mem_range.mpr (he _ (mem_filter.mp hx).1)
  · intro x hx y hy hxy
    obtain ⟨hx',hg⟩ := mem_filter.mp hx
    obtain ⟨hy',hg'⟩ := mem_filter.mp hy
    by_contra hne
    have hlow := sep x hx' y hy' hne
    have ht := gap_triangle x y (center (enc y))
    rw [hxy] at hg
    omega

theorem separated_rows {X : Finset ℕ} {h m : ℕ} {g : ℕ → ℝ}
    (hg : Monotone g) (hn : ∀ i, 0 ≤ g i) (sep : separated X h)
    (enc : ℕ → ℕ) (dec : ℕ → Finset ℕ) (he : ∀ x ∈ X, enc x < m) :
    ((X.card-m : ℕ):ℝ) * cumulative g ((h+1)/2) ≤ ∑ x ∈ X, rowLoss g x (dec (enc x)) := by
  let center := fun l => (dec l).card
  let d := fun x => gap x (center (enc x))
  let bad := X.filter (fun x => ¬2*d x<h)
  have hcount := @card_filter_add_card_filter_not ℕ X (fun x => 2*d x < h) _ _
  have hclose : (X.filter (fun x => 2*d x<h)).card ≤ m := few_close sep enc center he
  have hfar : X.card-m ≤ bad.card := by unfold bad; omega
  have hp : ∀ j, 0 ≤ cumulative g j := fun j => sum_nonneg fun k _ => hn k
  calc
    _ ≤ (bad.card:ℝ) * cumulative g ((h+1)/2) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfar) (hp _)
    _ = ∑ _x ∈ bad, cumulative g ((h+1)/2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ bad, cumulative g (d x) := by
      apply sum_le_sum
      intro x hx
      have hbad : ¬2*d x<h := (mem_filter.mp hx).2
      exact cumulative_mono hn (by omega)
    _ ≤ ∑ x ∈ X, cumulative g (d x) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hp _)
    _ ≤ _ := sum_le_sum (fun x _ => row_lower hg hn x (dec (enc x)))

theorem separated_quadratic {X : Finset ℕ} {h m : ℕ} {r : ℝ}
    (hr : 1 ≤ r) (sep : separated X h)
    (enc : ℕ → ℕ) (dec : ℕ → Finset ℕ) (he : ∀ x ∈ X, enc x < m) :
    ((X.card-m : ℕ):ℝ) * ((h:ℝ)^2 / 4 * (r-1)) ≤
      ∑ x ∈ X, rowLoss (increment r) x (dec (enc x)) := by
  apply le_trans _ (separated_rows (inc_mono hr) (inc_nonnegative hr) sep enc dec he)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (quadratic_floor hr _)
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hr)
  have hh : (h:ℝ) ≤ 2*(((h+1)/2:ℕ):ℝ) := by
    exact_mod_cast (show h ≤ 2*((h+1)/2) by omega)
  nlinarith

theorem conflict (x y : ℕ) (h : x<y) (S : Finset ℕ) :
    ∃ j, x ≤ j ∧ j < y ∧
      ((j ∈ S ∧ y-x ≤ 2*(j-x)+2) ∨ (j ∉ S ∧ y-x ≤ 2*(y-1-j)+2)) := by
  refine ⟨(x+y-1)/2,by omega,by omega,?_⟩
  by_cases hm : (x+y-1)/2 ∈ S
  · exact Or.inl ⟨hm,by omega⟩
  · exact Or.inr ⟨hm,by omega⟩

theorem wide_pair {X : Finset ℕ} {h m : ℕ} (sep : separated X h)
    (enc : ℕ → ℕ) (he : ∀ x ∈ X, enc x < m) (hc : m < X.card) :
    ∃ x ∈ X, ∃ y ∈ X, x < y ∧ h ≤ y - x ∧ enc x = enc y := by
  by_contra! hn
  have hh : X.card ≤ m := by
    rw [←card_range m]
    apply card_le_card_of_injOn enc
    · intro x hx
      exact mem_range.mpr (he x hx)
    intro x hx y hy heq
    rcases lt_trichotomy x y with hy' | he' | hx'
    · have hh := sep x hx y hy hy'.ne
      unfold gap at hh
      exact False.elim (hn x hx y hy hy' (by omega) heq)
    · exact he'
    · have hh := sep x hx y hy hx'.ne'
      unfold gap at hh
      exact False.elim (hn y hy x hx hx' (by omega) heq.symm)
  omega

theorem width_path {X : Finset ℕ} {h m : ℕ} (sep : separated X h)
    (enc : ℕ → ℕ) (dec : ℕ → Finset ℕ) (he : ∀ x ∈ X, enc x < m) (hc : m < X.card) :
    ∃ x ∈ X, ∃ y ∈ X, ∃ j, x ≤ j ∧ j < y ∧
      ((j ∈ dec (enc x) ∧ h ≤ 2*(j-x)+2) ∨
       (j ∉ dec (enc y) ∧ h ≤ 2*(y-1-j)+2)) := by
  obtain ⟨x,hx,y,hy,hlt,hgap,heq⟩ := wide_pair sep enc he hc
  obtain ⟨j,hxj,hjy,hc'⟩ := conflict x y hlt (dec (enc x))
  refine ⟨x,hx,y,hy,j,hxj,hjy,?_⟩
  rcases hc' with ⟨hm,hm'⟩ | ⟨hm,hm'⟩
  · exact Or.inl ⟨hm,hgap.trans hm'⟩
  · exact Or.inr ⟨heq ▸ hm,hgap.trans hm'⟩

end ThresholdGrid
