import Std
namespace M3Degree

/-- A finite partition with at most k cells has a cell at least as heavy
as its total weight divided by k, in multiplied-through form. -/
theorem select_bucket (w : List Nat) (hw : w ≠ []) :
    ∃ e ∈ w, w.sum ≤ w.length * e := by
  have go (xs : List Nat) (a : Nat) :
      ∃ e ∈ a :: xs, a + xs.sum ≤ (xs.length + 1) * e := by
    induction xs generalizing a with
    | nil => exact ⟨a, by simp, by simp⟩
    | cons b xs ih =>
      obtain ⟨e, he, h⟩ := ih b
      by_cases ha : a ≤ e
      · exact ⟨e, List.mem_cons_of_mem _ he, by simp only [List.sum_cons, List.length_cons]; grind⟩
      · have h' := Nat.mul_le_mul_left (xs.length+1) (Nat.le_of_not_ge ha)
        exact ⟨a, by simp, by simp only [List.sum_cons, List.length_cons]; grind⟩
  cases w with
  | nil => contradiction
  | cons a xs => exact go xs a

/-- Sum of the original degrees of a dyadic bucket bounds each induced
degree times its number of participating vertices. -/
theorem degree_of_bucket (orig : List Nat) (k d E : Nat)
    (hl : ∀ x ∈ orig, k ≤ x) (hd : d ≤ 2*k) (hs : orig.sum ≤ E) :
    d * orig.length ≤ 2*E := by
  have allLower (xs : List Nat) (hh : ∀ x ∈ xs, k ≤ x) :
      k*xs.length ≤ xs.sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have ha := hh a (by simp)
      have ht := ih (by intro x h; exact hh x (by simp [h]))
      simp only [List.length_cons, List.sum_cons]
      grind
  have h₁ := allLower orig hl
  have h₂ := Nat.mul_le_mul_right orig.length hd
  grind

/-- Ordered four-walk Cauchy lower bound and a geometric upper bound
after squaring. Cancellation is justified by the nonempty edge set. -/
theorem walk_to_six (e I J R C n D : Nat) (he : 0 < e)
    (lo : e^4 ≤ R*(I*J)^2) (hi : R^2 ≤ C*e^2*n*D) :
    e^6 ≤ C*n*D*(I*J)^4 := by
  have h₁ := Nat.pow_le_pow_left lo 2
  have h₂ := Nat.mul_le_mul_right ((I*J)^4) hi
  apply Nat.le_of_mul_le_mul_left (c := e^2) _ (by exact Nat.pow_pos he)
  grind

/-- The smaller count cancels a factor from the product of the fourth
powers of the two vertex counts. -/
theorem min_count (I J A : Nat) (hi : I ≤ A) (hj : J ≤ A) :
    (I*J)^4 ≤ min I J * A^7 := by
  rcases Nat.le_total I J with h | h
  · rw [Nat.min_eq_left h]
    have h₁ := Nat.pow_le_pow_left hi 3
    have h₂ := Nat.pow_le_pow_left hj 4
    have h₃ := Nat.mul_le_mul_left I (Nat.mul_le_mul h₁ h₂)
    grind
  · rw [Nat.min_eq_right h]
    have h₁ := Nat.pow_le_pow_left hi 4
    have h₂ := Nat.pow_le_pow_left hj 3
    have h₃ := Nat.mul_le_mul_left J (Nat.mul_le_mul h₁ h₂)
    grind

/-- Polynomial form of the 3/7 density saving. K bounds the loss in the
number of edges when choosing a pair of buckets (K = B² in the proof). -/
theorem band_power (e E I J D n A C K T : Nat)
    (he : 0 < e) (hij : 0 < min I J)
    (hsix : e^6 ≤ C*n*D*(I*J)^4)
    (hdeg : D*min I J ≤ 2*K*e) (hI : I ≤ A) (hJ : J ≤ A)
    (hsel : E ≤ K*e) (hfar : E ≤ T*n) :
    E^7 ≤ 2*C*K^6*T^2*n^3*A^7 := by
  have h₁ := Nat.mul_le_mul_right (min I J) hsix
  have h₂ := Nat.mul_le_mul_left (C*n*(I*J)^4) hdeg
  have h₃ := Nat.mul_le_mul_left (2*C*n*K*e) (min_count I J A hI hJ)
  have hfour : e^5 ≤ 2*C*n*K*A^7 := by
    apply Nat.le_of_mul_le_mul_right (c := min I J) _ hij
    apply Nat.le_of_mul_le_mul_left (c := e) _ he
    grind
  have h₄ := Nat.pow_le_pow_left hsel 5
  have h₅ := Nat.mul_le_mul_left (K^5) hfour
  have h₆ := Nat.pow_le_pow_left hfar 2
  have hseven := Nat.mul_le_mul (Nat.le_trans h₄ (by grind : (K*e)^5 ≤ K^5*(2*C*n*K*A^7))) h₆
  grind

#print axioms select_bucket
#print axioms degree_of_bucket
#print axioms walk_to_six
#print axioms min_count
#print axioms band_power
end M3Degree
