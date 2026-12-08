import Lean
namespace Sharp

def indicator (p : Bool) : Nat := if p then 1 else 0

def bsum (bs : List Bool) : Nat := (bs.map indicator).sum

theorem bsum_le_length (bs : List Bool) : bsum bs ≤ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [bsum, List.map_cons, List.sum_cons, indicator,
                           Bool.false_eq_true, Bool.true_eq, if_false, if_true, List.length_cons] at * <;> omega

theorem bsum_zero_or_positive (bs : List Bool) : bs.any id = true → 0 < bsum bs := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    cases b <;> simp_all [bsum, indicator] <;> omega

theorem bsum_full (bs : List Bool) : bs.all id = true → bsum bs = bs.length := by
  induction bs with
  | nil => simp [bsum]
  | cons b bs ih =>
    cases b <;> simp_all [bsum, indicator, Nat.add_comm]

-- The union charges one incidence, and all-fault rows pay the extra m-1.
theorem incidence (bs : List Bool) :
    indicator (bs.any id) + (bs.length - 1) * indicator (bs.all id) ≤ bsum bs := by
  cases he : bs.all id with
  | false =>
    cases hu : bs.any id
    · simp [indicator]
    · simpa [indicator] using bsum_zero_or_positive bs hu
  | true =>
    have h := bsum_full bs he
    cases bs with
    | nil => decide
    | cons b rest =>
      cases b
      · simp at he
      · simp only [List.any_cons, id_eq, Bool.true_or, indicator, if_true,
                   Nat.mul_one, List.length_cons] at *
        omega

-- Lift the pointwise incidence inequality to every finite count distribution.
theorem weighted_incidence (xs : List (Nat × List Bool)) (k : Nat)
    (h : ∀ r ∈ xs, r.2.length - 1 = k) :
    (xs.map (fun r => r.1 * indicator (r.2.any id))).sum +
      k * (xs.map (fun r => r.1 * indicator (r.2.all id))).sum
      ≤ (xs.map (fun r => r.1 * bsum r.2)).sum := by
  induction xs with
  | nil => simp
  | cons r rest ih =>
    have hh := h r (by simp)
    have hv := incidence r.2
    rw [hh] at hv
    have hn := Nat.mul_le_mul_left r.1 hv
    have ht := ih (by intro z hz; exact h z (by simp [hz]))
    simp only [Nat.mul_add, Nat.mul_assoc] at hn
    have hs : k * (r.1 * indicator (r.2.all id)) = r.1 * (k * indicator (r.2.all id)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm k r.1, Nat.mul_assoc]
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    rw [hs]
    omega

theorem one_flip (e f : Int) : f - (e-f) = 2*f-e := by omega

theorem disjoint_peak (e s : Int) (h : s ≤ e) : s-e ≤ 0 := by omega

theorem right_monotone (e f s : Int) (h : e ≤ f) : s-f ≤ s-e := by omega

theorem union_upper (e u c s k : Int)
    (hu : u ≤ e) (hinc : u + k*c ≤ s) (hk : 1 ≤ k) (hc : 0 ≤ c) :
    c + u - e ≤ c ∧ c + u - e ≤ s-e := by
  have hj : (1 : Int)*c ≤ k*c := Int.mul_le_mul_of_nonneg_right hk hc
  simp at hj
  omega

theorem intersection_bound (e u c s k : Int)
    (hu : u ≤ e) (hinc : u + k*c ≤ s) (hk : 1 ≤ k) :
    k*(c+u-e) ≤ s-e := by
  have hz : (k-1)*(u-e) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.one_mul] at hz ⊢
  omega

theorem sum_min_mono (xs : List Int) {e f : Int} (h : e ≤ f) :
    (xs.map (min e)).sum ≤ (xs.map (min f)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hm : min e x ≤ min f x := Int.le_min.mpr ⟨Int.le_trans (Int.min_le_left e x) h, Int.min_le_right e x⟩
    simp only [List.map_cons, List.sum_cons]
    omega

-- On the left of a largest margin, one clipped term cancels the -e.
theorem left_monotone (xs : List Int) {e f qmax : Int} (h : e ≤ f) (hf : f ≤ qmax) :
    (min e qmax + (xs.map (min e)).sum) - e ≤
    (min f qmax + (xs.map (min f)).sum) - f := by
  have he : e ≤ qmax := by omega
  rw [Int.min_eq_left he, Int.min_eq_left hf]
  have hs := sum_min_mono xs h
  omega

-- Integer example probabilities are joint masses over 20.
theorem opposite_sign_same_marginals :
    let shared := 6
    let one := 5
    let common := 1
    let noneA := 0
    let noneB := 10
    common + one = shared ∧ common + 3*one = shared + noneB ∧
    2*shared < 20 ∧ 0 < (common : Int) - noneA ∧ (shared : Int) - noneB < 0 := by decide

#print axioms bsum_le_length
#print axioms bsum_zero_or_positive
#print axioms bsum_full
#print axioms incidence
#print axioms weighted_incidence
#print axioms one_flip
#print axioms disjoint_peak
#print axioms right_monotone
#print axioms union_upper
#print axioms intersection_bound
#print axioms sum_min_mono
#print axioms left_monotone
#print axioms opposite_sign_same_marginals
end Sharp
