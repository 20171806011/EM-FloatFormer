import Machine
namespace Reset

/-- s ones, z zeros not yet settled; r remaining hit allowance.
The calendar gives per-tick restoration slots AFTER each possible read. -/
def capacity (s z r : ℕ) : List ℕ → ℕ
  | [] => 1
  | c::cs =>
    let u := min r (c+cs.sum)
    if 0<s ∧ 0<z ∧ 0<u then
      capacity (s-1) z (u-1) cs + capacity s (z-1) u cs
    else 1

variable {s z r c : ℕ} {cs : List ℕ}

theorem positive (s z r : ℕ) (cs : List ℕ) : 1≤capacity s z r cs := by
  induction cs generalizing s z r with
  | nil => exact le_rfl
  | cons c cs ih =>
    rw [capacity]
    split
    · exact (ih _ _ _).trans (Nat.le_add_right _ _)
    exact le_rfl

theorem split (s z r c : ℕ) (cs : List ℕ) (ones : 0<s) (zeros : 0<z)
    (fund : 0<min r (c+cs.sum)) :
    capacity s z r (c::cs)=capacity (s-1) z (min r (c+cs.sum)-1) cs+
      capacity s (z-1) (min r (c+cs.sum)) cs := by
  rw [capacity]
  exact ite_eq_left ⟨ones,zeros,fund⟩

/-- Even if a read is constant, skipped or repeated, one cannot gain
capacity by postponing the first informative branch. -/
theorem earlier (s z c : ℕ) (cs : List ℕ) {a b : ℕ} (h : a≤b) :
    capacity s z a cs≤capacity s z b (c::cs) := by
  induction cs generalizing s z c a b with
  | nil => exact positive _ _ _ _
  | cons d ds ih =>
    by_cases u : 0<s ∧ 0<z ∧ 0<min a (d+ds.sum)
    · rw [split _ _ _ _ _ u.1 u.2.1 u.2.2,
          split s z b c (d::ds) u.1 u.2.1 (by rw [List.sum_cons];omega)]
      exact Nat.add_le_add (ih _ _ d (by rw [List.sum_cons];omega))
        (ih _ _ d (by rw [List.sum_cons];omega))
    have e : capacity s z a (d::ds)=1 := by
      rw [capacity]
      exact ite_eq_right u
    rw [e]
    exact positive _ _ _ _

theorem zero_ones (z r : ℕ) (cs : List ℕ) : capacity 0 z r cs=1 := by
  cases cs <;> simp [capacity]

theorem zero_blanks (s r : ℕ) (cs : List ℕ) : capacity s 0 r cs=1 := by
  cases cs <;> simp [capacity]

theorem zero_money (s z : ℕ) (cs : List ℕ) : capacity s z 0 cs=1 := by
  cases cs <;> simp [capacity]

#print axioms positive
#print axioms split
#print axioms earlier
#print axioms zero_ones
#print axioms zero_blanks
#print axioms zero_money
end Reset
