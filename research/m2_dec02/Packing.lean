import Std

/-! Cardinality of the padded list of exceptional levels and bin colors. -/
namespace Dec02.Packing

-- Ordered lists of exceptional scales may be padded to a common length;
-- reserve 0 for an empty slot. Every (scale,colour) then has one digit.
def slot (j color : Nat) := 1 + 3*j + color

theorem slot_pos (j c : Nat) : 0 < slot j c := by unfold slot; omega
theorem slot_lt {j c L : Nat} (hj : j < L) (hc : c < 3) :
    slot j c < 1 + 3*L := by unfold slot; omega
theorem slot_injective {j l c e : Nat} (hc : c < 3) (he : e < 3)
    (eq : slot j c = slot l e) : j = l ∧ c = e := by unfold slot at eq; omega

def code (base : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + base * code base xs

theorem code_lt (base : Nat) (xs : List Nat)
    (small : ∀ x ∈ xs, x < base) : code base xs < base ^ xs.length := by
  induction xs with
  | nil => simp [code]
  | cons x xs ih =>
    have hx := small x (by simp)
    have ht := ih (by intros y hy; exact small y (by simp [hy]))
    have hm := Nat.mul_le_mul_left base (Nat.succ_le_of_lt ht)
    simp only [code, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (base ^ xs.length) base]
    rw [Nat.mul_succ] at hm
    omega

theorem code_unique (base : Nat) (hb : 0 < base) (xs ys : List Nat)
    (len : xs.length = ys.length)
    (sx : ∀ x ∈ xs, x < base) (sy : ∀ y ∈ ys, y < base)
    (eq : code base xs = code base ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have hx := sx x (by simp)
      have hy := sy y (by simp)
      simp only [code] at eq
      have emod := congrArg (· % base) eq
      simp [Nat.add_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at emod
      subst y
      have ht := Nat.add_left_cancel eq
      have tail := Nat.eq_of_mul_eq_mul_left hb ht
      have he := ih ys (by simpa using len)
         (by intros z hz; exact sx z (by simp [hz]))
         (by intros z hz; exact sy z (by simp [hz])) tail
      simp [he]

#print axioms slot_pos
#print axioms slot_lt
#print axioms slot_injective
#print axioms code_lt
#print axioms code_unique
end Dec02.Packing
