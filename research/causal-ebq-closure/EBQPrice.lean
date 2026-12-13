import EBQTriangle
namespace EBQ

def pop : List Bool → Nat
  | [] => 0
  | b :: m => (if b then 1 else 0) + pop m

def flags : List Line → List Bool
  | [] => []
  | l :: ls => active l :: flags ls

def edgeCost (t : Bool) : List Line → Nat
  | [] => 0
  | l :: ls => charge t l + edgeCost t ls

def denyCost : List Line → Nat
  | [] => 0
  | l :: ls => rejects l + denyCost ls

def allowance (t : Bool) (B A : Nat) : Nat :=
  if t then min B ((B + A / 3) / 2) else B

def admitted (t : Bool) (B A : Nat) (ls : List Line) : Prop :=
  edgeCost t ls ≤ B ∧ denyCost ls ≤ A

theorem flags_length (ls : List Line) : (flags ls).length = ls.length := by
  induction ls <;> simp_all [flags]

theorem activity_price (t : Bool) (ls : List Line) : pop (flags ls) ≤ edgeCost t ls := by
  induction ls with
  | nil => exact Nat.le_refl 0
  | cons l ls ih =>
    have cl := must_pay t l
    rw [flags, pop, edgeCost]
    split
    · have : charge t l ≠ 0 := by intro hz; have := cl.mp hz; grind
      omega
    · omega

theorem twist_price (ls : List Line) :
    6 * pop (flags ls) ≤ 3 * edgeCost true ls + denyCost ls := by
  induction ls with
  | nil => exact Nat.le_refl 0
  | cons l ls ih =>
    rw [flags, pop, edgeCost, denyCost]
    split
    · have hn : charge true l ≠ 0 := by
        intro hz; have := (must_pay true l).mp hz; grind
      by_cases h : charge true l = 1
      · have hr : rejects l = 3 := by rw [(one_twisted l).mp h]; rfl
        omega
      · omega
    · omega

theorem allowed_count {t : Bool} {B A : Nat} {ls : List Line} (h : admitted t B A ls) :
    pop (flags ls) ≤ allowance t B A := by
  have h₁ := activity_price t ls
  have h₂ := twist_price ls
  rcases h with ⟨hB,hA⟩
  cases t <;> simp only [allowance, Bool.false_eq_true, ↓reduceIte] at * <;> omega

theorem no_refusal_two {ls : List Line} (h : admitted true 2 0 ls) :
    pop (flags ls) ≤ 1 := allowed_count h

end EBQ

#print axioms EBQ.flags_length
#print axioms EBQ.activity_price
#print axioms EBQ.twist_price
#print axioms EBQ.allowed_count
#print axioms EBQ.no_refusal_two
