import Std

/- No imports from the application; finite-vector protocol assembly is in README. -/
namespace PacketSwitch
variable {V : Type}
abbrev Fits (E : V → V → Prop) (d : V → V → Bool) (a : V → Bool) :=
  ∀ i j, E i j → (a i ^^ a j) = d i j

inductive Path (E : V → V → Prop) : V → V → Prop
| stay (v : V) : Path E v v
| step {i j k : V} : Path E i j → E j k → Path E i k

def negate (a : V → Bool) : V → Bool := fun v => !(a v)

theorem edge_gauge (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) : (a ^^ c) = (b ^^ d) := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem path_gauge {E : V → V → Prop} {d : V → V → Bool} {a b : V → Bool}
    (ha : Fits E d a) (hb : Fits E d b) {i j : V} (h : Path E i j) :
    (a i ^^ b i) = (a j ^^ b j) := by
  induction h with
  | stay => rfl
  | step _ e ih => exact ih.trans (edge_gauge _ _ _ _ ((ha _ _ e).trans (hb _ _ e).symm))

theorem negate_fits {E : V → V → Prop} {d : V → V → Bool} {a : V → Bool} (ha : Fits E d a) :
    Fits E d (negate a) := by
  intro i j e
  rw [← ha i j e]
  simp only [negate]
  cases a i <;> cases a j <;> rfl

theorem equal_iff_bit (a b : Bool) : ((a ^^ b) = false) ↔ a = b := by
  cases a <;> cases b <;> decide

theorem opposite_iff_bit (a b : Bool) : ((a ^^ b) = true) ↔ b = !a := by
  cases a <;> cases b <;> decide

theorem all_fits {E : V → V → Prop} {d : V → V → Bool} {a b : V → Bool}
    (q : V) (reach : ∀ i, Path E q i) (ha : Fits E d a) (hb : Fits E d b) :
    b = a ∨ b = negate a := by
  cases h : (a q ^^ b q) with
  | false =>
    left; funext i
    exact ((equal_iff_bit _ _).mp ((path_gauge ha hb (reach i)).symm.trans h)).symm
  | true =>
    right; funext i
    exact (opposite_iff_bit _ _).mp ((path_gauge ha hb (reach i)).symm.trans h)

def ones (a : V → Bool) : List V → Nat
| [] => 0
| v :: vs => (if a v then 1 else 0) + ones a vs

theorem complement_cost (a : V → Bool) (R : List V) :
    ones a R + ones (negate a) R = R.length := by
  induction R with
  | nil => rfl
  | cons v vs ih => simp only [ones,List.length_cons]; simp only [negate];
                     by_cases h : a v = true <;> simp [h] at * <;> omega

theorem support_forced (q : V) {E : V → V → Prop} {d : V → V → Bool} {a : V → Bool}
    (reach : ∀ i, Path E q i) (ha : Fits E d a) (hq : a q = true) (R : List V) (k : Nat) (z : Bool) :
    (∃ b, Fits E d b ∧ b q = z ∧ ones b R ≤ k) ↔ (if z then ones a R else R.length - ones a R) ≤ k := by
  have B : ones (negate a) R = R.length - ones a R := by
    have := complement_cost a R; omega
  constructor
  · rintro ⟨b,hb,hz,hk⟩
    rcases all_fits q reach ha hb with he | he
    · subst b; rw [← hz, hq]; exact hk
    · subst b; rw [← hz]; simp [negate,hq] at *; omega
  · intro h
    cases z with
    | false => exact ⟨negate a,negate_fits ha, by simp [negate,hq], by simpa [B] using h⟩
    | true => exact ⟨a,ha,hq,h⟩

def cost (a b : Bool) : Nat := if a == b then 0 else 1

theorem edge_item_min (a b : Bool) :
    min (cost false a + cost false b) (cost true a + cost true b) = cost a b := by
  cases a <;> cases b <;> decide

theorem half_budget (t k : Nat) (h : t ≤ k) : k < (2*k+1)-t := by omega

theorem force_bisection (s W E untouched extra : Nat) (hw : E + 1 < W)
    (hu : s + 1 ≤ untouched) : W*s + 1 + E < W*untouched + extra := by
  have h := Nat.mul_le_mul_left W hu
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

theorem paired_edge (x y x' y' : Bool) :
  ((x ^^ y) ^^ (x' ^^ y')) = ((x ^^ x') ^^ (y ^^ y')) := by
  cases x <;> cases y <;> cases x' <;> cases y' <;> rfl

#check support_forced
#print axioms edge_gauge
#print axioms path_gauge
#print axioms negate_fits
#print axioms equal_iff_bit
#print axioms opposite_iff_bit
#print axioms all_fits
#print axioms complement_cost
#print axioms support_forced
#print axioms edge_item_min
#print axioms half_budget
#print axioms force_bisection
#print axioms paired_edge
end PacketSwitch
