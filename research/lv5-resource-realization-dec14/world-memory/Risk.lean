import Controller
/-! Exact numerator-level statistical optimization and an expected-cost tail
    witness. Rational normalization and assembly are in the written proof. -/
namespace WorldMemory
set_option maxHeartbeats 3000000

abbrev Leaf := Nat × Nat

def allMass : List Leaf → Nat
  | [] => 0
  | x::xs => x.1+allMass xs

def allContrast : List Leaf → Nat
  | [] => 0
  | x::xs => x.1*x.2+allContrast xs

theorem contrast_cap (xs : List Leaf) (D : Nat)
    (h : ∀ x ∈ xs, x.2≤D) :
    allContrast xs≤allMass xs*D := by
  induction xs with
  | nil => simp [allContrast,allMass]
  | cons x xs ih =>
    have ha := Nat.mul_le_mul_left x.1 (h x (by simp))
    have hb := ih (fun y hy => h y (by simp [hy]))
    simpa only [allContrast,allMass,Nat.add_mul] using Nat.add_le_add ha hb

theorem saturating_cap_forces_all (xs : List Leaf) (D : Nat)
    (h : ∀ x ∈ xs, x.2≤D)
    (hs : allContrast xs=allMass xs*D) :
    ∀ x ∈ xs, 0<x.1 → x.2=D := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := Nat.mul_le_mul_left a.1 (h a (by simp))
    have hh : ∀ x ∈ xs, x.2≤D := fun x hx => h x (by simp [hx])
    have hb := contrast_cap xs D hh
    simp only [allContrast,allMass,Nat.add_mul] at hs
    have htail : allContrast xs=allMass xs*D := by omega
    have hhead : a.1*a.2=a.1*D := by omega
    intro x hx hw
    rcases List.mem_cons.mp hx with he | hx
    · subst x
      exact Nat.eq_of_mul_eq_mul_left hw hhead
    · exact ih hh htail x hx hw

def countBudget : List Leaf → Nat
  | [] => 0
  | x::xs => x.1*x.2+countBudget xs

def tailMass (lo : Nat) : List Leaf → Nat
  | [] => 0
  | x::xs => (if lo≤x.2 then x.1 else 0)+tailMass lo xs

theorem threshold_cost (xs : List Leaf) (lo : Nat) :
    tailMass lo xs * lo ≤ countBudget xs := by
  induction xs with
  | nil => simp [tailMass,countBudget]
  | cons x xs ih =>
    by_cases h : lo≤x.2
    · simp only [tailMass,countBudget,h,↓reduceIte,Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left x.1 h) ih
    · simp only [tailMass,countBudget,h,↓reduceIte,Nat.zero_add]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem absent_tail_cannot_separate (xs : List Leaf) (L : Nat)
    (h : ∀ x ∈ xs, x.2<L) : tailMass L xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh : ¬L≤x.2 := by have := h x (by simp); omega
    simp [tailMass,hh,ih (fun y hy => h y (by simp [hy]))]

theorem noisy_transfer_count (correct wrong quiet flip : Int) :
    quiet*wrong + flip*correct =
      flip*(correct+wrong) + (quiet-flip)*wrong := by
  simp only [Int.mul_add,Int.sub_mul]
  omega

theorem noisy_transfer_orders (err₁ err₂ quiet flip : Int)
    (h : err₁≤err₂) (hf : flip≤quiet) :
    (quiet-flip)*err₁≤(quiet-flip)*err₂ := by
  exact Int.mul_le_mul_of_nonneg_left h (by omega)

theorem necktie_bound (e falseA falseB whole hi : Int)
    (hA : falseA≤e) (hB : falseB≤e) (hp : 0≤hi)
    (hbridge : whole≤hi*falseA+falseB) :
    whole≤(hi+1)*e := by
  have hx := Int.mul_le_mul_of_nonneg_left hA hp
  simp only [Int.add_mul,Int.one_mul]
  omega

end WorldMemory
