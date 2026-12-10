import Std

/-! The two-digit radix family, its cardinality and integer separation,
and the resulting geometric bounds for the Gaussian decoder. -/
namespace M2Cantor
open Lean.Grind Std

def bit (b : Bool) : Nat := if b then 1 else 0

def value : List Bool → Nat
  | [] => 0
  | b :: bs => bit b + 4096 * value bs

theorem value_append (lo hi : List Bool) :
    value (lo ++ hi) = value lo + 4096^lo.length * value hi := by
  induction lo with
  | nil => simp [value]
  | cons x xs ih => simp only [List.cons_append, List.length_cons, value, ih, Nat.pow_succ]; grind

theorem value_injective_of_length {xs ys : List Bool} (len : xs.length=ys.length)
    (eq : value xs = value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons b bs ih =>
    cases ys with
    | nil => simp at len
    | cons c cs =>
      have h : bit b + 4096*value bs = bit c + 4096*value cs := eq
      cases b <;> cases c <;> simp [bit] at h ⊢
      all_goals first | apply ih (by simpa using len) (by omega) | omega

/-- Every bit string of length n arises from exactly one index below 2^n;
    injectivity suffices for the packing cardinality lower bound. -/
def digits : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, i => (i%2=1) :: digits n (i/2)

theorem digits_length (n i : Nat) : (digits n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [digits, ih]

theorem digits_injective (n i j : Nat) (hi : i<2^n) (hj : j<2^n)
    (eq : digits n i = digits n j) : i=j := by
  induction n generalizing i j with
  | zero => simp at hi hj; omega
  | succ n ih =>
    simp only [digits, List.cons.injEq] at eq
    rw [Nat.pow_succ] at hi hj
    obtain ⟨head,tail⟩ := eq
    have he := ih (i/2) (j/2) (by omega) (by omega) tail
    by_cases a : i%2=1 <;> by_cases b : j%2=1 <;> simp_all <;> omega

theorem distinct_centres (n i j : Nat) (hi : i<2^n) (hj : j<2^n) (hn : i≠j) :
    value (digits n i) ≠ value (digits n j) := by
  intro eq
  have same := value_injective_of_length (by simp [digits_length]) eq
  exact hn (digits_injective n i j hi hj same)

theorem lower_digits_bound (xs : List Bool) : 4095*value xs + 1 ≤ 4096^xs.length := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    simp only [value, List.length_cons, Nat.pow_succ]
    cases b <;> simp [bit] <;> omega

/-- Centres with different coarse prefixes have a gap after all fine digits are included. -/
theorem group_gap (lo₁ lo₂ hi₁ hi₂ : List Bool) (len : lo₁.length=lo₂.length)
    (ord : value hi₁ < value hi₂) :
    4095*value (lo₁++hi₁) + 4094*4096^lo₁.length ≤ 4095*value (lo₂++hi₂) := by
  rw [value_append, value_append, ← len]
  have ht := lower_digits_bound lo₁
  have hp := Nat.mul_le_mul_left (4096^lo₁.length) (Nat.succ_le_of_lt ord)
  rw [Nat.mul_succ] at hp
  omega

/-- The binary alphabet size to the twelfth power equals the radix scale. -/
theorem exponent_identity (n : Nat) : (2^n)^12 = 4096^n := by
  rw [← Nat.pow_mul, show 4096=(2:Nat)^12 by decide, ← Nat.pow_mul]
  congr 1
  omega

section Ordered
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

theorem coarse_detection (gap obs chosen : R) (hg : 11 < gap)
    (hstrict : 2*obs < 11) (hc : chosen ≤ obs)
    (wrong : gap ≤ obs+chosen) : False := by grind

theorem thickened_means (s v sc vc t η : R) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hs : -η ≤ s-sc ∧ s-sc ≤ η) (hv : -η ≤ v-vc ∧ v-vc ≤ η) :
    -(2*η) ≤ (v-t*s)-(vc-t*sc) ∧ (v-t*s)-(vc-t*sc) ≤ 2*η := by
  have hp : 0 ≤ η := by grind
  have upper := OrderedRing.mul_le_mul_of_nonneg_left hs.2 ht
  have lower := OrderedRing.mul_le_mul_of_nonneg_left hs.1 ht
  have cap := OrderedRing.mul_le_mul_of_nonneg_right ht₁ hp
  grind

theorem restore_budget (base extra risk slack : R)
    (hb : base ≤ risk-slack) (he : extra ≤ slack) :
    base+extra ≤ risk := by grind

end Ordered
#print axioms value_append
#print axioms value_injective_of_length
#print axioms digits_length
#print axioms digits_injective
#print axioms distinct_centres
#print axioms lower_digits_bound
#print axioms group_gap
#print axioms exponent_identity
#print axioms coarse_detection
#print axioms thickened_means
#print axioms restore_budget
end M2Cantor
