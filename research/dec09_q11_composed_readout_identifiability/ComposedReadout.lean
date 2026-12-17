import Std
set_option autoImplicit false

namespace ComposedReadout

def precedes (lo hi : Nat → Int) (x y : Int) : Prop :=
  ∃ w, x < lo w ∧ hi w < y

theorem ordered (lo hi : Nat → Int) (h : ∀ w, lo w ≤ hi w)
    (x y : Int) (c : precedes lo hi x y) : x < y := by
  rcases c with ⟨w, a, b⟩
  exact Int.lt_trans a (Int.lt_of_le_of_lt (h w) b)

theorem persists (lo hi : Nat → Int) (x y a b : Int)
    (c : precedes lo hi x y) (ha : a ≤ x) (hb : y ≤ b) :
    precedes lo hi a b := by
  rcases c with ⟨w, u, v⟩
  exact ⟨w, Int.lt_of_le_of_lt ha u, Int.lt_of_lt_of_le v hb⟩

theorem transitive (lo hi : Nat → Int) (h : ∀ w, lo w ≤ hi w)
    (x y z : Int) (c : precedes lo hi x y) (d : precedes lo hi y z) :
    precedes lo hi x z :=
  persists lo hi x y x z c (Int.le_refl x) (Int.le_of_lt (ordered lo hi h y z d))

def fits (part : Nat → Option Bool) (whole : Nat → Bool) : Prop :=
  ∀ j b, part j = some b → whole j = b

theorem conflict_disjoint (u v : Nat → Option Bool) (x : Nat → Bool)
    (j : Nat) (b : Bool) (hu : u j = some b) (hv : v j = some (!b)) :
    ¬ (fits u x ∧ fits v x) := by
  intro hf
  have he : b = !b := (hf.1 j b hu).symm.trans (hf.2 j (!b) hv)
  cases b <;> contradiction

theorem same_feature_same_word {X Q S : Type} (r : X → S) (g : Q → S → Bool)
    (x y : X) (q : Q) (h : r x = r y) : g q (r x) = g q (r y) := by
  rw [h]

theorem no_bool_feature_three (a b c : Bool) :
    ¬ (a ≠ b ∧ b ≠ c ∧ a ≠ c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem hybrid_numerator (u v : Int) :
    u*(1-v*v)-(1-u*u)*v = (u-v)*(1+u*v) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem balanced_power_difference (a b : Int) :
    (a*a + (b+1)*(b+1)) - (a*a + (b-1)*(b-1)) = 4*b := by
  simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul]
  omega

-- Actual five-score certificate: root at left threshold; both higher
-- records also receive the right threshold. The omitted score is (0,right).
def five (row word : Nat) : Option Bool :=
  if word == 0 then some (row != 0)
  else if row == 0 then none else some (row != 1)

theorem five_pairwise :
    (five 0 0 = some false ∧ five 1 0 = some true) ∧
    (five 0 0 = some false ∧ five 2 0 = some true) ∧
    (five 1 1 = some false ∧ five 2 1 = some true) := by decide

theorem five_rejects_one_bit (a b c : Bool) (g : Nat → Bool → Bool)
    (h : ∀ (i w : Nat) (out : Bool), five i w = some out →
      g w (if i = 0 then a else if i = 1 then b else c) = out) : False := by
  have h00 := h 0 0 false (by decide)
  have h10 := h 1 0 true (by decide)
  have h20 := h 2 0 true (by decide)
  have h11 := h 1 1 false (by decide)
  have h21 := h 2 1 true (by decide)
  simp at h00 h10 h20 h11 h21
  apply no_bool_feature_three a b c
  constructor
  · intro u
    rw [u, h10] at h00
    contradiction
  constructor
  · intro u
    rw [u, h21] at h11
    contradiction
  · intro u
    rw [u, h20] at h00
    contradiction

def contains (mask row word : Nat) : Bool := mask.testBit (2*row+word)
def truth (row word : Nat) : Bool := if word == 0 then row != 0 else row == 2
def separates (mask a b word : Nat) : Bool :=
  contains mask a word && contains mask b word && (truth a word != truth b word)
def checksAll (mask : Nat) : Bool :=
  (separates mask 0 1 0 || separates mask 0 1 1) &&
  (separates mask 0 2 0 || separates mask 0 2 1) &&
  (separates mask 1 2 0 || separates mask 1 2 1)
def countCells (mask : Nat) : Nat :=
  ((List.range 6).filter fun k => mask.testBit k).length

set_option maxRecDepth 4096 in
theorem exact_five_fixture :
    ((List.range 64).filter fun m => checksAll m && countCells m < 5) = [] ∧
    checksAll 61 = true ∧ countCells 61 = 5 := by decide

#print axioms ordered
#print axioms persists
#print axioms transitive
#print axioms conflict_disjoint
#print axioms same_feature_same_word
#print axioms no_bool_feature_three
#print axioms hybrid_numerator
#print axioms balanced_power_difference
#print axioms five_pairwise
#print axioms five_rejects_one_bit
#print axioms exact_five_fixture

end ComposedReadout
