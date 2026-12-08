import HardGeometry

/-! Multicolour version of the equality chains. Each slot carries one port
and k−1 helpers. The first column reuses the checked original geometry:
it only needs to distinguish a port from a helper. The second column must
keep the full kind when numbering private rows. -/
namespace M5.MultiHard

abbrev RowC (n d k : Nat) := Fin n × Fin d × Fin k
abbrev close := M5.Hard.close

def collapse {n d k : Nat} (x : RowC n d k) : M5.Hard.Row n d :=
  (x.1, x.2.1, if x.2.2.val = 0 then 0 else 1)

def localPos {n d k : Nat} (x : RowC n d k) : Nat :=
  2*x.2.1.val + if x.2.2.val = 0 then 0 else 1

def first {n d k : Nat} (x : RowC n d k) := M5.Hard.first (collapse x)

private theorem collapsed_position {n d k : Nat} (x : RowC n d k) :
    M5.Hard.localPos (collapse x) = localPos x := by
  by_cases h : x.2.2.val = 0 <;> simp [collapse,M5.Hard.localPos,localPos,h]

theorem first_close_iff {n d k : Nat} (x y : RowC n d k) :
    close (first x) (first y) ↔ x.1 = y.1 ∧ close (localPos x) (localPos y) := by
  unfold first close
  rw [M5.Hard.first_close_iff, collapsed_position, collapsed_position]
  rfl

theorem same_kind_eq {n d k : Nat} {x y : RowC n d k}
    (near : close (first x) (first y)) (sameKind : x.2.2 = y.2.2) : x = y := by
  have hk : (collapse x).2.2 = (collapse y).2.2 := by simp [collapse,sameKind]
  have eq := M5.Hard.same_kind_eq near hk
  exact Prod.ext (congrArg (fun z : M5.Hard.Row n d => z.1) eq)
    (Prod.ext (congrArg (fun z : M5.Hard.Row n d => z.2.1) eq) sameKind)

/-- Pack a bounded digit using positional notation. -/
private def appendDigit {b : Nat} (headIndex : Nat) (digit : Fin b) := headIndex*b + digit.val

private theorem prefix_lt {b : Nat} {p q : Nat} (digit : Fin b) (hpq : p < q) :
    appendDigit p digit < q*b := by
  have bound := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hpq)
  rw [Nat.succ_mul] at bound
  have := digit.isLt
  unfold appendDigit
  omega

private theorem unpack_eq {b p q : Nat} {a c : Fin b}
    (eq : appendDigit p a = appendDigit q c) : p = q ∧ a = c := by
  have h : p = q := by
    rcases Nat.lt_trichotomy p q with lt | same | gt
    · have gap := prefix_lt a lt
      unfold appendDigit at eq gap
      omega
    · exact same
    · have gap := prefix_lt c gt
      unfold appendDigit at eq gap
      omega
  subst q
  unfold appendDigit at eq
  exact ⟨rfl, Fin.ext (by omega)⟩

def key {n d k : Nat} (x : RowC n d k) : Nat :=
  appendDigit (appendDigit x.1.val x.2.1) x.2.2

theorem key_injective {n d k : Nat} (x y : RowC n d k) (eq : key x = key y) : x = y := by
  obtain ⟨inner,kind⟩ := unpack_eq eq
  obtain ⟨v,i⟩ := unpack_eq inner
  exact Prod.ext (Fin.ext v) (Prod.ext i kind)

theorem key_bound {n d k : Nat} (x : RowC n d k) : key x < (n*d)*k :=
  prefix_lt x.2.2 (prefix_lt x.2.1 x.1.isLt)

def Incident {n d k : Nat} (l r : Fin d → Fin n) (x : RowC n d k) : Prop :=
  x.2.2.val = 0 ∧ (x.1 = l x.2.1 ∨ x.1 = r x.2.1)

instance {n d k : Nat} (l r : Fin d → Fin n) (x : RowC n d k) :
    Decidable (Incident l r x) := by unfold Incident; infer_instance

def second {n d k : Nat} (l r : Fin d → Fin n) (x : RowC n d k) : Nat :=
  2*(if Incident l r x then 2*x.2.1.val else 2*key x+1)

theorem second_close_iff {n d k : Nat} (l r : Fin d → Fin n) (x y : RowC n d k) (h : x ≠ y) :
    close (second l r x) (second l r y) ↔ x.2.1 = y.2.1 ∧ Incident l r x ∧ Incident l r y := by
  have key_ne : key x ≠ key y := fun eq => h (key_injective x y eq)
  unfold close M5.Hard.close second
  by_cases hx : Incident l r x <;> by_cases hy : Incident l r y
  · simp [hx, hy]
    constructor
    · intro near
      exact Fin.ext (by omega)
    · intro e
      have := congrArg Fin.val e
      omega
  · simp [hx, hy]
    omega
  · simp [hx, hy]
    omega
  · simp [hx, hy]
    omega

theorem first_bound {n d k : Nat} (x : RowC n d k) : first x < n*(2*d+2) :=
  M5.Hard.first_bound (collapse x)

theorem second_bound {n d k : Nat} (l r : Fin d → Fin n) (x : RowC n d k) :
    second l r x < 4*((n*d)*k) := by
  have hk := key_bound x
  have inner := prefix_lt x.2.1 x.1.isLt
  unfold appendDigit at inner
  have pos : 1 ≤ k := by have := x.2.2.isLt; omega
  have scale := Nat.mul_le_mul_left (n*d) pos
  rw [Nat.mul_one] at scale
  unfold second
  split <;> omega

#print axioms first_close_iff
#print axioms same_kind_eq
#print axioms key_injective
#print axioms second_close_iff
#print axioms key_bound
#print axioms first_bound
#print axioms second_bound

#print axioms collapsed_position
#print axioms prefix_lt
#print axioms unpack_eq

end M5.MultiHard
