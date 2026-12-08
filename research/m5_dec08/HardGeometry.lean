import Std

/-! Integer starts for the 3-colouring reduction. The two columns share the
same finite row set. A port is indexed by a vertex and an edge slot. Two
helpers at the next integer enforce the diamond along every vertex chain.
The other column uses a common even key precisely at an edge's two ports. -/
namespace M5.Hard

abbrev Row (n d : Nat) := Fin n × Fin d × Fin 3

def close (a b : Nat) : Prop := a < b+2 ∧ b < a+2

def localPos {n d : Nat} (x : Row n d) : Nat :=
  2*x.2.1.val + if x.2.2 = 0 then 0 else 1

def first {n d : Nat} (x : Row n d) : Nat :=
  x.1.val * (2*d+2) + localPos x

def key {n d : Nat} (x : Row n d) : Nat :=
  3*(x.1.val*d+x.2.1.val)+x.2.2.val

def Incident {n d : Nat} (l r : Fin d → Fin n) (x : Row n d) : Prop :=
  x.2.2 = 0 ∧ (x.1 = l x.2.1 ∨ x.1 = r x.2.1)

instance {n d : Nat} (l r : Fin d → Fin n) (x : Row n d) :
    Decidable (Incident l r x) := by unfold Incident; infer_instance

def second {n d : Nat} (l r : Fin d → Fin n) (x : Row n d) : Nat :=
  2*(if Incident l r x then 2*x.2.1.val else 2*key x+1)

/-- The chain for one vertex occupies local coordinates 0 through 2d−1. -/
theorem localPos_lt {n d : Nat} (x : Row n d) : localPos x < 2*d := by
  have := x.2.1.isLt
  unfold localPos
  split <;> omega

private theorem different_first_apart {n d : Nat} (x y : Row n d)
    (h : x.1.val < y.1.val) : first x+2 ≤ first y := by
  have slots := localPos_lt x
  have sep := Nat.mul_le_mul_right (2*d+2) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at sep
  unfold first
  omega

theorem first_close_iff {n d : Nat} (x y : Row n d) :
    close (first x) (first y) ↔ x.1 = y.1 ∧ close (localPos x) (localPos y) := by
  constructor
  · intro near
    have hx : x.1.val = y.1.val := by
      rcases Nat.lt_trichotomy x.1.val y.1.val with lt | eq | gt
      · have sep := different_first_apart x y lt
        exact False.elim ((Nat.not_lt_of_ge sep) near.2)
      · exact eq
      · have sep := different_first_apart y x gt
        exact False.elim ((Nat.not_lt_of_ge sep) near.1)
    refine ⟨Fin.ext hx, ?_⟩
    unfold close first at near
    rw [hx] at near
    unfold close
    omega
  · rintro ⟨same, near⟩
    unfold close first
    rw [same]
    unfold close at near
    omega

/-- Distinct rows in the first column with the same kind may reuse a color. -/
theorem same_kind_eq {n d : Nat} {x y : Row n d}
    (near : close (first x) (first y)) (sameKind : x.2.2 = y.2.2) : x = y := by
  obtain ⟨hv,localNear⟩ := (first_close_iff x y).mp near
  have hi : x.2.1 = y.2.1 := by
    apply Fin.ext
    unfold close localPos at localNear
    rw [sameKind] at localNear
    split at localNear <;> omega
  exact Prod.ext hv (Prod.ext hi sameKind)

private theorem index_lt {n d : Nat} (x : Row n d) :
    x.1.val*d+x.2.1.val < n*d := by
  have slot := x.2.1.isLt
  have bound := Nat.mul_le_mul_right d (Nat.succ_le_of_lt x.1.isLt)
  rw [Nat.succ_mul] at bound
  omega

private theorem index_separated {n d : Nat} (x y : Row n d) (lt : x.1.val < y.1.val) :
    x.1.val*d+x.2.1.val < y.1.val*d+y.2.1.val := by
  have slot := x.2.1.isLt
  have bound := Nat.mul_le_mul_right d (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at bound
  omega

theorem key_injective {n d : Nat} (x y : Row n d) (eq : key x = key y) : x = y := by
  have kx := x.2.2.isLt
  have ky := y.2.2.isLt
  unfold key at eq
  have packed : x.1.val*d+x.2.1.val = y.1.val*d+y.2.1.val := by omega
  have kind : x.2.2 = y.2.2 := Fin.ext (by omega)
  have vertex : x.1.val = y.1.val := by
    rcases Nat.lt_trichotomy x.1.val y.1.val with lt | hv | gt
    · have := index_separated x y lt
      omega
    · exact hv
    · have := index_separated y x gt
      omega
  rw [vertex] at packed
  exact Prod.ext (Fin.ext vertex) (Prod.ext (Fin.ext (by omega)) kind)

theorem second_close_iff {n d : Nat} (l r : Fin d → Fin n) (x y : Row n d) (h : x ≠ y) :
    close (second l r x) (second l r y) ↔ x.2.1 = y.2.1 ∧ Incident l r x ∧ Incident l r y := by
  have key_ne : key x ≠ key y := fun eq => h (key_injective x y eq)
  unfold close second
  by_cases hx : Incident l r x <;> by_cases hy : Incident l r y
  · simp [hx, hy]
    constructor
    · intro near
      exact Fin.ext (by omega)
    · intro eq
      have := congrArg Fin.val eq
      omega
  · simp [hx, hy]
    omega
  · simp [hx, hy]
    omega
  · simp [hx, hy]
    omega

/-- The dense construction has a namespace of 3nd row identifiers;
the two columns' maximum starts are polynomial in the input size. -/
theorem key_bound {n d : Nat} (x : Row n d) : key x < 3*(n*d) := by
  have := index_lt x
  have := x.2.2.isLt
  unfold key
  omega

theorem first_bound {n d : Nat} (x : Row n d) : first x < n*(2*d+2) := by
  have := localPos_lt x
  have bound := Nat.mul_le_mul_right (2*d+2) (Nat.succ_le_of_lt x.1.isLt)
  rw [Nat.succ_mul] at bound
  unfold first
  omega

theorem second_bound {n d : Nat} (l r : Fin d → Fin n) (x : Row n d) :
    second l r x < 12*(n*d) := by
  have hb := key_bound x
  have hi := index_lt x
  unfold second
  split <;> omega

#print axioms localPos_lt
#print axioms first_close_iff
#print axioms same_kind_eq
#print axioms key_injective
#print axioms second_close_iff
#print axioms key_bound
#print axioms first_bound
#print axioms second_bound

#print axioms different_first_apart
#print axioms index_lt
#print axioms index_separated

end M5.Hard
