import Rectangles
namespace Weave
open TapeGap
noncomputable section
variable {U : Type} {d : ℕ}

abbrev Queue (U : Type) (d : ℕ) := Fin d → U
abbrev Store (U : Type) (d : ℕ) := Option (Queue U d)

/-- The only running data: an ordered queue, or an absorbing reject. -/
theorem store_size (U : Type) [Fintype U] (d : ℕ) :
    Fintype.card (Store U d)=(Fintype.card U)^d+1 := by
  simp [Store,Queue]

def roll (D : Rule U) (v : List U) (a : Letter) :=
  match v with
  | [] => []
  | z::zs => zs++[D z a]

theorem roll_len (D : Rule U) (v : List U) (a : Letter) :
    (roll D v a).length=v.length := by cases v <;> simp [roll]

def rotateOne (D : Rule U) : Rule (Queue U d) := fun z a i =>
  (roll D (List.ofFn z) a).get (Fin.cast (by rw [roll_len,List.length_ofFn]) i)

theorem one (D : Rule U) (z : Queue U d) (a : Letter) :
    List.ofFn (rotateOne D z a)=roll D (List.ofFn z) a := by
  have l : (roll D (List.ofFn z) a).length=d := by rw [roll_len,List.length_ofFn]
  unfold rotateOne
  rw [←List.ofFn_congr l (roll D (List.ofFn z) a).get,List.ofFn_get]

theorem unroll (D : Rule U) (x : Word) (u v : List U) (z : Queue U d)
    (l : u.length=x.length) (e : List.ofFn z=u++v) :
    List.ofFn (walk (rotateOne D) z x)=v++List.zipWith D u x := by
  induction x generalizing z u v with
  | nil => simp at l;subst u;simpa [walk] using e
  | cons a x ih =>
    cases u with
    | nil => simp at l
    | cons b u =>
      have q : List.ofFn (rotateOne D z a)=u++(v++[D b a]) := by
        rw [one,e,List.cons_append,roll,List.append_assoc]
      rw [walk,ih _ _ _ (Nat.succ.inj l) q]
      simp

theorem round_done (D : Rule U) (z : Queue U d) (a : Fin d → Letter) :
    walk (rotateOne D) z (List.ofFn a)=fun i => D (z i) (a i) := by
  apply List.ofFn_injective
  rw [unroll _ _ (List.ofFn z) [] _ (by simp) (by simp),List.nil_append]
  apply List.ext_getElem
  · simp
  · intro i h g
    simp [List.getElem_zipWith,List.getElem_ofFn]

theorem rotor (D : Rule U) (z : Queue U d) (xs : Rows d) :
    walk (rotateOne D) z (serial xs)=fun i => walk D (z i) (col xs i) := by
  induction xs generalizing z with
  | nil => rfl
  | cons a xs ih =>
    change walk (rotateOne D) z (List.ofFn a ++ serial xs)=_
    rw [walk_join,round_done,ih];rfl

def awake (A : U) (z : Queue U d) := ∃ i, z i=A

theorem stays (D : Rule U) (A : U) (sink : ∀ x, D A x=A)
    (z : Queue U d) (a : Letter) (g : awake A z) : awake A (rotateOne D z a) := by
  have h : A ∈ List.ofFn z := List.mem_ofFn.mpr g
  apply List.mem_ofFn.mp
  rw [one]
  cases e : List.ofFn z with
  | nil => rw [e] at h;cases h
  | cons v u =>
    rw [e,List.mem_cons] at h
    rw [roll,List.mem_append]
    rcases h with rfl|p
    · exact Or.inr (by simp [sink])
    · exact Or.inl p

def alarm (D : Rule U) (A : U) (b : Bool) : Rule (Store U d) := by
  classical
  exact fun v a => match v with
    | none => none
    | some z => if b=true ∧ awake A z then none else some (rotateOne D z a)

def test (o : U → Bool) (v : Store U d) : Bool := by
  classical
  exact match v with
  | none => false
  | some z => decide (∀ i, o (z i)=true)

theorem test_yes (o : U → Bool) (v : Queue U d) :
    test o (some v)=true ↔ ∀ i, o (v i)=true := by classical simp [test]

theorem stable (D : Rule U) (A : U) (x : Word) (v : Queue U d) :
    walk (alarm D A false) (some v) x=some (walk (rotateOne D) v x) := by
  induction x generalizing v with
  | nil => rfl
  | cons a x ih =>
    rw [walk,walk]
    have eq : alarm D A false (some v) a=some (rotateOne D v a) := by simp [alarm]
    rw [eq,ih]

#print axioms store_size
#print axioms roll_len
#print axioms one
#print axioms unroll
#print axioms round_done
#print axioms rotor
#print axioms stays
#print axioms test_yes
#print axioms stable
end
end Weave
