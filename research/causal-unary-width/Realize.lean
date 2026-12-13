import Lasso
namespace OrbitU
open Rolling Bridge Rotor

variable {b t r i : Nat} {c : Nat → Reg b} {α : Type} {x : Nat → α}

/-- All state addresses, even unused ones, have a bounded successor. -/
def rotorDevice (t r : Nat) : Device := ⟨0,fun i _ => turn t r i⟩

theorem rotor_path (t r : Nat) (w : Word) :
    path (rotorDevice t r) w=indexAt t r w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [path,ih,List.length_cons,indexAt];rfl

theorem ord_sufficient (p : 0<r) (z : Repeats x t r) (cap : t+r≤2^b) :
    Ordinary 1 (demand x) b := by
  refine ⟨rotorDevice t r,x,⟨Nat.two_pow_pos _,fun i _ _ _ =>
    Nat.lt_of_lt_of_le (turn_lt p i) cap⟩,?_⟩
  intro w _
  simp only [demand,rotor_path]
  exact future_at p z _ 0

/-- Static inverse on used labels; zero on unused register words. -/
noncomputable def locate (c : Nat → Reg b) (n : Nat) (w : Reg b) : Nat := by
  classical
  exact if h : ∃ i, i<n ∧ c i=w then Classical.choose h else 0

theorem locate_lt (p : 0<r) (w : Reg b) : locate c (t+r) w<t+r := by
  unfold locate
  split
  · rename_i h;exact (Classical.choose_spec h).1
  · omega

theorem locate_eq (h : Placement t r c) (a : i<t+r) : locate c (t+r) (c i)=i := by
  unfold locate
  split
  · rename_i u
    exact h.unique _ _ (Classical.choose_spec u).1 a (Classical.choose_spec u).2
  · rename_i u
    exact False.elim (u ⟨i,a,rfl⟩)

noncomputable def command (h : Placement t r c) (p : 0<r) : Writer b :=
  fun w _ => Classical.choose (h.moves (locate c (t+r) w) (locate_lt p w))

theorem command_effect (h : Placement t r c) (p : 0<r) (a : i<t+r) (letter : Nat) :
    command h p (c i) letter≤b ∧
      c (turn t r i)=Rolling.flip (c i) (command h p (c i) letter) := by
  have u := Classical.choose_spec (h.moves (locate c (t+r) (c i)) (locate_lt p (c i)))
  change command h p (c i) letter≤b ∧ c (turn t r (locate c (t+r) (c i)))=
    Rolling.flip (c (locate c (t+r) (c i))) (command h p (c i) letter) at u
  rwa [locate_eq h a] at u

theorem command_path (h : Placement t r c) (p : 0<r) (w : Word) :
    execute (command h p) w=c (indexAt t r w.length) := by
  induction w with
  | nil => exact h.zero.symm
  | cons a w ih =>
    rw [execute,ih,List.length_cons,indexAt]
    exact (command_effect h p (index_lt p _) a).2.symm

theorem implement (h : Placement t r c) (p : 0<r) (z : Repeats x t r) :
    OneWrite 1 (demand x) b := by
  refine ⟨command h p,fun w => x (locate c (t+r) w),?_,?_⟩
  · intro w a _ _
    rw [command_path]
    exact (command_effect h p (index_lt p _) a).1
  · intro w _
    simp only [demand,command_path,locate_eq h (index_lt p _)]
    exact future_at p z _ 0

end OrbitU

#print axioms OrbitU.rotor_path
#print axioms OrbitU.ord_sufficient
#print axioms OrbitU.locate_lt
#print axioms OrbitU.locate_eq
#print axioms OrbitU.command_effect
#print axioms OrbitU.command_path
#print axioms OrbitU.implement
