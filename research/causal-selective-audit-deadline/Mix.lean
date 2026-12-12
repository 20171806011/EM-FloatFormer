import Blowup
namespace Patch
open Finset

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
def parity {K : Type} (S : Finset K) (w : K → Bool) := S.fold Bool.xor false w
def add {K : Type} (u v : Truth K) := fun x => u x ^^ v x

variable {K : Type} [DecidableEq K]

theorem zero_parity (S : Finset K) : parity S (fun _ => false)=false := by
  unfold parity
  induction S using Finset.induction_on with
  | empty => rfl
  | insert i S notIn ih => rw [fold_insert notIn,ih];rfl

theorem one_parity (S : Finset K) (x : K) :
    parity S (fun i => decide (i=x))=decide (x∈S) := by
  unfold parity
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S notIn ih =>
    rw [fold_insert notIn,ih]
    by_cases h : i=x
    · subst i
      simp [notIn]
    · simp [h,Ne.symm h]

theorem added (S : Finset K) (u v : Truth K) :
    parity S (add u v) = (parity S u ^^ parity S v) := by
  unfold parity
  induction S using Finset.induction_on with
  | empty => rfl
  | insert i S notIn ih =>
    rw [fold_insert notIn,fold_insert notIn,fold_insert notIn,ih]
    have law : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) := by decide
    exact law _ _ _ _

abbrev Twin (K : Type) := K × Bool
abbrev Row (K : Type) := Node (Twin K)

variable [Fintype K] {N : Graph}

def paired (z : Truth (Row K)) (x : G) :=
  parity univ (fun r : K => z (x,r,false) ^^ z (x,r,true))

def mixed (N : Graph) (z : Truth (Row K)) (i : Row K) :=
  z i ^^ parity (N i.1) (paired z)

omit [DecidableEq K] in
theorem paired_again (N : Graph) (z : Truth (Row K)) : paired (mixed N z)=paired z := by
  funext x
  unfold paired
  apply fold_congr
  intro i _
  have law : ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) := by decide
  exact law _ _ _

omit [DecidableEq K] in
theorem inverse (N : Graph) (z : Truth (Row K)) : mixed N (mixed N z)=z := by
  funext i
  rw [mixed,paired_again,mixed,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem paired_plus (z w : Truth (Row K)) : paired (add z w)=add (paired z) (paired w) := by
  funext x
  change _ = (paired z x ^^ paired w x)
  unfold paired
  rw [← added]
  apply fold_congr
  intro i _
  have law : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) := by decide
  exact law _ _ _ _

theorem linear (N : Graph) (z w : Truth (Row K)) :
    mixed N (add z w)=add (mixed N z) (mixed N w) := by
  funext x
  simp only [mixed,paired_plus,added,add]
  have law : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) := by decide
  exact law _ _ _ _

theorem null_mixed (N : Graph) : mixed N (blank (Row K))=blank (Row K) := by
  have h := linear N (blank (Row K)) (blank (Row K))
  funext i
  have g : add (blank (Row K)) (blank (Row K))=blank (Row K) := rfl
  rw [g] at h
  simpa [add,blank] using congrFun h i

theorem spike (i : Row K) (x : G) :
    paired (single i) x=decide (x=i.1) := by
  obtain ⟨a,b,c⟩ := i
  by_cases h : x=a
  · subst x
    cases c <;> simp [paired,single,one_parity]
  · simp [paired,single,h,zero_parity]

theorem support (reg : Regular N) :
    Support (jobs (Twin K) N) (mixed N) := by
  constructor
  · exact fun i => ⟨i,(mem_jobs _ _).mpr (Or.inl rfl)⟩
  · exact fun i => ⟨i,(mem_jobs _ _).mpr (Or.inl rfl)⟩
  · intro z v j h
    have key : z j=v j := h j ((mem_jobs _ _).mpr (Or.inl rfl))
    unfold mixed
    rw [key]
    apply congrArg
    apply fold_congr
    intro g m
    apply fold_congr
    intro k _
    have hit (b : Bool) : z (g,k,b)=v (g,k,b) :=
      h (g,k,b) ((mem_jobs _ _).mpr (Or.inr ((reg.sym _ _).mp m)))
    rw [hit,hit]
  · intro i j m
    rw [null_mixed]
    have eq : paired (single i) = (fun x => decide (x=i.1)) := funext (spike i)
    rw [mixed,eq,one_parity]
    rcases (mem_jobs _ _).mp m with h|h
    · subst j
      simp [blank,single,reg.no]
    · have ne : j≠i := by rintro rfl;exact reg.no _ h
      have val := (reg.sym _ _).mp h
      simp [blank,single,ne,val]

#print axioms zero_parity
#print axioms one_parity
#print axioms added
#print axioms paired_again
#print axioms inverse
#print axioms paired_plus
#print axioms linear
#print axioms null_mixed
#print axioms spike
#print axioms support
end Patch
