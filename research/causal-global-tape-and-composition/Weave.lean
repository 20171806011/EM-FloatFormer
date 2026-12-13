import Risk
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Vector
namespace Weave
open TapeGap Letter
noncomputable section
variable {d j k n : ℕ}

abbrev Rows (d : ℕ) := List (Fin d → Letter)
def serial (xs : Rows d) : Word := xs.flatMap List.ofFn
def col (xs : Rows d) (i : Fin d) : Word := xs.map (fun row => row i)
def goal (F : Word → Bool) (xs : Rows d) : Bool := by
  classical exact decide (∀ i, F (col xs i) = true)

theorem col_len (xs : Rows d) (i : Fin d) : (col xs i).length=xs.length := by
  simp [col]
theorem serial_len (xs : Rows d) : (serial xs).length=xs.length*d := by
  induction xs with
  | nil => simp [serial]
  | cons a xs ih =>
    change (List.ofFn a ++ serial xs).length=_
    rw [List.length_append,List.length_ofFn,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
theorem col_cat (xs ys : Rows d) (i : Fin d) : col (xs++ys) i=col xs i++col ys i := by
  simp [col]
theorem serial_cat (xs ys : Rows d) : serial (xs++ys)=serial xs++serial ys := by
  simp [serial]
theorem goal_yes (F : Word → Bool) (xs : Rows d) :
    goal F xs=true ↔ ∀ i, F (col xs i)=true := by
  classical simp [goal]

theorem flat_exists (w : Word) (l : w.length=n*d) :
    ∃ xs : Rows d, xs.length=n ∧ serial xs=w := by
  induction n generalizing w with
  | zero =>
    have h : w=[] := List.length_eq_zero_iff.mp (by simpa using l)
    exact ⟨[],rfl,h.symm⟩
  | succ n ih =>
    rw [Nat.succ_mul] at l
    obtain ⟨u,v,len,rfl⟩ := factor (by omega : d≤w.length)
    rw [List.length_append] at l
    obtain ⟨xs,lx,e⟩ := ih v (by omega)
    let a := fun i : Fin d => u.get (Fin.cast len.symm i)
    have e1 : List.ofFn a=u := by
      unfold a
      rw [←List.ofFn_congr len u.get,List.ofFn_get]
    refine ⟨a::xs,by simp [lx],?_⟩
    change List.ofFn a ++ serial xs = _
    rw [e1,e]

theorem flat_unique {xs ys : Rows d} (l : xs.length=ys.length)
    (e : serial xs=serial ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => simp at l; exact (List.length_eq_zero_iff.mp l.symm).symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at l
    | cons b ys =>
      change List.ofFn a ++ serial xs = List.ofFn b ++ serial ys at e
      have q := congrArg (List.take d) e
      rw [List.take_left' (List.length_ofFn ..),List.take_left' (List.length_ofFn ..)] at q
      obtain rfl := List.ofFn_injective q
      rw [ih (Nat.succ.inj l) (List.append_cancel_left e)]

theorem all_cols (v : Fin d → Word) (l : ∀ i, (v i).length=n) :
    ∃ xs : Rows d, xs.length=n ∧ ∀ i, col xs i=v i := by
  let h := fun j : Fin n => fun i => (v i).get (Fin.cast (l i).symm j)
  refine ⟨List.ofFn h,List.length_ofFn,?_⟩
  intro i
  rw [col,List.map_ofFn]
  change List.ofFn (fun j : Fin n => (v i).get (Fin.cast (l i).symm j))=v i
  rw [←List.ofFn_congr (l i) (v i).get,List.ofFn_get]

def Solves (d n : ℕ) (F : Word → Bool) (out : Word → Bool) :=
  ∀ xs : Rows d, xs.length=n → out (serial xs)=goal F xs

theorem flat_task (d n : ℕ) (F : Word → Bool) :
    ∃ target : Word → Bool, ∀ out, Solves d n F out ↔
    ∀ x : Word, x.length=n*d → out x=target x := by
  classical
  let target := fun w : Word => decide (∃ xs : Rows d, xs.length=n ∧ serial xs=w ∧ goal F xs=true)
  have proj (xs : Rows d) (l : xs.length=n) : target (serial xs)=goal F xs := by
    apply Bool.eq_iff_iff.mpr
    simp only [target,decide_eq_true_eq]
    constructor
    · rintro ⟨ys,p,e,q⟩
      rwa [←flat_unique (p.trans l.symm) e]
    · exact fun q => ⟨xs,l,rfl,q⟩
  refine ⟨target,fun out => ⟨?_,?_⟩⟩
  · intro g x l
    obtain ⟨xs,p,rfl⟩ := flat_exists x l
    exact (g _ p).trans (proj _ p).symm
  · intro g xs l
    exact (g _ (by rw [serial_len,l])).trans (proj _ l)

#print axioms col_len
#print axioms serial_len
#print axioms col_cat
#print axioms serial_cat
#print axioms goal_yes
#print axioms flat_exists
#print axioms flat_unique
#print axioms all_cols
#print axioms flat_task
end
end Weave
