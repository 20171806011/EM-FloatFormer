import Lock
import Mathlib.Tactic.DeriveFintype

namespace Separation
noncomputable section
open Letter

inductive Name (L : ℕ)
  | bright
  | dark
  | clock (i : Fin L)
  deriving Fintype

open Name
variable {L n r : ℕ}
def c0 (h : 4≤L) : Fin L := ⟨0,by omega⟩
def c1 (h : 4≤L) : Fin L := ⟨1,by omega⟩
def last (h : 4≤L) : Fin L := ⟨L-1,by omega⟩
def rot (i : Fin L) (k : ℕ) : Fin L :=
  ⟨(i.val+k)%L,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def base : Rule (Name L)
  | bright, _ => bright
  | dark, _ => dark
  | clock i, C => clock (rot i 1)
  | clock i, S => if i.val=0 then bright else clock (rot i 1)
  | clock i, H => if i.val=0 then clock (rot i 1)
      else if i.val+1=L then bright else clock i

def script (h : 4≤L) (f : Fin L → Bool) : Script (Name L) where
  start := clock (c0 h)
  head := fun x => match x with
    | S => dark
    | _ => clock (c1 h)
  next := base
  out := fun z => match z with
    | bright => true
    | dark => false
    | clock i => f i

structure Marked (h : 4≤L) (f : Fin L → Bool) : Prop where
  first : f (c0 h)=true
  one : f (c1 h)=true
  endpt : f (last h)=true

/-- Cyclic binary windows tell all positions apart and neither bit is missing. -/
structure Windows (f : Fin L → Bool) (r : ℕ) : Prop where
  unique : ∀ i j, i≠j → ∃ k, k≤r ∧ f (rot i k)≠f (rot j k)
  both : ∀ i b, ∃ k, k≤r ∧ f (rot i k)=b

variable {h : 4≤L} {f : Fin L → Bool}

theorem count_names (L : ℕ) : Fintype.card (Name L)=L+2 := by
  let eq : Name L ≃ Option (Option (Fin L)) :=
    { toFun := fun z => match z with
        | bright => none
        | dark => some none
        | clock i => some (some i)
      invFun := fun z => match z with
        | none => bright
        | some none => dark
        | some (some i) => clock i
      left_inv := fun z => by cases z <;> rfl
      right_inv := fun z => by rcases z with _|(_|i) <;> rfl }
  rw [Fintype.card_congr eq]
  simp

theorem rotate (i : Fin L) (a b : ℕ) : rot (rot i a) b=rot i (a+b) := by
  apply Fin.ext
  simp [rot,Nat.mod_add_mod,Nat.add_assoc]

theorem from_zero (h : 4≤L) : rot (c0 h) 1=c1 h := by
  apply Fin.ext
  simp [rot,c0,c1,Nat.mod_eq_of_lt (by omega : 1<L)]

theorem forward_clock (i : Fin L) (k : ℕ) :
    walk base (clock i) (List.replicate k C)=clock (rot i k) := by
  induction k generalizing i with
  | zero =>
    have eq : rot i 0=i := Fin.ext (by simp [rot,Nat.mod_eq_of_lt i.isLt])
    rw [eq]; rfl
  | succ k ih =>
    rw [List.replicate_succ,walk,base,ih,rotate,Nat.add_comm 1 k]

theorem stay_one (h : 4≤L) (k : ℕ) :
    walk base (clock (c1 h)) (List.replicate k H)=clock (c1 h) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq : base (clock (c1 h)) H=clock (c1 h) := by
      simp [base,c1,show 1+1≠L by omega]
    rwa [List.replicate_succ,walk,eq]

theorem stay_A (n : ℕ) : walk base (bright : Name L) (List.replicate n H)=bright := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem hold_color (mark : Marked h f) (i : Fin L) (n : ℕ) :
    (script h f).out (walk base (clock i) (List.replicate n H)) = f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,walk,base]
    split
    · rename_i a
      have eq : i=c0 h := Fin.ext a
      rw [eq,from_zero,stay_one,mark.first]
      exact mark.one
    · split
      · rename_i b
        have eq : i=last h := Fin.ext (by change i.val=L-1;omega)
        rw [eq,stay_A,mark.endpt]
        rfl
      · exact ih

theorem read_clock (mark : Marked h f) (i : Fin L) (n k : ℕ) :
    (script h f).out (walk (script h f).next (clock i)
      (List.replicate k C++List.replicate (n-k) H)) = f (rot i k) := by
  rw [walk_join]
  exact (congrArg (fun z => (script h f).out (walk base z (List.replicate (n-k) H)))
    (forward_clock i k)).trans (hold_color mark _ _)

theorem clock_lock (mark : Marked h f) :
    Lock (script h f) bright dark (clock (c0 h)) := by
  refine ⟨(by intro eq; cases eq),fun _ => rfl,fun _ => rfl,?_,rfl,?_,rfl,(by intro eq; cases eq),?_⟩
  · rintro (_|_|i) z
    · exact Or.inl rfl
    · exact Or.inr rfl
    by_cases g : i.val=0
    · have p : base (clock i) C=base (clock i) S := z C S
      simp [base,g] at p
    · have p : base (clock i) C=base (clock i) H := z C H
      by_cases l : i.val+1=L
      · simp [base,g,l] at p
      · simp [base,g,l] at p
        have lt : i.val+1<L := by omega
        have eq : (i.val+1)%L=i.val := congrArg Fin.val p
        rw [Nat.mod_eq_of_lt lt] at eq
        omega
  · rintro (_|_|i) ne
    · rfl
    · rfl
    have nz : i.val≠0 := fun a => ne (congrArg clock (Fin.ext a))
    exact ite_eq_right nz
  · intro n
    exact (hold_color mark (c1 h) n).trans mark.one


def testBit (f : Fin L → Bool) (z : Name L) (k : ℕ) : Bool :=
  match z with
  | bright => true
  | dark => false
  | clock i => f (rot i k)

theorem tell (w : Windows f r) {z u : Name L} (ne : z≠u) :
    ∃ k, k≤r ∧ testBit f z k≠testBit f u k := by
  cases z with
  | bright =>
    cases u with
    | bright => exact (ne rfl).elim
    | dark => exact ⟨0,by omega,by simp [testBit]⟩
    | clock i =>
      obtain ⟨k,l,p⟩ := w.both i false
      exact ⟨k,l,by simp [testBit,p]⟩
  | dark =>
    cases u with
    | bright => exact ⟨0,by omega,by simp [testBit]⟩
    | dark => exact (ne rfl).elim
    | clock i =>
      obtain ⟨k,l,p⟩ := w.both i true
      exact ⟨k,l,by simp [testBit,p]⟩
  | clock i =>
    cases u with
    | bright =>
      obtain ⟨k,l,p⟩ := w.both i false
      exact ⟨k,l,by simp [testBit,p]⟩
    | dark =>
      obtain ⟨k,l,p⟩ := w.both i true
      exact ⟨k,l,by simp [testBit,p]⟩
    | clock j => exact w.unique i j (fun eq => ne (congrArg clock eq))

theorem cycle_apart (mark : Marked h f) (w : Windows f r) (nr : r≤n) :
    apart (script h f) n := by
  intro z u ne
  obtain ⟨k,l,diff⟩ := tell w ne
  let y := List.replicate k C++List.replicate (n-k) H
  have read (a : Name L) : (script h f).out (walk (script h f).next a y) = testBit f a k := by
    cases a with
    | bright => rw [constant_walk (clock_lock mark).fixedA]; rfl
    | dark => rw [constant_walk (clock_lock mark).fixedB]; rfl
    | clock i => exact read_clock mark i n k
  exact ⟨y,by simp [y];omega,by rwa [read,read]⟩

theorem near_end (h : 4≤L) :
    rot (c1 h) (L-2)=last h := by
  apply Fin.ext
  change (1+(L-2))%L=L-1
  rw [Nat.mod_eq_of_lt (by omega : 1+(L-2)<L)]
  omega

def atEnd (L : ℕ) : Word := C::(List.replicate (L-2) C++[H])

theorem access_A (h : 4≤L) (f : Fin L → Bool) :
    loc (script h f) (atEnd L)=bright := by
  change walk base (clock (c1 h)) (List.replicate (L-2) C++[H])=bright
  rw [walk_join,forward_clock,near_end,walk]
  simp [base,last,show L-1≠0 by omega,show L-1+1=L by omega,walk]

theorem clock_reach (h : 4≤L) (f : Fin L → Bool) (l : L≤n) : reaches (script h f) n := by
  intro z
  cases z with
  | bright =>
    have len : (atEnd L).length=L := by simp [atEnd]; omega
    refine ⟨atEnd L++List.replicate (n-L) H,by simp [len];omega,?_⟩
    rw [loc_join _ (by omega),access_A]
    exact stay_A _
  | dark =>
    refine ⟨S::List.replicate (n-1) H,by simp; omega,?_⟩
    exact constant_walk (P:=script h f) (z:=dark) (fun _ => rfl) _
  | clock i =>
    obtain ⟨k,kl,eq⟩ : ∃ k, k<L ∧ rot (c1 h) k=i := by
      by_cases a : i.val=0
      · refine ⟨L-1,by omega,Fin.ext ?_⟩
        change (1+(L-1))%L=i.val
        rw [show 1+(L-1)=L by omega,Nat.mod_self,a]
      · refine ⟨i.val-1,by omega,Fin.ext ?_⟩
        change (1+(i.val-1))%L=i.val
        rw [show 1+(i.val-1)=i.val by omega,Nat.mod_eq_of_lt i.isLt]
    refine ⟨C::(List.replicate (n-k-1) H++List.replicate k C),by simp; omega,?_⟩
    change walk base (clock (c1 h)) (_++_)=_
    rw [walk_join,stay_one,forward_clock,eq]

theorem all_cuts (mark : Marked h f) (w : Windows f r) (nr : r+2≤n) :
    saturated (script h f) L n ∧ saturated (script h f) (L+1) (n-1) ∧
      saturated (script h f) (L+2) (n-2) := by
  exact ⟨full (by omega) (clock_reach h f le_rfl) (cycle_apart mark w (by omega)),
    full (by omega) (clock_reach h f (by omega)) (cycle_apart mark w (by omega)),
    full (by omega) (clock_reach h f (by omega)) (cycle_apart mark w (by omega))⟩

theorem deterministic_cost {V : Type} [Fintype V] {d : Rule V} {s : V} {o : V → Bool}
    (mark : Marked h f) (w : Windows f r) (nr : r+2≤n) (even : ∃ m, L=2*m)
    (sol : exactAt (script h f) (L+n) d s o) : L+3≤Fintype.card V := by
  have k := lower (clock_lock mark) (j:=L) (k:=n-2) (by omega) even (by omega)
    (clock_reach h f le_rfl) (clock_reach h f (by omega)) (clock_reach h f (by omega))
    (cycle_apart mark w (by omega)) (cycle_apart mark w (by omega))
    (cycle_apart mark w (by omega)) sol
  rw [count_names] at k
  omega

#print axioms count_names
#print axioms rotate
#print axioms from_zero
#print axioms forward_clock
#print axioms stay_one
#print axioms stay_A
#print axioms hold_color
#print axioms read_clock
#print axioms clock_lock
#print axioms tell
#print axioms cycle_apart
#print axioms near_end
#print axioms access_A
#print axioms clock_reach
#print axioms all_cuts
#print axioms deterministic_cost
end
end Separation
