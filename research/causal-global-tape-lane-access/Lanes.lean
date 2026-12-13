import Rigidity
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Prod

namespace TapeGap
noncomputable section
open Letter

inductive Name (m L : ℕ)
  | bright
  | dark
  | lane (a : Fin m) (t : Fin L)
  deriving Fintype

open Name
variable {m L r n : ℕ}

structure Layout (m L : ℕ) : Prop where
  count : 2≤m
  room : m<L

abbrev Colors (m L : ℕ) := Fin m → Fin L → Bool

def rot {M : ℕ} (t : Fin M) (d : ℕ) : Fin M :=
  ⟨(t.val+d)%M,Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩

def base : Rule (Name m L)
  | bright, _ => bright
  | dark, _ => dark
  | lane a t, C => lane a (rot t 1)
  | lane a t, S =>
    if t.val+1<m then lane (rot a 1) (rot t 1)
    else if t.val+1=m then bright else lane a t

def paint (f : Colors m L) : Name m L → Bool
  | bright => true
  | dark => false
  | lane a t => f a t

structure Windows (f : Colors m L) (r : ℕ) : Prop where
  marked : ∀ a i, i.val<m → f a i=true
  unique : ∀ a i b j, (a≠b ∨ i≠j) → ∃ k, k≤r ∧ f a (rot i k)≠f b (rot j k)
  both : ∀ a i b, ∃ k, k≤r ∧ f a (rot i k)=b

theorem count_names (m L : ℕ) : Fintype.card (Name m L)=m*L+2 := by
  let eq : Name m L ≃ Option (Option (Fin m × Fin L)) :=
    { toFun := fun z => match z with
        | bright => none
        | dark => some none
        | lane a t => some (some (a,t))
      invFun := fun z => match z with
        | none => bright
        | some none => dark
        | some (some (a,t)) => lane a t
      left_inv := fun z => by cases z <;> rfl
      right_inv := fun z => by rcases z with _|(_|⟨a,t⟩) <;> rfl }
  rw [Fintype.card_congr eq]
  simp

theorem rotate (i : Fin L) (a b : ℕ) : rot (rot i a) b=rot i (a+b) := by
  apply Fin.ext
  simp [rot,Nat.mod_add_mod,Nat.add_assoc]

theorem shift_inj (a b : Fin L) (d : ℕ) (l : d≤L) (eq : rot a d=rot b d) : a=b := by
  have back (i : Fin L) : rot (rot i d) (L-d)=i := by
    rw [rotate,Nat.add_sub_of_le l]
    apply Fin.ext
    change (i.val+L)%L=i.val
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  rw [←back a,←back b,eq]

theorem advance (a : Fin m) (i : Fin L) (k : ℕ) :
    walk base (lane a i) (List.replicate k C)=lane a (rot i k) := by
  induction k generalizing i with
  | zero =>
    have eq : rot i 0=i := Fin.ext (by simp [rot,Nat.mod_eq_of_lt i.isLt])
    rw [eq]; rfl
  | succ k ih =>
    rw [List.replicate_succ,walk,base,ih,rotate,Nat.add_comm 1 k]

theorem move_inj (m L : ℕ) : Function.Injective (step (base (m:=m) (L:=L))) := by
  intro a b eq
  cases a <;> cases b <;> simp [step,base] at eq ⊢
  exact ⟨eq.1,shift_inj _ _ 1 (by omega) eq.2⟩

theorem early_pos (h : Layout m L) {i : Fin L} (p : i.val+1<m) :
    (rot i 1).val < m := by
  have room := h.room
  change (i.val+1)%L<m
  rwa [Nat.mod_eq_of_lt (by omega)]

theorem send_lane (h : Layout m L) (a b : Fin m) (i j : Fin L)
    (eq : base (lane a i) S=base (lane b j) S) :
    lane a i=lane b j ∨ base (lane a i) S=bright := by
  have room := h.room
  by_cases ia : i.val+1<m
  · have ri := early_pos h ia
    rw [base,ite_eq_left ia,base] at eq
    split at eq
    · have e := Name.lane.inj eq
      exact Or.inl (by rw [shift_inj _ _ 1 (by omega) e.1,shift_inj _ _ 1 (by omega) e.2])
    · split at eq
      · cases eq
      · have d := congrArg Fin.val (Name.lane.inj eq).2
        omega
  by_cases im : i.val+1=m
  · exact Or.inr (by rw [base,ite_eq_right ia,ite_eq_left im])
  rw [base,ite_eq_right ia,ite_eq_right im,base] at eq
  split at eq
  · rename_i jb
    have rj := early_pos h jb
    have d := congrArg Fin.val (Name.lane.inj eq).2
    omega
  · split at eq
    · cases eq
    · exact Or.inl eq

theorem collapse (h : Layout m L) (u v : Name m L) (ne : u≠v)
    (eq : base u S=base v S) : base u S=bright := by
  cases u with
  | bright => rfl
  | dark =>
    cases v with
    | bright => cases eq
    | dark => exact (ne rfl).elim
    | lane a t => rw [base,base] at eq;split at eq <;> try split at eq
                  all_goals cases eq
  | lane a t =>
    cases v with
    | bright => exact eq
    | dark => rw [base,base] at eq;split at eq <;> try split at eq
              all_goals cases eq
    | lane b z => exact (send_lane h _ _ _ _ eq).resolve_left ne

theorem hub (h : Layout m L) (f : Colors m L) : Hub base (paint f) bright :=
  ⟨rfl,fun _ => rfl,move_inj _ _,collapse h⟩

variable {f : Colors m L}

theorem wait_one (h : Layout m L) (w : Windows f r) (z : Name m L) :
    paint f (base z S)=paint f z := by
  cases z with
  | bright => rfl
  | dark => rfl
  | lane a t =>
    rw [base]
    split
    · rename_i e
      exact (w.marked _ _ (early_pos h e)).trans (w.marked a t (by omega)).symm
    · split
      · exact (w.marked a t (by omega)).symm
      · rfl

theorem wait_many (h : Layout m L) (w : Windows f r) (z : Name m L) (k : ℕ) :
    paint f (walk base z (List.replicate k S))=paint f z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,walk,ih,wait_one h w]

def bitAt (f : Colors m L) (z : Name m L) (k : ℕ) : Bool :=
  match z with
  | bright => true
  | dark => false
  | lane a t => f a (rot t k)

theorem tell (w : Windows f r) {x y : Name m L} (ne : x≠y) :
    ∃ k, k≤r ∧ bitAt f x k≠bitAt f y k := by
  cases x with
  | bright =>
    cases y with
    | bright => exact (ne rfl).elim
    | dark => exact ⟨0,by omega,by simp [bitAt]⟩
    | lane b j =>
      obtain ⟨k,l,p⟩ := w.both b j false
      exact ⟨k,l,by simp [bitAt,p]⟩
  | dark =>
    cases y with
    | bright => exact ⟨0,by omega,by simp [bitAt]⟩
    | dark => exact (ne rfl).elim
    | lane b j =>
      obtain ⟨k,l,p⟩ := w.both b j true
      exact ⟨k,l,by simp [bitAt,p]⟩
  | lane a i =>
    cases y with
    | bright =>
      obtain ⟨k,l,p⟩ := w.both a i false
      exact ⟨k,l,by simp [bitAt,p]⟩
    | dark =>
      obtain ⟨k,l,p⟩ := w.both a i true
      exact ⟨k,l,by simp [bitAt,p]⟩
    | lane b j =>
      exact w.unique a i b j (by by_contra! q;exact ne (by rw [q.1,q.2]))

theorem all_apart (h : Layout m L) (w : Windows f r) (le : r≤n) : apart base (paint f) n := by
  intro x y ne
  obtain ⟨k,l,diff⟩ := tell w ne
  let z := List.replicate k C ++ List.replicate (n-k) S
  have read (a : Name m L) : paint f (walk base a z)=bitAt f a k := by
    cases a with
    | bright => rw [hold (D:=base) (a:=bright) (fun _ => rfl)];rfl
    | dark => rw [hold (D:=base) (a:=dark) (fun _ => rfl)];rfl
    | lane i t => unfold z;rw [walk_join,advance,wait_many h w];rfl
  exact ⟨z,by simp [z];omega,by rwa [read,read]⟩

#print axioms count_names
#print axioms rotate
#print axioms shift_inj
#print axioms advance
#print axioms move_inj
#print axioms early_pos
#print axioms send_lane
#print axioms collapse
#print axioms hub
#print axioms wait_one
#print axioms wait_many
#print axioms tell
#print axioms all_apart
end
end TapeGap
