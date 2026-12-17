import Std

namespace Transition
set_option maxHeartbeats 2000000

def xorAll : List Bool → Bool
  | [] => false
  | b::xs => b ^^ xorAll xs

def dot : List Bool → List Bool → Bool
  | x::xs, y::ys => (x && y) ^^ dot xs ys
  | _, _ => false

theorem xor_add (u v : Bool) : (u ^^ v) ^^ v = u := by cases u <;> cases v <;> decide
theorem xor_inj (a : Bool) {b c : Bool} (h : (a ^^ b) = (a ^^ c)) : b=c := by
  cases a <;> cases b <;> cases c <;> grind

theorem xorAll_map (l : List α) (f g : α → Bool) :
    xorAll (l.map fun x => f x ^^ g x) = (xorAll (l.map f) ^^ xorAll (l.map g)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,xorAll,ih]
    generalize f x = a
    generalize g x = b
    generalize xorAll (List.map f l) = c
    generalize xorAll (List.map g l) = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem xorAll_append (l r : List Bool) :
    xorAll (l++r)=(xorAll l ^^ xorAll r) := by
  induction l with
  | nil => simp [xorAll]
  | cons a l ih =>
    simp only [List.cons_append,xorAll,ih]
    generalize xorAll l = b; generalize xorAll r = c
    cases a <;> cases b <;> cases c <;> decide

theorem xorAll_false (l : List α) : xorAll (l.map fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [xorAll,ih]

theorem xorAll_spike [DecidableEq α] (l : List α) (hn : l.Nodup)
    (i : α) (hi : i ∈ l) (f : α → Bool) :
    xorAll (l.map fun j => if j=i then f j else false) = f i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    simp only [List.nodup_cons] at hn
    simp only [List.mem_cons] at hi
    rcases hi with rfl|hm
    · have he : (l.map fun j => if j=i then f j else false) = l.map (fun _ => false) := by
        apply List.map_congr_left
        intro j hj
        simp [show j ≠ i by grind]
      simp only [List.map_cons, xorAll, he, xorAll_false, Bool.xor_false, ite_true]
    · rw [List.map_cons, xorAll, show (if a=i then f a else false) = false by simp [show a≠i by grind], Bool.false_xor]
      exact ih hn.2 hm

def eval (n : Nat) (a x : Fin n → Bool) : Bool :=
  xorAll ((List.finRange n).map fun i => a i && x i)

theorem eval_zero (n : Nat) (a : Fin n → Bool) : eval n a (fun _ => false) = false := by
  unfold eval; simp [xorAll_false]

theorem eval_unit (n : Nat) (a : Fin n → Bool) (j : Fin n) :
    eval n a (fun i => decide (i=j)) = a j := by
  unfold eval
  have he : ((List.finRange n).map fun i => a i && decide (i=j)) =
            ((List.finRange n).map fun i => if i=j then a i else false) := by
    apply List.map_congr_left
    intro i _
    by_cases h : i=j <;> simp [h]
  rw [he]
  exact xorAll_spike _ (List.nodup_finRange n) j (List.mem_finRange j) a

def row (base : (Fin n → Bool) → Bool) (a : Fin n → Bool) (c : Bool)
    (x : Fin n → Bool) : Bool := base x ^^ (eval n a x ^^ c)

theorem row_unique (base : (Fin n → Bool) → Bool) (a b : Fin n → Bool)
    (c d : Bool) : row base a c = row base b d ↔ (a=b ∧ c=d) := by
  constructor
  · intro h
    have hc := congrFun h (fun _ => false)
    simp only [row,eval_zero,Bool.false_xor] at hc
    have hc' := xor_inj _ hc
    subst d
    refine ⟨funext (fun i => ?_), rfl⟩
    have he := congrFun h (fun j => decide (j=i))
    simp only [row,eval_unit] at he
    have hh := xor_inj _ he
    cases c <;> simp_all
  · rintro ⟨rfl,rfl⟩; rfl

/-- Any two exact cut states that coincide must have identical crossing
    coefficients and offsets, irrespective of what the suffix does. -/
theorem state_requires_row {P S : Type} {n : Nat}
    (state : P → S) (out : S → (Fin n → Bool) → Bool)
    (base : (Fin n → Bool) → Bool) (a : P → Fin n → Bool) (c : P → Bool)
    (h : ∀ p, out (state p) = row base (a p) (c p))
    {p q : P} (hm : state p=state q) : a p = a q ∧ c p=c q := by
  apply (row_unique _ _ _ _ _).mp
  rw [← h p, ← h q, hm]

/-- Row coordinates and quadratic offsets update from the current pair. -/
theorem carry (t l c : Bool) (old rest term : Bool) :
    ((old ^^ rest) ^^ c) ^^ (t && (term ^^ l)) =
    (old ^^ (t && term)) ^^ (rest ^^ (c ^^ (t && l))) := by
  cases t <;> cases l <;> cases c <;> cases old <;> cases rest <;> cases term <;> decide

theorem carry_unique (a b c d : Bool) :
    (a ^^ b ^^ c ^^ d) = (a ^^ c ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem dot_append (xs ys us vs : List Bool) (h : xs.length=ys.length) :
    dot (xs++us) (ys++vs) = (dot xs ys ^^ dot us vs) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [dot]
    | cons a k => simp at h
  | cons a k ih =>
    cases ys with
    | nil => simp at h
    | cons b l =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at h
      simp only [List.cons_append,dot,ih l h]
      generalize dot k l = c
      generalize dot us vs = d
      cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem dot_swap (xs ys : List Bool) : dot xs ys = dot ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [dot,ih ys]
      have : (x && y) = (y && x) := by cases x <;> cases y <;> decide
      rw [this]

def chunkResult (xs ys : List (List Bool)) : Bool :=
  xorAll (List.zipWith dot xs ys)

inductive Aligned : List (List Bool) → List (List Bool) → Prop where
  | nil : Aligned [] []
  | cons {x y : List Bool} {xs ys : List (List Bool)} :
      x.length=y.length → Aligned xs ys → Aligned (x::xs) (y::ys)

theorem chunks_cover (xs ys : List (List Bool))
    (h : Aligned xs ys) :
    chunkResult xs ys = dot xs.flatten ys.flatten := by
  induction h with
  | nil => rfl
  | cons he _ ih =>
    simp only [chunkResult,List.zipWith_cons_cons,xorAll,List.flatten_cons,dot_append _ _ _ _ he]
    exact congrArg (fun t => _ ^^ t) ih

end Transition
