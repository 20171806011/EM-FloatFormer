import EBQFund
namespace EBQ

def atLine : List Line → Nat → Line
  | [], _ => hon
  | l :: _, 0 => l
  | _ :: ls, n+1 => atLine ls n

def marked : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n+1 => marked bs n

theorem at_mark (ls : List Line) (n : Nat) :
    marked (flags ls) n = active (atLine ls n) := by
  induction ls generalizing n with
  | nil => cases n <;> rfl
  | cons a ls ih => cases n <;> simp [marked,flags,atLine,ih]

theorem wrong_implies_mark (ls : List Line) (n : Nat) (j : Site)
    (h : out (atLine ls n) j ≠ truth j) : marked (flags ls) n = true := by
  rw [at_mark]
  have neq : atLine ls n ≠ hon := by
    intro he; rw [he,honest_at] at h; contradiction
  exact decide_eq_true neq

theorem saturated_at {ls : List Line} (hs : saturated ls) (n : Nat) :
    atLine ls n = hon ∨ atLine ls n = wrong ∨ atLine ls n = noneLine := by
  induction ls generalizing n with
  | nil => cases n <;> exact Or.inl rfl
  | cons l ls ih => cases n with
    | zero => exact hs.1
    | succ n => exact ih hs.2 n

theorem marked_fails {ls : List Line} (hs : saturated ls) (n : Nat) (j : Site)
    (h : marked (flags ls) n = true) : out (atLine ls n) j ≠ truth j := by
  rw [at_mark] at h
  rcases saturated_at hs n with he|he|he
  · rw [he] at h; exact False.elim (by revert h; decide)
  · rw [he]; exact wrong_at j
  · rw [he]; exact refuse_at j

/-- Each full root exposes one site on one line per question. -/
structure Panel (X I : Type) where
  n : I → Nat
  axis : X → I → Nat
  position : X → I → Site
  twist : I → Bool
  B : I → Nat
  A : I → Nat

variable {X I : Type}

def feasible (p : Panel X I) (rows : I → List Line) : Prop :=
  ∀ i, (rows i).length = p.n i ∧ admitted (p.twist i) (p.B i) (p.A i) (rows i)

def allowed (p : Panel X I) (m : I → List Bool) : Prop :=
  ∀ i, (m i).length = p.n i ∧ pop (m i) ≤ allowance (p.twist i) (p.B i) (p.A i)

def answerAt (p : Panel X I) (rows : I → List Line) (x : X) (i : I) : Ans :=
  out (atLine (rows i) (p.axis x i)) (p.position x i)

def lost (p : Panel X I) (rows : I → List Line) (x : X) : Prop :=
  ∃ i, answerAt p rows x i ≠ truth (p.position x i)

def hit (p : Panel X I) (m : I → List Bool) (x : X) : Prop :=
  ∃ i, marked (m i) (p.axis x i) = true

theorem extract {p : Panel X I} {rows : I → List Line} (f : feasible p rows) :
    ∃ m, allowed p m ∧ ∀ x, lost p rows x → hit p m x := by
  refine ⟨fun i => flags (rows i),fun i => ⟨(flags_length _).trans (f i).1,
    allowed_count (f i).2⟩,?_⟩
  rintro x ⟨i,hi⟩
  exact ⟨i,wrong_implies_mark (rows i) (p.axis x i) (p.position x i) hi⟩

theorem realize {p : Panel X I} {m : I → List Bool} (h : allowed p m) :
    ∃ rows, feasible p rows ∧ ∀ x, (lost p rows x ↔ hit p m x) := by
  have all := fun i => spend (h i).2
  let rows := fun i => Classical.choose (all i)
  have spec := fun i => Classical.choose_spec (all i)
  refine ⟨rows, ?_, ?_⟩
  · intro i; refine ⟨?_, (spec i).2.2⟩
    exact (flags_length _).symm.trans (congrArg List.length (spec i).1 |>.trans (h i).1)
  · intro x; constructor
    · rintro ⟨i,hi⟩; refine ⟨i,?_⟩
      rw [← (spec i).1]
      exact wrong_implies_mark _ _ (p.position x i) hi
    · rintro ⟨i,hi⟩; refine ⟨i,?_⟩
      rw [← (spec i).1] at hi
      exact marked_fails (spec i).2.1 _ _ hi

theorem exact_cover (p : Panel X I) (target : X → Prop) :
    (∃ rows, feasible p rows ∧ ∀ x, target x → lost p rows x) ↔
    (∃ m, allowed p m ∧ ∀ x, target x → hit p m x) := by
  constructor
  · rintro ⟨rows,f,l⟩; obtain ⟨m,a,h⟩ := extract f
    exact ⟨m,a,fun x t => h x (l x t)⟩
  · rintro ⟨m,a,h⟩; obtain ⟨rows,f,l⟩ := realize a
    exact ⟨rows,f,fun x t => (l x).mpr (h x t)⟩

end EBQ

#print axioms EBQ.at_mark
#print axioms EBQ.wrong_implies_mark
#print axioms EBQ.saturated_at
#print axioms EBQ.marked_fails
#print axioms EBQ.extract
#print axioms EBQ.realize
#print axioms EBQ.exact_cover
