import Std

/-! One common bit for two late questions and two candidate actions per
question. The clauses forbid putting both ends of a conflicting pair in
the color using the corresponding complete plan. -/
namespace M5.OneBit

inductive Plan | aa | ab | ba | bb
  deriving DecidableEq

/-- The first letter gives the action for query false, the second for true. -/
def action : Plan → Bool → Bool
  | .aa, _ => false
  | .bb, _ => true
  | .ab, q => q
  | .ba, q => !q

variable {H : Type}
abbrev Table (H : Type) := Bool → Bool → H → Nat

def Apart (g u v : Nat) := u + g ≤ v ∨ v + g ≤ u

def conflict (t : Table H) (g : Nat) (p : Plan) (x y : H) : Prop :=
  x ≠ y ∧ ∃ q, ¬Apart g (t q (action p q) x) (t q (action p q) y)

/-- For one shared bit, each bit value selects a complete two-query plan. -/
def valid (t : Table H) (g : Nat) (s : Bool → Plan) (m : H → Bool) : Prop :=
  ∀ q x y, x ≠ y → m x = m y →
    Apart g (t q (action (s (m x)) q) x) (t q (action (s (m x)) q) y)

/-- Conjunction over clauses (x ≠ b) OR (y ≠ b) for each conflicting pair
of the plan selected by bit b. Only the Boolean variables m(x) are unknown. -/
def cnf (t : Table H) (g : Nat) (s : Bool → Plan) (m : H → Bool) : Prop :=
  ∀ b x y, conflict t g (s b) x y → m x ≠ b ∨ m y ≠ b

theorem valid_iff_cnf (t : Table H) (g : Nat) (s : Bool → Plan) (m : H → Bool) :
    valid t g s m ↔ cnf t g s m := by
  constructor
  · intro ok b x y bad
    by_cases hx : m x = b
    · right
      intro hy
      obtain ⟨ne,q,clash⟩ := bad
      have h := ok q x y ne (hx.trans hy.symm)
      rw [hx] at h
      exact clash h
    · exact Or.inl hx
  · intro sat q x y ne eq
    apply Classical.byContradiction
    intro clash
    exact (sat (m x) x y ⟨ne,q,clash⟩).elim (fun bad => bad rfl) (fun bad => bad eq.symm)

def plans : List (Plan × Plan) := [
  (.aa,.aa),(.aa,.ab),(.aa,.ba),(.aa,.bb),(.ab,.ab),
  (.ab,.ba),(.ab,.bb),(.ba,.ba),(.ba,.bb),(.bb,.bb)]

def select (p : Plan × Plan) (b : Bool) := if b then p.2 else p.1

theorem ten_plans : plans.length = 10 ∧ plans.Nodup := by decide

theorem plan_pair_complete (p r : Plan) : (p,r) ∈ plans ∨ (r,p) ∈ plans := by
  cases p <;> cases r <;> decide

/-- Labels can be interchanged. Thus ten SAT instances suffice, including
the four instances that assign the same plan to both labels. -/
theorem feasible_iff_ten_cnf (t : Table H) (g : Nat) :
    (∃ s m, valid t g s m) ↔ ∃ p ∈ plans, ∃ m, cnf t g (select p) m := by
  constructor
  · rintro ⟨s,m,ok⟩
    rcases plan_pair_complete (s false) (s true) with straight | swapped
    · refine ⟨_,straight,m,?_⟩
      have e : select (s false,s true) = s := by funext b; cases b <;> rfl
      exact e ▸ (valid_iff_cnf t g s m).mp ok
    · refine ⟨_,swapped,fun x => !(m x),?_⟩
      intro b x y bad
      have e : select (s true,s false) b = s (!b) := by cases b <;> rfl
      rw [e] at bad
      rcases (valid_iff_cnf t g s m).mp ok (!b) x y bad with hx | hy
      · left; cases b <;> cases h : m x <;> simp_all
      · right; cases b <;> cases h : m y <;> simp_all
  · rintro ⟨p,_,m,sat⟩
    exact ⟨select p,m,(valid_iff_cnf t g (select p) m).mpr sat⟩

/-- The literal (x,b) means that x uses label b. -/
def arc (t : Table H) (g : Nat) (s : Bool → Plan) (u v : H × Bool) : Prop :=
  v.2 = !u.2 ∧ conflict t g (s u.2) u.1 v.1

private theorem conflict_symm {t : Table H} {g : Nat} {p : Plan} {x y : H}
    (h : conflict t g p x y) : conflict t g p y x := by
  obtain ⟨ne,q,clash⟩ := h
  exact ⟨Ne.symm ne,q,fun good => clash (good.elim Or.inr Or.inl)⟩

inductive Path {V : Type} (edge : V → V → Prop) : V → V → Prop
  | refl (u) : Path edge u u
  | step {u v w} : Path edge u v → edge v w → Path edge u w

private theorem propagate {t : Table H} {g : Nat} {s : Bool → Plan} {m : H → Bool}
    (h : cnf t g s m) {u v : H × Bool} (p : Path (arc t g s) u v) (hu : m u.1 = u.2) :
    m v.1 = v.2 := by
  induction p with
  | refl => exact hu
  | @step z w _ edge ih =>
    have hz := ih
    have bad := (h z.2 z.1 w.1 edge.2).resolve_left (fun ne => ne hz)
    rw [edge.1]
    cases e : z.2 <;> cases f : m w.1 <;> simp_all

/-- A pair of opposite literal paths certifies unsatisfiability for the
specified plan pair. The length of each witness is unrestricted. -/
theorem opposite_paths_refute (t : Table H) (g : Nat) (s : Bool → Plan) (x : H)
    (fwd : Path (arc t g s) (x,false) (x,true))
    (rev : Path (arc t g s) (x,true) (x,false)) :
    ¬∃ m, valid t g s m := by
  rintro ⟨m,ok⟩
  have sat := (valid_iff_cnf t g s m).mp ok
  cases e : m x with
  | false => have bad := propagate sat fwd e; change m x = true at bad; simp_all
  | true => have bad := propagate sat rev e; change m x = false at bad; simp_all

/-- Topologically ordered SCC identifiers provide a positive certificate.
Only monotonicity on arcs and separation of the opposite literals are used. -/
theorem ordered_components_give_code (t : Table H) (g : Nat) (s : Bool → Plan)
    (rank : H × Bool → Nat) (mono : ∀ u v, arc t g s u v → rank u ≤ rank v)
    (apart : ∀ x, rank (x,false) ≠ rank (x,true)) :
    ∃ m, valid t g s m := by
  let m (x : H) := decide (rank (x,false) < rank (x,true))
  have chosen (x : H) (b : Bool) (hx : m x = b) : rank (x,!b) < rank (x,b) := by
    have ne := apart x
    cases b <;> simp [m] at hx ⊢ <;> omega
  refine ⟨m,(valid_iff_cnf t g s m).mpr ?_⟩
  intro b x y h
  by_cases hx : m x = b
  · right
    intro hy
    have a := mono (x,b) (y,!b) ⟨rfl,h⟩
    have c := mono (y,b) (x,!b) ⟨rfl,conflict_symm h⟩
    have := chosen x b hx
    have := chosen y b hy
    omega
  · exact Or.inl hx

#print axioms valid_iff_cnf
#print axioms ten_plans
#print axioms plan_pair_complete
#print axioms feasible_iff_ten_cnf
#print axioms opposite_paths_refute
#print axioms ordered_components_give_code

#print axioms conflict_symm
#print axioms propagate

end M5.OneBit
