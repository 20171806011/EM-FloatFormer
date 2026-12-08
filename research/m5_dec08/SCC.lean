import OneBit

/-! Finite implication graphs. A component receives the binary encoding of
its reflexive predecessor set in a fixed list of all vertices. No presumed
ordering of the components, or external SCC certificate, is required. -/
namespace M5.SCC

open M5.OneBit (Path)
variable {V H : Type}

/-- A fixed-length binary membership vector, interpreted as a natural. -/
def digest (p : V → Bool) : List V → Nat
  | [] => 0
  | v :: vs => 2 * digest p vs + if p v then 1 else 0

theorem digest_mono (vs : List V) {p r : V → Bool}
    (incl : ∀ x ∈ vs, p x = true → r x = true) : digest p vs ≤ digest r vs := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have t := ih (fun y hy => incl y (List.mem_cons_of_mem _ hy))
    have h := incl x (by simp)
    cases hp : p x <;> cases hr : r x <;> simp [digest,hp,hr] at h ⊢ <;> omega

theorem digest_inj_on (vs : List V) {p r : V → Bool} (same : digest p vs = digest r vs) :
    ∀ x ∈ vs, p x = r x := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    have both : p x = r x ∧ digest p xs = digest r xs := by
      cases hp : p x <;> cases hr : r x <;> simp [digest,hp,hr] at same ⊢ <;> omega
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · exact h ▸ both.1
    · exact ih both.2 y h

theorem path_trans {e : V → V → Prop} {x y z : V}
    (a : Path e x y) (b : Path e y z) : Path e x z := by
  induction b with
  | refl => exact a
  | step _ step ih => exact ih.step step

/-- The integer is a proof construction. SCC labels from any correctly
computed topological ordering are also sufficient for the final assignment. -/
noncomputable def rank (vs : List V) (edge : V → V → Prop) (v : V) : Nat := by
  classical
  exact digest (fun u => decide (Path edge u v)) vs

theorem rank_mono (vs : List V) (edge : V → V → Prop) {x y : V}
    (path : Path edge x y) : rank vs edge x ≤ rank vs edge y := by
  classical
  apply digest_mono
  intro z _ h
  exact decide_eq_true (path_trans (of_decide_eq_true h) path)

theorem same_rank_iff_scc (vs : List V) (complete : ∀ v, v ∈ vs)
    (edge : V → V → Prop) (x y : V) :
    rank vs edge x = rank vs edge y ↔ Path edge x y ∧ Path edge y x := by
  classical
  constructor
  · intro h
    have bits := digest_inj_on vs h
    have bx := bits x (complete x)
    have by' := bits y (complete y)
    exact ⟨of_decide_eq_true (bx ▸ decide_eq_true (Path.refl x)),
      of_decide_eq_true (by'.symm ▸ decide_eq_true (Path.refl y))⟩
  · rintro ⟨a,b⟩
    exact Nat.le_antisymm (rank_mono vs edge a) (rank_mono vs edge b)

private theorem path_preserves {edge : V → V → Prop} {v : V → Bool}
    (keep : ∀ x y, edge x y → v x = true → v y = true)
    {x y} (h : Path edge x y) (hx : v x = true) : v y = true := by
  induction h with
  | refl => exact hx
  | step _ e ih => exact keep _ _ e ih

/-- The SCC criterion on any finite skew-symmetric implication graph.
The constructed assignment has true literals above their opposites. -/
theorem sat_iff_no_opposite_scc (vs : List V) (complete : ∀ v, v ∈ vs)
    (edge : V → V → Prop) (opp : V → V) (invol : ∀ v, opp (opp v) = v)
    (skew : ∀ x y, edge x y → edge (opp y) (opp x)) :
    (∃ value : V → Bool, (∀ v, value (opp v) = !(value v)) ∧
      ∀ x y, edge x y → value x = true → value y = true) ↔
    ∀ v, ¬ (Path edge v (opp v) ∧ Path edge (opp v) v) := by
  constructor
  · rintro ⟨value,comp,keep⟩ v ⟨fwd,rev⟩
    cases hv : value v with
    | true =>
      have := path_preserves keep fwd hv
      simp [comp, hv] at this
    | false =>
      have := path_preserves keep rev (by simp [comp, hv])
      simp_all
  · intro apart
    let r := rank vs edge
    let value (v : V) := decide (r (opp v) < r v)
    have ne (v : V) : r v ≠ r (opp v) :=
      fun e => apart v ((same_rank_iff_scc vs complete edge v _).mp e)
    refine ⟨value, ?_, ?_⟩
    · intro v
      have := ne v
      by_cases h : r (opp v) < r v
      · have h' : ¬r v < r (opp v) := by omega
        simp [value, invol, h, h']
      · have h' : r v < r (opp v) := by omega
        simp [value, invol, h, h']
    · intro x y e hx
      have a : r x ≤ r y := rank_mono vs edge ((Path.refl x).step e)
      have b : r (opp y) ≤ r (opp x) := rank_mono vs edge ((Path.refl _).step (skew _ _ e))
      exact decide_eq_true (Nat.lt_of_le_of_lt b (Nat.lt_of_lt_of_le (of_decide_eq_true hx) a))

/-- Enumerate both literals per history, including when the history set is empty. -/
def literals (rows : List H) : List (H × Bool) := rows.flatMap fun x => [(x,false),(x,true)]

private theorem literals_complete (rows : List H) (complete : ∀ x, x ∈ rows) :
    ∀ v, v ∈ literals rows := by
  rintro ⟨x,b⟩
  apply List.mem_flatMap.mpr
  exact ⟨x, complete x, by cases b <;> simp⟩

/-- Exact criterion on the actual fold-separation table and its literal arcs. -/
theorem valid_iff_noncontradictory (rows : List H) (complete : ∀ x, x ∈ rows)
    (t : OneBit.Table H) (g : Nat) (s : Bool → OneBit.Plan) :
    (∃ m, OneBit.valid t g s m) ↔ ∀ x,
      ¬ (Path (OneBit.arc t g s) (x,false) (x,true) ∧
         Path (OneBit.arc t g s) (x,true) (x,false)) := by
  constructor
  · rintro yes x ⟨fwd,rev⟩
    exact OneBit.opposite_paths_refute t g s x fwd rev yes
  · intro separate
    let vs := literals rows
    let e := OneBit.arc t g s
    apply OneBit.ordered_components_give_code t g s (rank vs e)
    · exact fun x _ h => rank_mono vs e ((Path.refl x).step h)
    · intro x eq
      exact separate x ((same_rank_iff_scc vs (literals_complete rows complete) e _ _).mp eq)

/-- The finite integer-offset problem with two queries and two actions is
one-bit feasible iff one of ten graph instances passes the SCC test. -/
theorem ten_iff_noncontradictory (rows : List H) (complete : ∀ x, x ∈ rows)
    (t : OneBit.Table H) (g : Nat) :
    (∃ s m, OneBit.valid t g s m) ↔ ∃ p ∈ OneBit.plans, ∀ x,
      ¬ (Path (OneBit.arc t g (OneBit.select p)) (x,false) (x,true) ∧
         Path (OneBit.arc t g (OneBit.select p)) (x,true) (x,false)) := by
  rw [OneBit.feasible_iff_ten_cnf]
  constructor
  · rintro ⟨p, hp, m, sat⟩
    exact ⟨p,hp,(valid_iff_noncontradictory rows complete t g _).mp
      ⟨m,(OneBit.valid_iff_cnf ..).mpr sat⟩⟩
  · rintro ⟨p,hp,ok⟩
    obtain ⟨m,h⟩ := (valid_iff_noncontradictory rows complete t g _).mpr ok
    exact ⟨p,hp,m,(OneBit.valid_iff_cnf ..).mp h⟩

#print axioms digest_mono
#print axioms digest_inj_on
#print axioms path_trans
#print axioms rank_mono
#print axioms same_rank_iff_scc
#print axioms sat_iff_no_opposite_scc
#print axioms valid_iff_noncontradictory
#print axioms ten_iff_noncontradictory



/-! Independently executable decision procedure. Each pivot materializes the
new table before processing the next one. Association lists keep this small
implementation generic in the vertex type. -/

abbrev Rel (V : Type) := V → V → Bool

def pivot (r : Rel V) (z x y : V) : Bool := r x y || (r x z && r z y)

private theorem pivot_iff {r : Rel V} {z x y : V} : pivot r z x y = true ↔
    r x y = true ∨ r x z = true ∧ r z y = true := by simp [pivot]

private def through (r : Rel V) (v : V) : Prop :=
  ∀ x y, r x v = true → r v y = true → r x y = true

private theorem pivot_closes (r : Rel V) (z : V) : through (pivot r z) z := by
  intro x y hx hy
  apply pivot_iff.mpr
  right
  exact ⟨(pivot_iff.mp hx).elim id And.left, (pivot_iff.mp hy).elim id And.right⟩

private theorem pivot_preserves (r : Rel V) (v z : V) (h : through r v) :
    through (pivot r z) v := by
  intro x y hx hy
  apply pivot_iff.mpr
  rcases pivot_iff.mp hx with a | ⟨b,c⟩ <;> rcases pivot_iff.mp hy with d | ⟨e,f⟩
  · exact Or.inl (h _ _ a d)
  · exact Or.inr ⟨h _ _ a e,f⟩
  · exact Or.inr ⟨b,h _ _ c d⟩
  · exact Or.inr ⟨b,f⟩

private theorem lookup_values [DecidableEq V] {B : Type} (f : V → B)
    (xs : List V) {x : V} (h : x ∈ xs) :
    ((xs.map (fun y => (y,f y))).lookup x) = some (f x) := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with eq | ht
    · subst x; simp
    · by_cases eq : y=x
      · subst x; simp
      · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm eq), ih ht]

abbrev Matrix (V : Type) := List (V × List (V × Bool))

def materialize (vs : List V) (r : Rel V) : Matrix V :=
  vs.map fun x => (x, vs.map (fun y => (y,r x y)))

def entry [DecidableEq V] (m : Matrix V) (x y : V) : Bool :=
  (((m.lookup x).getD []).lookup y).getD false

private theorem materialize_eq [DecidableEq V] (vs : List V) (complete : ∀ v, v ∈ vs)
    (r : Rel V) : entry (materialize vs r) = r := by
  funext x y
  simp only [entry,materialize,lookup_values _ vs (complete x), Option.getD_some,
    lookup_values _ vs (complete y)]

private theorem fold_matrix [DecidableEq V] (vs : List V) (complete : ∀ v, v ∈ vs)
    (pivs : List V) (m : Matrix V) :
    entry (pivs.foldl (fun s z => materialize vs (pivot (entry s) z)) m)
      = pivs.foldl pivot (entry m) := by
  induction pivs generalizing m with
  | nil => rfl
  | cons z xs ih => simp only [List.foldl_cons, ih,materialize_eq vs complete]

private theorem fold_spec (xs : List V) (edge : V → V → Prop) (r : Rel V)
    (sound : ∀ x y, r x y = true → Path edge x y) :
    let s := xs.foldl pivot r
    (∀ x y, r x y = true → s x y = true) ∧ (∀ x y, s x y = true → Path edge x y) ∧
    (∀ z, through r z → through s z) ∧ (∀ z ∈ xs, through s z) := by
  induction xs generalizing r with
  | nil => exact ⟨fun _ _ h => h,sound,fun _ h => h,by simp⟩
  | cons z xs ih =>
    obtain ⟨extend, ok, keep, done⟩ := ih (pivot r z) (by
      intro x y h
      rcases pivot_iff.mp h with h | ⟨h₁,h₂⟩
      · exact sound _ _ h
      · exact path_trans (sound _ _ h₁) (sound _ _ h₂))
    refine ⟨fun _ _ h => extend _ _ (pivot_iff.mpr (Or.inl h)),ok,
      fun w hw => keep w (pivot_preserves _ w z hw),?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with h | h
    · exact h ▸ keep z (pivot_closes r z)
    · exact done w h

/-- Warshall transitive closure with reflexive diagonal. -/
def closureTable [DecidableEq V] (vs : List V) (arcs : Rel V) : Matrix V :=
  vs.foldl (fun m z => materialize vs (pivot (entry m) z))
    (materialize vs (fun x y => decide (x=y) || arcs x y))

def reach [DecidableEq V] (vs : List V) (arcs : Rel V) : Rel V :=
  entry (closureTable vs arcs)

theorem reach_iff [DecidableEq V] (vs : List V) (complete : ∀ v, v ∈ vs)
    (arcs : Rel V) (x y : V) :
    reach vs arcs x y = true ↔ Path (fun u v => arcs u v = true) x y := by
  let e := fun x y => arcs x y = true
  let r := fun x y => decide (x=y) || arcs x y
  have sound : ∀ x y, r x y = true → Path e x y := by
    intro x y h
    rcases Bool.or_eq_true_iff.mp h with eq | h
    · exact (of_decide_eq_true eq) ▸ Path.refl x
    · exact (Path.refl x).step h
  obtain ⟨extend,ok,_,closed⟩ := fold_spec vs e r sound
  simp only [reach,closureTable,fold_matrix vs complete,materialize_eq vs complete]
  constructor
  · exact ok x y
  · intro path
    induction path with
    | refl => exact extend _ _ (by simp [r])
    | @step z w _ a ih => exact closed z (complete z) _ _ ih (extend z w (by simp [r,a]))

/-- Computable literal arcs for the actual two-query separation table. -/
def arcTest [DecidableEq H] (t : OneBit.Table H) (g : Nat) (s : Bool → OneBit.Plan)
    (u v : H × Bool) : Bool :=
  let bad (q : Bool) := decide (¬(t q (OneBit.action (s u.2) q) u.1 + g ≤ t q (OneBit.action (s u.2) q) v.1 ∨
                                 t q (OneBit.action (s u.2) q) v.1 + g ≤ t q (OneBit.action (s u.2) q) u.1))
  decide (v.2 = !u.2 ∧ u.1 ≠ v.1) && (bad false || bad true)

theorem arcTest_iff [DecidableEq H] (t : OneBit.Table H) (g : Nat) (s : Bool → OneBit.Plan)
    (u v : H × Bool) : arcTest t g s u v = true ↔ OneBit.arc t g s u v := by
  simp only [arcTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    OneBit.arc, OneBit.conflict, OneBit.Apart]
  constructor
  · rintro ⟨⟨sign,ne⟩, h | h⟩
    · exact ⟨sign,ne,false,h⟩
    · exact ⟨sign,ne,true,h⟩
  · rintro ⟨sign,ne,q,h⟩
    refine ⟨⟨sign,ne⟩,?_⟩
    cases q
    · exact Or.inl h
    · exact Or.inr h

private theorem lit_reach [DecidableEq H] (rows : List H) (complete : ∀ x, x ∈ rows)
    (t : OneBit.Table H) (g : Nat) (s : Bool → OneBit.Plan) (u v : H × Bool) :
    reach (literals rows) (arcTest t g s) u v = true ↔ Path (OneBit.arc t g s) u v := by
  rw [reach_iff _ (literals_complete rows complete)]
  have eq : (fun u v => arcTest t g s u v = true) = OneBit.arc t g s := by
    funext x y
    exact propext (arcTest_iff t g s x y)
  rw [eq]

def planTest [DecidableEq H] (rows : List H) (t : OneBit.Table H) (g : Nat)
    (p : OneBit.Plan × OneBit.Plan) : Bool :=
  let tbl := closureTable (literals rows) (arcTest t g (OneBit.select p))
  rows.all fun x => !(entry tbl (x,false) (x,true) && entry tbl (x,true) (x,false))

private theorem planTest_iff [DecidableEq H] (rows : List H) (complete : ∀ x, x ∈ rows)
    (t : OneBit.Table H) (g : Nat) (p : OneBit.Plan × OneBit.Plan) :
    planTest rows t g p = true ↔ ∀ x, ¬ (Path (OneBit.arc t g (OneBit.select p)) (x,false) (x,true) ∧
      Path (OneBit.arc t g (OneBit.select p)) (x,true) (x,false)) := by
  change (rows.all (fun x => !(reach (literals rows) (arcTest t g (OneBit.select p)) (x,false) (x,true) &&
    reach (literals rows) (arcTest t g (OneBit.select p)) (x,true) (x,false)))) = true ↔ _
  simp only [List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true,
    lit_reach rows complete, complete, forall_const]

/-- Actual Boolean decision of one-bit feasibility. -/
def oneBitTest [DecidableEq H] (rows : List H) (t : OneBit.Table H) (g : Nat) : Bool :=
  OneBit.plans.any (planTest rows t g)

theorem oneBitTest_iff [DecidableEq H] (rows : List H) (complete : ∀ x, x ∈ rows)
    (t : OneBit.Table H) (g : Nat) :
    oneBitTest rows t g = true ↔ ∃ s m, OneBit.valid t g s m := by
  rw [ten_iff_noncontradictory rows complete, oneBitTest, List.any_eq_true]
  simp only [planTest_iff rows complete]

/-- Produce the bit for each history using the verified reachability table. -/
def extractBits [DecidableEq H] (rows : List H) (t : OneBit.Table H) (g : Nat)
    (p : OneBit.Plan × OneBit.Plan) : H → Bool :=
  let vs := literals rows
  let tbl := closureTable vs (arcTest t g (OneBit.select p))
  let score := fun v => digest (fun u => entry tbl u v) vs
  fun x => decide (score (x,false) < score (x,true))

theorem extractBits_valid [DecidableEq H] (rows : List H) (complete : ∀ x, x ∈ rows)
    (t : OneBit.Table H) (g : Nat) (p : OneBit.Plan × OneBit.Plan)
    (passes : planTest rows t g p = true) :
    OneBit.valid t g (OneBit.select p) (extractBits rows t g p) := by
  classical
  let vs := literals rows
  let s := OneBit.select p
  let edge := OneBit.arc t g s
  let r := rank vs edge
  let m := extractBits rows t g p
  have score (v : H × Bool) :
      digest (fun u => reach vs (arcTest t g s) u v) vs = r v := by
    apply congrArg (fun f => digest f vs)
    funext u
    apply Bool.eq_iff_iff.mpr
    simpa using lit_reach rows complete t g s u v
  have me (x : H) : m x = decide (r (x,false) < r (x,true)) := by
    unfold m extractBits
    rw [← score (x,false), ← score (x,true)]
    rfl
  have apart := (planTest_iff rows complete t g p).mp passes
  have chosen (x : H) (b : Bool) (hx : m x = b) : r (x,!b) < r (x,b) := by
    have ne : r (x,false) ≠ r (x,true) := fun eq =>
      apart x ((same_rank_iff_scc vs (literals_complete rows complete) edge _ _).mp eq)
    rw [me] at hx
    cases b <;> simp at hx ⊢ <;> omega
  apply (OneBit.valid_iff_cnf ..).mpr
  intro b x y h
  by_cases hx : m x = b
  · right
    intro hy
    have h' : OneBit.conflict t g (s b) y x := by
      obtain ⟨ne,q,clash⟩ := h
      exact ⟨Ne.symm ne,q,fun good => clash (good.elim Or.inr Or.inl)⟩
    have a : r (x,b) ≤ r (y,!b) := rank_mono vs edge ((Path.refl _).step ⟨rfl,h⟩)
    have c : r (y,b) ≤ r (x,!b) := rank_mono vs edge ((Path.refl _).step ⟨rfl,h'⟩)
    have := chosen x b hx
    have := chosen y b hy
    omega
  · exact Or.inl hx

/-- Return actual joint plans and the shared encoder, or none. -/
def solve [DecidableEq H] (rows : List H) (t : OneBit.Table H) (g : Nat) :
    Option ((OneBit.Plan × OneBit.Plan) × (H → Bool)) :=
  (OneBit.plans.find? (planTest rows t g)).map fun p => (p,extractBits rows t g p)

theorem solve_sound [DecidableEq H] (rows : List H) (complete : ∀ x, x ∈ rows)
    (t : OneBit.Table H) (g : Nat) {p m} (result : solve rows t g = some (p,m)) :
    OneBit.valid t g (OneBit.select p) m := by
  unfold solve at result
  cases e : OneBit.plans.find? (planTest rows t g) with
  | none => simp [e] at result
  | some v =>
    simp [e] at result
    obtain ⟨rfl,rfl⟩ := result
    exact extractBits_valid rows complete t g _ (List.find?_some e)

theorem solve_complete [DecidableEq H] (rows : List H) (complete : ∀ x, x ∈ rows)
    (t : OneBit.Table H) (g : Nat) :
    (solve rows t g).isSome = true ↔ ∃ s m, OneBit.valid t g s m := by
  rw [← oneBitTest_iff rows complete, solve, oneBitTest, List.any_eq_true, ← List.find?_isSome]
  cases OneBit.plans.find? (planTest rows t g) <;> rfl

#print axioms extractBits_valid
#print axioms solve_sound
#print axioms solve_complete
#print axioms reach_iff
#print axioms arcTest_iff
#print axioms oneBitTest_iff

#print axioms path_preserves
#print axioms literals_complete
#print axioms pivot_iff
#print axioms pivot_closes
#print axioms pivot_preserves
#print axioms lookup_values
#print axioms materialize_eq
#print axioms fold_matrix
#print axioms fold_spec
#print axioms lit_reach
#print axioms planTest_iff

end M5.SCC
