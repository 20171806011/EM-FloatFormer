import Std.Tactic

/-!
# M7. Exact bounds from a pre-reveal compatibility graph

Rows are deployed history slots. Templates are calibration records, labelled
by distinct IDs when different records carry different scores. A perfect
matching uses all template occurrences once. Rows are ordered, so repeated
feature values do not collapse distinct slots. Edge weights are arbitrary
signed integers, e.g. totals of per-query differences between two frozen
rules at a common denominator. No property of the RF channel is assumed.
-/
namespace M7.Assignment

variable {H T : Type} [DecidableEq T]

/-- Independent specification: all row-template pairs must be graph edges,
and the two lists must end together. -/
def fits (edge : H → T → Bool) : List H → List T → Prop
  | [], [] => True
  | h :: hs, t :: ts => edge h t = true ∧ fits edge hs ts
  | _, _ => False

def feasible (edge : H → T → Bool) (hs : List H) (pool plan : List T) : Prop :=
  plan.Perm pool ∧ fits edge hs plan

/-- Backtracking implementation. At a row, take each allowed remaining
template in turn and remove one occurrence for the recursive subproblem. -/
def enumerate (edge : H → T → Bool) : List H → List T → List (List T)
  | [], pool => if pool.isEmpty then [[]] else []
  | h :: hs, pool =>
    (pool.filter (edge h)).flatMap fun t =>
      (enumerate edge hs (pool.erase t)).map (t :: ·)

theorem enumerate_exact (edge : H → T → Bool) (hs : List H) (pool plan : List T) :
    plan ∈ enumerate edge hs pool ↔ feasible edge hs pool plan := by
  induction hs generalizing pool plan with
  | nil =>
    cases pool <;> cases plan <;> simp [enumerate, feasible, fits]
  | cons h hs ih =>
    cases plan with
    | nil => simp [enumerate, feasible, fits]
    | cons t ts =>
      simp [enumerate, feasible, fits, List.cons_perm_iff_perm_erase, ih,
        and_assoc, and_left_comm, and_comm]

/-- Only values on feasible plans are used. -/
def score (weight : H → T → Int) : List H → List T → Int
  | h :: hs, t :: ts => weight h t + score weight hs ts
  | _, _ => 0

def scores (edge : H → T → Bool) (weight : H → T → Int)
    (hs : List H) (pool : List T) : List Int :=
  (enumerate edge hs pool).map (score weight hs)

theorem scores_exact (edge : H → T → Bool) (weight : H → T → Int)
    (hs : List H) (pool : List T) (z : Int) :
    z ∈ scores edge weight hs pool ↔
      ∃ plan, feasible edge hs pool plan ∧ score weight hs plan = z := by
  simp only [scores, List.mem_map, enumerate_exact]

def extrema : List Int → Option (Int × Int)
  | [] => none
  | x :: xs => some (xs.foldl min x, xs.foldl max x)

def bounds (edge : H → T → Bool) (weight : H → T → Int)
    (hs : List H) (pool : List T) : Option (Int × Int) :=
  extrema (scores edge weight hs pool)

private theorem extrema_spec (zs : List Int) (lo hi : Int)
    (he : extrema zs = some (lo, hi)) :
    lo ∈ zs ∧ hi ∈ zs ∧ ∀ z ∈ zs, lo ≤ z ∧ z ≤ hi := by
  cases zs with
  | nil => simp [extrema] at he
  | cons x xs =>
    simp only [extrema, Option.some.injEq, Prod.mk.injEq] at he
    have hmin : (x :: xs).min? = some lo := congrArg some he.1
    have hmax : (x :: xs).max? = some hi := congrArg some he.2
    letI : Std.Antisymm ((· : Int) ≤ ·) := ⟨fun _ _ => Int.le_antisymm⟩
    have los := (List.min?_eq_some_iff Int.le_refl
      (fun a b => by simp only [Int.min_def]; split <;> simp)
      (fun _ _ _ => Int.le_min)).mp hmin
    have his := (List.max?_eq_some_iff Int.le_refl
      (fun a b => by simp only [Int.max_def]; split <;> simp)
      (fun _ _ _ => Int.max_le)).mp hmax
    exact ⟨los.1, his.1, fun z hz => ⟨los.2 z hz, his.2 z hz⟩⟩

theorem bounds_none_iff (edge : H → T → Bool) (weight : H → T → Int)
    (hs : List H) (pool : List T) :
    bounds edge weight hs pool = none ↔ ¬ ∃ plan, feasible edge hs pool plan := by
  constructor
  · intro he ⟨plan, hp⟩
    have hm := (scores_exact edge weight hs pool _).mpr ⟨plan, hp, rfl⟩
    unfold bounds at he
    cases hz : scores edge weight hs pool with
    | nil => simp [hz] at hm
    | cons x xs => simp [hz, extrema] at he
  · intro hn
    unfold bounds
    cases hz : scores edge weight hs pool with
    | nil => rfl
    | cons x xs =>
      have hm : x ∈ scores edge weight hs pool := by simp [hz]
      obtain ⟨p, hp, _⟩ := (scores_exact edge weight hs pool x).mp hm
      exact False.elim (hn ⟨p, hp⟩)

theorem bounds_sharp (edge : H → T → Bool) (weight : H → T → Int)
    (hs : List H) (pool : List T) (lo hi : Int)
    (hb : bounds edge weight hs pool = some (lo, hi)) :
    (∃ p, feasible edge hs pool p ∧ score weight hs p = lo) ∧
    (∃ p, feasible edge hs pool p ∧ score weight hs p = hi) ∧
    ∀ p, feasible edge hs pool p → lo ≤ score weight hs p ∧ score weight hs p ≤ hi := by
  obtain ⟨hl, hh, hall⟩ := extrema_spec _ _ _ hb
  refine ⟨(scores_exact edge weight hs pool _).mp hl,
    (scores_exact edge weight hs pool _).mp hh, ?_⟩
  intro p hp
  exact hall _ ((scores_exact edge weight hs pool _).mpr ⟨p, hp, rfl⟩)

theorem robust_positive_iff (edge : H → T → Bool) (weight : H → T → Int)
    (hs : List H) (pool : List T) (lo hi : Int)
    (hb : bounds edge weight hs pool = some (lo, hi)) :
    0 < lo ↔ ∀ p, feasible edge hs pool p → 0 < score weight hs p := by
  obtain ⟨⟨p, hp, hpl⟩, _, hall⟩ := bounds_sharp edge weight hs pool lo hi hb
  constructor
  · intro hl p hp
    exact Int.lt_of_lt_of_le hl (hall p hp).1
  · intro h
    have hw := h p hp
    omega

/-- A common uncertain weight table for all assignments. The rectangular
model admits the simultaneous all-lower and all-upper tables. -/
def admissible (lower upper weight : H → T → Int) : Prop :=
  ∀ h t, lower h t ≤ weight h t ∧ weight h t ≤ upper h t

omit [DecidableEq T] in
theorem score_mono (v w : H → T → Int) (hvw : ∀ h t, v h t ≤ w h t)
    (hs : List H) (plan : List T) : score v hs plan ≤ score w hs plan := by
  induction hs generalizing plan with
  | nil => simp [score]
  | cons h hs ih =>
    cases plan with
    | nil => simp [score]
    | cons t ts =>
      exact Int.add_le_add (hvw h t) (ih ts)

theorem drift_bounds_sharp (edge : H → T → Bool) (lower upper : H → T → Int)
    (hs : List H) (pool : List T) (lo loMax hiMin hi : Int)
    (ordered : ∀ h t, lower h t ≤ upper h t)
    (hl : bounds edge lower hs pool = some (lo, loMax))
    (hu : bounds edge upper hs pool = some (hiMin, hi)) :
    (∃ p w, feasible edge hs pool p ∧ admissible lower upper w ∧ score w hs p = lo) ∧
    (∃ p w, feasible edge hs pool p ∧ admissible lower upper w ∧ score w hs p = hi) ∧
    ∀ p w, feasible edge hs pool p → admissible lower upper w →
      lo ≤ score w hs p ∧ score w hs p ≤ hi := by
  obtain ⟨⟨pLo, hLo, hvLo⟩, _, allLo⟩ := bounds_sharp edge lower hs pool lo loMax hl
  obtain ⟨_, ⟨pHi, hHi, hvHi⟩, allHi⟩ := bounds_sharp edge upper hs pool hiMin hi hu
  refine ⟨⟨pLo, lower, hLo, fun h t => ⟨Int.le_refl _, ordered h t⟩, hvLo⟩,
    ⟨pHi, upper, hHi, fun h t => ⟨ordered h t, Int.le_refl _⟩, hvHi⟩, ?_⟩
  intro p w hp hw
  exact ⟨Int.le_trans (allLo p hp).1 (score_mono lower w (fun h t => (hw h t).1) hs p),
    Int.le_trans (score_mono w upper (fun h t => (hw h t).2) hs p) (allHi p hp).2⟩

theorem drift_positive_iff (edge : H → T → Bool) (lower upper : H → T → Int)
    (hs : List H) (pool : List T) (lo loMax hiMin hi : Int)
    (ordered : ∀ h t, lower h t ≤ upper h t)
    (hl : bounds edge lower hs pool = some (lo, loMax))
    (hu : bounds edge upper hs pool = some (hiMin, hi)) :
    0 < lo ↔ ∀ p w, feasible edge hs pool p → admissible lower upper w → 0 < score w hs p := by
  obtain ⟨⟨p, w, hp, hw, hv⟩, _, hall⟩ :=
    drift_bounds_sharp edge lower upper hs pool lo loMax hiMin hi ordered hl hu
  constructor
  · intro h p' w' hp' hw'
    exact Int.lt_of_lt_of_le h (hall p' w' hp' hw').1
  · intro h
    exact hv ▸ h p w hp hw

#print axioms enumerate_exact
#print axioms scores_exact
#print axioms bounds_none_iff
#print axioms bounds_sharp
#print axioms robust_positive_iff
#print axioms score_mono
#print axioms drift_bounds_sharp
#print axioms drift_positive_iff

end M7.Assignment
