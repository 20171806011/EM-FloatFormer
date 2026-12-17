import Lean

namespace PilotTermination

/-- Legal prefixes grow in the direction opposite to the accessibility relation. -/
inductive Extension {P : Type} (step : P → P → Prop) : P → P → Prop
  | here (p : P) : Extension step p p
  | via {p q r : P} : step q p → Extension step r q → Extension step r p

/-- A decreasing family of compatible subsets of finitely many worlds
cannot realize every finite prefix without realizing an infinite transcript. -/
theorem one_world_all_prefixes {W : Type} (ws : List W) (ok : Nat → W → Prop)
    (down : ∀ i j w, i ≤ j → ok j w → ok i w)
    (hfeasible : ∀ i, ∃ w ∈ ws, ok i w) : ∃ w ∈ ws, ∀ i, ok i w := by
  classical
  have bound (xs : List W) (fail : ∀ w ∈ xs, ∃ i, ¬ ok i w) :
      ∃ N, ∀ w ∈ xs, ¬ ok N w := by
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons v xs ih =>
      obtain ⟨i, hi⟩ := fail v (by simp)
      obtain ⟨j, hj⟩ := ih (fun w hw => fail w (List.mem_cons_of_mem v hw))
      refine ⟨max i j, ?_⟩
      intro w hw hk
      rcases List.mem_cons.mp hw with he | ht
      · subst w
        exact hi (down i (max i j) v (by omega) hk)
      · exact hj w ht (down j (max i j) w (by omega) hk)
  apply Classical.byContradiction
  intro h
  have fail : ∀ w ∈ ws, ∃ i, ¬ ok i w := by
    intro w hw
    apply Classical.byContradiction
    intro hnone
    apply h
    refine ⟨w, hw, fun i => ?_⟩
    apply Classical.byContradiction
    intro hwi
    exact hnone ⟨i, hwi⟩
  obtain ⟨N, hN⟩ := bound ws fail
  obtain ⟨w, hw, ho⟩ := hfeasible N
  exact hN w hw ho

/-- If there is no infinite child chain from a prefix, it is accessible.
This uses classical choice only for selecting a child in the contraposition. -/
theorem acc_of_no_infinite_prefixes {P : Type} (step : P → P → Prop) (start : P)
    (halts : ∀ seq : Nat → P, seq 0 = start → ¬ ∀ i, step (seq (i+1)) (seq i)) :
    Acc step start := by
  classical
  apply Classical.byContradiction
  intro h
  have badChild : ∀ p, ¬ Acc step p → ∃ q, step q p ∧ ¬ Acc step q := by
    intro p hp
    apply Classical.byContradiction
    intro hn
    apply hp
    constructor
    intro q hpq
    apply Classical.byContradiction
    intro hq
    exact hn ⟨q, hpq, hq⟩
  let next (p : { x : P // ¬ Acc step x }) : { x : P // ¬ Acc step x } :=
    ⟨Classical.choose (badChild p.val p.property), (Classical.choose_spec (badChild p.val p.property)).2⟩
  let seq (i : Nat) : { x : P // ¬ Acc step x } := Nat.rec ⟨start, h⟩ (fun _ p => next p) i
  apply halts (fun i => (seq i).val) rfl
  intro i
  exact (Classical.choose_spec (badChild (seq i).val (seq i).property)).1

/-- An adversary that can always extend a cheap admissible prefix forces an
expensive prefix in any well-founded admissible decision tree. -/
theorem force_expensive_prefix {P : Type} (step : P → P → Prop)
    (invariant : P → Prop) (spent : P → Int) (cap : Int)
    (extend : ∀ p, invariant p → spent p ≤ cap → ∃ q, step q p ∧ invariant q)
    (start : P) (hstart : invariant start) (hterm : Acc step start) :
    ∃ p, Extension step p start ∧ invariant p ∧ cap < spent p := by
  induction hterm with
  | intro p _ ih =>
    by_cases h : cap < spent p
    · exact ⟨p, Extension.here p, hstart, h⟩
    · obtain ⟨q, hpq, hq⟩ := extend p hstart (by omega)
      obtain ⟨r, hqr, hr, hc⟩ := ih q hpq hq
      exact ⟨r, Extension.via hpq hqr, hr, hc⟩

#print axioms one_world_all_prefixes
#print axioms acc_of_no_infinite_prefixes
#print axioms force_expensive_prefix

end PilotTermination
