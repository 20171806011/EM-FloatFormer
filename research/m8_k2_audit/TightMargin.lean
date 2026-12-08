import AdaptiveAudit

/-! A tight passing or failing column creates two nearby centers, one on
each side of the threshold. Correctness on the radius-two ball forces the
policy to cover complementary pivotal voters on the two center paths. -/
namespace M8Tight

open M8Lifetime M8Adaptive M8Design

theorem row_triangle {S T} (x z y : Trace S T) :
    M8Audit.rowDist x y ≤ M8Audit.rowDist x z + M8Audit.rowDist z y := by
  have one (i : Fin S) : M8Audit.rowCost (x i) (y i) ≤
      M8Audit.rowCost (x i) (z i) + M8Audit.rowCost (z i) (y i) := by
    simp only [M8Audit.rowCost]
    split <;> split <;> split <;> simp_all
  unfold M8Audit.rowDist
  generalize List.finRange S = rows
  induction rows with
  | nil => simp
  | cons i rows ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := one i
    omega

private theorem cell_near {S T} (y : Trace S T) (i : Fin S) (j : Fin T) (b : Bool) :
    M8Audit.rowDist (writeCell y i j b) y ≤ 1 :=
  (distance_iff_mask ..).mpr
    ⟨onlyRow i, by simp [Budget, countRows_onlyRow], writeCell_fits y i j b⟩

/-- Counts in earlier columns are unchanged when writing a candidate threshold cell. -/
theorem unaffected {S T} (y : Trace S T) (i : Fin S) (j t : Fin T) (b : Bool)
    (other : t ≠ j) : total (writeCell y i j b) t = total y t := by
  simp [total, writeCell, other]

private theorem prefix_le {S T} (y : Trace S T) (q : Nat) (j : Fin T)
    (prior : ∀ t : Fin T, t.val < j.val → q ≤ total y t) : j.val ≤ lifetime y q := by
  apply Nat.le_of_not_gt
  intro earlier
  let t : Fin T := ⟨lifetime y q, Nat.lt_trans earlier j.isLt⟩
  exact (Nat.not_lt_of_le (prior t earlier)) ((lifetime_spec y q).2.2 t rfl)

private theorem pivot_votes {S T} (y : Trace S T) (q : Nat) (j : Fin T)
    (prior : ∀ t : Fin T, t.val < j.val → q ≤ total y t) (b : Bool)
    (margin : if b then total y j = q else total y j + 1 = q) :
    ∀ i : Fin S, y i j = b → PivotAt y q i := by
  have left := prefix_le y q j prior
  have spec := lifetime_spec y q
  intro i bit
  cases b with
  | false =>
    change total y j + 1 = q at margin
    have eq : j.val = lifetime y q := by
      apply Classical.byContradiction
      intro ne
      have h := spec.2.1 j (by omega)
      omega
    exact Or.inr ⟨j, eq, margin, bit⟩
  | true =>
    change total y j = q at margin
    have lt : j.val < lifetime y q := by
      apply Classical.byContradiction
      intro ne
      have h := spec.2.2 j (by omega)
      omega
    exact Or.inl ⟨j, lt, margin, bit⟩

private theorem pivot_visited_near {S T d} (y z : Trace S T) (q : Nat)
    (p : AdaptivePolicy S T d) (ok : Correct p (fun x => M8Audit.rowDist x y ≤ 2) q)
    (near : M8Audit.rowDist z y ≤ 1) {i : Fin S} (pivot : PivotAt z q i) :
    i ∈ visited p z := by
  obtain ⟨x, fits, diff⟩ := (single_row_pivot_iff z i q).mpr pivot
  have valid := (distance_iff_mask x z 1).mpr ⟨onlyRow i, by simp [Budget, countRows_onlyRow], fits⟩
  have xOk : M8Audit.rowDist x y ≤ 2 := by have h := row_triangle x z y; omega
  have zOk : M8Audit.rowDist z y ≤ 2 := by omega
  apply Classical.byContradiction
  intro miss
  apply diff (path_certificate ok zOk x xOk ?_)
  intro r hr
  have ne : r ≠ i := fun e => miss (e ▸ hr)
  exact funext (fits r (by simp [onlyRow, ne]))

/-- For each possible last member a, the alternative z a changes only row a.
Some such alternative still visits every member of the proxy's queried group.
The recursive tail drops the current row from the group. -/
theorem last_group_member {S T d} (p : AdaptivePolicy S T d) (y : Trace S T)
    (z : Fin S → Trace S T) (outside : ∀ a r, r ≠ a → z a r = y r)
    (group : Fin S → Prop) (inhab : ∃ a, group a)
    (required : ∀ a, group a → a ∈ visited p y) :
    ∃ a, group a ∧ ∀ r, group r → r ∈ visited p (z a) := by
  induction p generalizing group with
  | stop _ =>
    obtain ⟨a, h⟩ := inhab
    simpa [visited] using required a h
  | ask r next ih =>
    by_cases left : ∃ a, group a ∧ a ≠ r
    · have has (a : Fin S) (h : group a ∧ a ≠ r) : a ∈ visited (next (y r)) y := by
        have hr := required a h.1
        simpa [visited, h.2] using hr
      obtain ⟨a, ha, tail⟩ := ih (y r) _ left has
      refine ⟨a, ha.1, fun b hb => ?_⟩
      by_cases br : b = r
      · simp [visited, br]
      · simp [visited, outside a r (Ne.symm ha.2), tail b ⟨hb, br⟩]
    · obtain ⟨a, ha⟩ := inhab
      refine ⟨a, ha, fun b hb => ?_⟩
      have eq : b = r := Classical.byContradiction (fun ne => left ⟨b, hb, ne⟩)
      simp [visited, eq]

/-- A vote of type b is pivotal on the proxy; after its flip, the opposite
type is pivotal on the patched panel. The adversary makes the last queried
original pivotal voter the changed row. -/
private theorem all_rows_depth {S T d} (y : Trace S T) (q : Nat) (p : AdaptivePolicy S T d)
    (ok : Correct p (fun x => M8Audit.rowDist x y ≤ 2) q) (j : Fin T) (b : Bool)
    (inhab : ∃ i, y i j = b)
    (original : ∀ i, y i j = b → PivotAt y q i)
    (flipped : ∀ a, y a j = b → ∀ i, y i j ≠ b → PivotAt (writeCell y a j (!b)) q i) :
    S ≤ d := by
  let z := fun a => writeCell y a j (!b)
  have unchanged (a r : Fin S) (ne : r ≠ a) : z a r = y r := by
    funext t; simp [z, writeCell, ne]
  obtain ⟨a, ha, seen⟩ := last_group_member p y z unchanged _ inhab
    (fun i bit => pivot_visited_near y y q p ok (proxy_in_ball _ _) (original i bit))
  have allRows : List.finRange S ⊆ visited p (z a) := by
    intro i _
    by_cases g : y i j = b
    · exact seen i g
    · exact pivot_visited_near y _ q p ok (cell_near ..) (flipped a ha i g)
  have h := (List.nodup_finRange S).length_le_of_subset allRows
  simpa using Nat.le_trans h (visits_le_depth p (z a))

/-- Before expiration, a column with exactly q successes, or at first
expiration, a column with exactly q−1 successes, forces full worst-case
inspection on the two-error ball. -/
theorem tight_full_depth {S T d} (y : Trace S T) (q : Nat) (p : AdaptivePolicy S T d)
    (ok : Correct p (fun x => M8Audit.rowDist x y ≤ 2) q)
    (pos : 0 < q) (bounded : q ≤ S)
    (tight : ∃ j : Fin T, (j.val < lifetime y q ∧ total y j = q) ∨
      (j.val = lifetime y q ∧ total y j + 1 = q)) : S ≤ d := by
  obtain ⟨j, cases⟩ := tight
  have earlier (le : j.val ≤ lifetime y q) :
      ∀ t : Fin T, t.val < j.val → q ≤ total y t := fun t lt =>
    (lifetime_spec y q).2.1 t (Nat.lt_of_lt_of_le lt le)
  have sameEarlier (i : Fin S) (b : Bool) (le : j.val ≤ lifetime y q) :
      ∀ t : Fin T, t.val < j.val → q ≤ total (writeCell y i j b) t := by
    intro t lt
    have ne : t ≠ j := fun eq => (Nat.lt_irrefl _ (eq ▸ lt))
    rw [unaffected y i j t b ne]
    exact earlier le t lt
  rcases cases with ⟨before, h⟩ | ⟨atJ, h⟩
  · have has : 0 < (List.finRange S).countP (fun i => y i j) := by
      change 0 < total y j
      omega
    obtain ⟨a, _, yes⟩ := List.countP_pos_iff.mp has
    apply all_rows_depth y q p ok j true ⟨a, yes⟩ (pivot_votes y q j (earlier (Nat.le_of_lt before)) true h)
    intro a ha i hi
    have ne : i ≠ a := fun e => hi (e ▸ ha)
    have count := single_row_count (writeCell_fits y a j false) j
    have cz : total (writeCell y a j false) j + 1 = q := by
      simpa [ha, writeCell, h] using count
    apply pivot_votes _ q j (sameEarlier a false (Nat.le_of_lt before)) false cz i
    simpa [writeCell, ne] using hi
  · have part := List.length_eq_countP_add_countP (fun i => y i j) (l := List.finRange S)
    have num : (List.finRange S).countP (fun i => y i j) = total y j := rfl
    simp only [List.length_finRange, num] at part
    have has : 0 < (List.finRange S).countP (fun i => decide (¬y i j)) := by omega
    obtain ⟨a, _, no⟩ := List.countP_pos_iff.mp has
    have bit : y a j = false := by simpa using no
    apply all_rows_depth y q p ok j false ⟨a, bit⟩ (pivot_votes y q j (earlier (Nat.le_of_eq atJ)) false h)
    intro a ha i hi
    have ne : i ≠ a := fun e => hi (e ▸ ha)
    have count := single_row_count (writeCell_fits y a j true) j
    have cz : total (writeCell y a j true) j = q := by
      simpa [ha, writeCell, ← h] using count
    apply pivot_votes _ q j (sameEarlier a true (Nat.le_of_eq atJ)) true cz i
    simpa [writeCell, ne] using hi

/-- Endpoint convention also covers an empty age grid. Outside 1..S the
label is constant on the entire space and no audit is needed. -/
theorem degenerate_thresholds {S T} (x : Trace S T) (q : Nat) :
    lifetime x 0 = T ∧ (S < q → lifetime x q = 0) := by
  constructor
  · apply lifetime_unique (lifetime_spec ..)
    exact ⟨Nat.le_refl _, fun _ _ => Nat.zero_le _, fun j h => by omega⟩
  · intro huge
    apply lifetime_unique (lifetime_spec ..)
    refine ⟨Nat.zero_le _, fun _ h => by omega, fun j _ => ?_⟩
    have cap : total x j ≤ S := by
      simpa [total, countRows] using
        (List.countP_le_length (l := List.finRange S) (p := fun i => x i j))
    omega

#print axioms degenerate_thresholds
#print axioms row_triangle
#print axioms unaffected
#print axioms last_group_member
#print axioms tight_full_depth

#print axioms cell_near
#print axioms prefix_le
#print axioms pivot_votes
#print axioms pivot_visited_near
#print axioms all_rows_depth

end M8Tight
