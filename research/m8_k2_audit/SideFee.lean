import Backbone

/-! After the first off-proxy answer, a single whole-row error remains.
The rows already inspected cannot vary: precisely the other pivotal rows
of the patched proxy must be inspected on its own answer path. -/
namespace M8Backbone

open M8Lifetime M8Adaptive M8Design

def overwriteRow {S T} (y : Trace S T) (i : Fin S) (a : Fin T → Bool) : Trace S T :=
  fun r => if r = i then a else y r

def protectedOne {S T} (z : Trace S T) (seen : List (Fin S)) (x : Trace S T) : Prop :=
  M8Audit.rowDist x z ≤ 1 ∧ ∀ r ∈ seen, x r = z r

def unpaid {S T} (z : Trace S T) (q : Nat) (seen : List (Fin S)) : List (Fin S) :=
  (pivotRows z q).filter (fun r => decide (r ∉ seen))

def sideFee {S T} (y : Trace S T) (q : Nat) : Fee S T :=
  fun seen i a => (unpaid (overwriteRow y i a) q (i :: seen)).length

theorem spent_first_row {S T} (y x : Trace S T) (i : Fin S) (a : Fin T → Bool)
    (changed : a ≠ y i) (ans : x i = a) :
    M8Audit.rowDist x y = 1 + M8Audit.rowDist x (overwriteRow y i a) := by
  let z := overwriteRow y i a
  have mismatchEq : mismatch z y = onlyRow i := by
    funext r
    by_cases e : r = i
    · subst r
      have ne : ¬ ∀ j, a j = y i j := fun h => changed (funext h)
      simp [z, overwriteRow, onlyRow, mismatch, ne]
    · simp [z, overwriteRow, onlyRow, mismatch, e]
  have cost : M8Audit.rowDist z y = 1 := by
    rw [distance_count, mismatchEq, countRows_onlyRow]
  have patchEq : M8Audit.patch (onlyRow i) z y = z := by
    funext r j
    by_cases e : r = i <;> simp [M8Audit.patch, onlyRow, z, overwriteRow, e]
  have zAg : M8Audit.agrees (onlyRow i) z z := fun _ _ _ => rfl
  have xAg : M8Audit.agrees (onlyRow i) x z := by
    intro r hr j
    have e : r = i := by simpa [onlyRow] using hr
    simpa [e, z, overwriteRow] using congrFun ans j
  have h1 := M8Audit.distance_split (y := y) zAg
  have h2 := M8Audit.distance_split (y := y) xAg
  have zero : M8Audit.rowDist z z = 0 := Nat.eq_zero_of_le_zero (proxy_in_ball z 0)
  rw [patchEq, zero, Nat.add_zero, cost] at h1
  rw [patchEq, ← h1] at h2
  exact h2

theorem first_error_remaining {S T} (y : Trace S T) (seen : List (Fin S))
    (i : Fin S) (a : Fin T → Bool) (fresh : i ∉ seen) (changed : a ≠ y i) :
    Side (fun x => M8Audit.rowDist x y ≤ 2) y seen i a =
      protectedOne (overwriteRow y i a) (i :: seen) := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨hd, prior⟩, answer⟩
    have h := spent_first_row y x i a changed answer
    refine ⟨by omega, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with eq | tail
    · simpa [eq, overwriteRow] using answer
    · have ne : r ≠ i := fun e => fresh (e ▸ tail)
      simpa [overwriteRow, ne] using prior r tail
  · rintro ⟨hd, locks⟩
    have answer : x i = a := by simpa [overwriteRow] using locks i (List.mem_cons_self ..)
    have h := spent_first_row y x i a changed answer
    refine ⟨⟨by omega, ?_⟩, answer⟩
    intro r hr
    have ne : r ≠ i := fun e => fresh (e ▸ hr)
    simpa [overwriteRow, ne] using locks r (List.mem_cons_of_mem _ hr)

theorem unpaid_depth_lower {S T d} (z : Trace S T) (seen : List (Fin S)) (q : Nat)
    {p : AdaptivePolicy S T d} (ok : Correct p (protectedOne z seen) q) :
    (unpaid z q seen).length ≤ d := by
  apply Nat.le_trans _ (visits_le_depth p z)
  have nr : (unpaid z q seen).Nodup :=
    List.Pairwise.filter _ (List.Pairwise.filter _ (List.nodup_finRange S))
  apply nr.length_le_of_subset
  intro i hi
  obtain ⟨pivot, outside⟩ : i ∈ pivotRows z q ∧ i ∉ seen := by simpa [unpaid] using hi
  obtain ⟨x, fits, diff⟩ := (single_row_pivot_iff z i q).mpr ((mem_pivotRows z q i).mp pivot)
  have valid : protectedOne z seen x := by
    refine ⟨(distance_iff_mask x z 1).mpr ⟨onlyRow i, by simp [Budget, countRows_onlyRow], fits⟩, ?_⟩
    intro r hr
    have ne : r ≠ i := fun e => outside (e ▸ hr)
    exact funext (fits r (by simp [onlyRow, ne]))
  have center : protectedOne z seen z := ⟨proxy_in_ball z 1, fun _ _ => rfl⟩
  apply Classical.byContradiction
  intro absent
  apply diff (path_certificate ok center x valid ?_)
  intro r hr
  have ne : r ≠ i := fun e => absent (e ▸ hr)
  exact funext (fits r (by simp [onlyRow, ne]))

theorem unpaid_depth_upper {S T} (z : Trace S T) (seen : List (Fin S)) (q : Nat) :
    ∃ p : AdaptivePolicy S T (unpaid z q seen).length, Correct p (protectedOne z seen) q := by
  apply static_policy
  apply (decoder_iff _ _ _).mpr
  intro x w hx hw agree
  have full := (decoder_iff _ _ _).mp ((minimal_audit z q (fun r => decide (r ∈ pivotRows z q))).mpr
    (fun r pivot => decide_eq_true ((mem_pivotRows z q r).mpr pivot)))
  apply full x w hx.1 hw.1
  intro r hr j
  by_cases read : r ∈ seen
  · exact congrFun ((hx.2 r read).trans (hw.2 r read).symm) j
  · exact agree r (by simpa [unpaid, read] using hr) j

private theorem bellman_increase {S T} (q : Nat) (V : Trace S T → Prop) (d : Nat) :
    Bellman q V d → Bellman q V (d+1) := by
  induction d generalizing V with
  | zero => exact Or.inl
  | succ d ih =>
    rintro (stop | ⟨i, children⟩)
    · exact Or.inl stop
    · exact Or.inr ⟨i, fun a => ih _ (children a)⟩

theorem unpaid_depth_iff {S T} (z : Trace S T) (seen : List (Fin S)) (q d : Nat) :
    Bellman q (protectedOne z seen) d ↔ (unpaid z q seen).length ≤ d := by
  constructor
  · intro feasible
    obtain ⟨p, ok⟩ := (minimax_iff ..).mpr feasible
    exact unpaid_depth_lower z seen q ok
  · intro bound
    have ready := (minimax_iff ..).mp (unpaid_depth_upper z seen q)
    induction bound with
    | refl => exact ready
    | step _ ih => exact bellman_increase q _ _ ih

theorem exact_sideFee {S T} (y : Trace S T) (q : Nat) :
    ExactFees (fun x => M8Audit.rowDist x y ≤ 2) y q (sideFee y q) := by
  intro seen i fresh a changed d
  rw [first_error_remaining y seen i a fresh changed]
  exact unpaid_depth_iff _ _ _ _

theorem radius_two_policy_iff_order {S T} (y : Trace S T) (q d : Nat) :
    (∃ p : AdaptivePolicy S T d, Correct p (fun x => M8Audit.rowDist x y ≤ 2) q) ↔
      ∃ order, checkedOrder y 2 q [] order = true ∧
        orderCost y (sideFee y q) [] order ≤ d :=
  policy_iff_checked_order y 2 q (sideFee y q) (exact_sideFee y q) d

#print axioms spent_first_row
#print axioms first_error_remaining
#print axioms unpaid_depth_lower
#print axioms unpaid_depth_upper
#print axioms unpaid_depth_iff
#print axioms exact_sideFee
#print axioms radius_two_policy_iff_order

#print axioms bellman_increase

end M8Backbone
