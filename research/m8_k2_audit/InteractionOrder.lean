import InteractionFee

/-! On panels without a tight proxy column, the radius-two inspection cost
depends only on the row interaction graph. Clean stopping requires a vertex
cover, and each first discrepancy costs the unqueried neighbors of that row. -/
namespace M8Interaction

open M8Lifetime M8Adaptive M8Backbone M8NonTight M8Design

def Covers (y : Trace S T) (q : Nat) (rows : List (Fin S)) : Prop :=
  ∀ i j, Edge y q i j → i ∈ rows ∨ j ∈ rows

theorem checked_iff_cover (y : Trace S T) (q : Nat) (loose : Loose y q)
    (seen rs : List (Fin S)) (unique : seen.Nodup) :
    checkedOrder y 2 q seen rs = true ↔
      (rs.reverse ++ seen).Nodup ∧ Covers y q (rs.reverse ++ seen) := by
  induction rs generalizing seen with
  | nil =>
    simp only [checkedOrder, List.reverse_nil, List.nil_append, unique, true_and]
    exact (cleanStop_iff y 2 q seen).trans (clean_stop_iff_edge_cover y q loose seen)
  | cons r tail ih =>
    simp only [checkedOrder, Bool.and_eq_true, decide_eq_true_eq, List.reverse_cons,
      List.append_assoc, List.cons_append, List.nil_append]
    constructor
    · rintro ⟨fresh, rest⟩
      exact (ih (r :: seen) (List.nodup_cons.mpr ⟨fresh,unique⟩)).mp rest
    · intro both
      have newUnique := (List.nodup_append.mp both.1).2.1
      exact ⟨(List.nodup_cons.mp newUnique).1, (ih _ newUnique).mpr both⟩

theorem static_budget_iff (y : Trace S T) (q : Nat) (loose : Loose y q) (b : Nat) :
    (∃ A, HasDecoder (fun x => M8Audit.rowDist x y ≤ 2) q A ∧ countRows A ≤ b) ↔
      countRows (incidentMask y q) ≤ b := by
  obtain ⟨attain, optimal⟩ := minimal_static y q loose
  exact ⟨fun ⟨A,hA,room⟩ => Nat.le_trans (optimal A hA) room,
         fun room => ⟨incidentMask y q, attain, room⟩⟩

/-- Worst total inspections for this clean order, including each possible first
deviation. Neighbors are counted once even if a pair is critical at several ages. -/
def price (y : Trace S T) (q : Nat) : List (Fin S) → List (Fin S) → Nat
  | _, [] => 0
  | seen, i :: rs => 1 + max (neighbors y q seen i).length (price y q (i::seen) rs)

theorem price_exact (y : Trace S T) (q : Nat) (loose : Loose y q)
    (seen rs : List (Fin S)) :
    orderCost y (sideFee y q) seen rs = price y q seen rs := by
  induction rs generalizing seen with
  | nil => rfl
  | cons i rs ih => simp only [orderCost,price,offCost_eq_neighbors y q loose,ih]

theorem budget_iff_cover_price (y : Trace S T) (q : Nat) (loose : Loose y q) (d : Nat) :
    (∃ p : AdaptivePolicy S T d, Correct p (fun x => M8Audit.rowDist x y ≤ 2) q) ↔
      ∃ rs, rs.Nodup ∧ Covers y q rs ∧ price y q [] rs ≤ d := by
  have rev (rs : List (Fin S)) : Covers y q rs.reverse ↔ Covers y q rs := by simp [Covers]
  have nd (rs : List (Fin S)) : rs.reverse.Nodup ↔ rs.Nodup := by
    simp only [List.Nodup, List.pairwise_reverse, ne_comm]
  rw [radius_two_policy_iff_order]
  simp only [checked_iff_cover y q loose [] _ (by simp), List.append_nil,
    nd, rev, price_exact y q loose, and_assoc]

/-- The tree may return different labels on two panels. Its optimal depth
nevertheless agrees whenever the two loose panels have the same labeled graph. -/
theorem same_graph_same_depth (y : Trace S T) (z : Trace S U) (q r d : Nat)
    (ly : Loose y q) (lz : Loose z r)
    (edges : ∀ i j, Edge y q i j ↔ Edge z r i j) :
    (∃ p : AdaptivePolicy S T d, Correct p (fun x => M8Audit.rowDist x y ≤ 2) q) ↔
    (∃ p : AdaptivePolicy S U d, Correct p (fun x => M8Audit.rowDist x z ≤ 2) r) := by
  have sameCost (seen rs : List (Fin S)) : price y q seen rs = price z r seen rs := by
    induction rs generalizing seen with
    | nil => rfl
    | cons i rs ih => simp [price,neighbors,edges,ih]
  simp only [budget_iff_cover_price y q ly d, budget_iff_cover_price z r lz d,
    Covers, edges, sameCost]

#print axioms price_exact
#print axioms budget_iff_cover_price
#print axioms same_graph_same_depth

#print axioms checked_iff_cover
#print axioms static_budget_iff
end M8Interaction
