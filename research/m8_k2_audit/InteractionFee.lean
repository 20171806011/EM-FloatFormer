import Interaction
import SideFee

/-! All distinct answers at an inspected row have their remaining pivots
among the same graph neighbors. Writing the adverse trajectory realizes
all of these neighbors simultaneously. -/
namespace M8Interaction

open M8Lifetime M8Design M8Adaptive M8GraphEnvelope M8NonTight M8Backbone

def neighbors (y : Trace S T) (q : Nat) (seen : List (Fin S)) (i : Fin S) : List (Fin S) :=
  (List.finRange S).filter (fun j => decide (Edge y q i j ∧ j ∉ seen))

theorem mem_neighbors (y : Trace S T) (q : Nat) (seen : List (Fin S)) (i j : Fin S) :
    j ∈ neighbors y q seen i ↔ Edge y q i j ∧ j ∉ seen := by simp [neighbors]

theorem response_pivot_implies_edge (y : Trace S T) (q : Nat) (loose : Loose y q)
    (i j : Fin S) (a : Fin T → Bool) (ne : i ≠ j)
    (pivot : PivotAt (overwriteRow y i a) q j) : Edge y q i j := by
  let z := overwriteRow y i a
  obtain ⟨x, fits, diff⟩ := (single_row_pivot_iff z j q).mpr pivot
  have same := singleton_invisible y z q loose i (fun r hi => by simp [z, overwriteRow, hi])
  apply pair_forces_edge y x q loose i j ne _ (fun eq => diff (eq.trans same.symm))
  intro r ri rj
  have h := funext (fits r (by simp [onlyRow, rj]))
  simpa [z, overwriteRow, ri] using h

theorem edge_implies_adverse_pivot (y : Trace S T) (q : Nat) (loose : Loose y q)
    (i j : Fin S) (e : Edge y q i j) :
    PivotAt (overwriteRow y i (adverse y q)) q j := by
  let z := overwriteRow y i (adverse y q)
  apply (single_row_pivot_iff z j q).mp
  refine ⟨pairPanel y q i j, ?_, ?_⟩
  · intro r hr t
    have ne : r ≠ j := by simpa [onlyRow] using hr
    simp [pairPanel, z, dropRow, overwriteRow, ne]
  · have same := singleton_invisible y z q loose i (fun r hi => by simp [z, overwriteRow, hi])
    exact fun eq => e.2 (eq.trans same)

theorem edge_needs_different_answer (y : Trace S T) (q : Nat) (loose : Loose y q)
    (i j : Fin S) (e : Edge y q i j) : adverse y q ≠ y i := by
  intro eq
  apply e.2
  apply singleton_invisible y _ q loose j
  intro r rj
  by_cases ri : r = i <;> simp [pairPanel, dropRow, rj, ri, eq]

private theorem mem_unpaid (z : Trace S T) (q : Nat) (seen : List (Fin S)) (j : Fin S) :
    j ∈ unpaid z q seen ↔ PivotAt z q j ∧ j ∉ seen := by simp [unpaid, mem_pivotRows]

theorem sideFee_le_neighbors (y : Trace S T) (q : Nat) (loose : Loose y q)
    (seen : List (Fin S)) (i : Fin S) (a : Fin T → Bool) :
    sideFee y q seen i a ≤ (neighbors y q seen i).length := by
  have nd : (unpaid (overwriteRow y i a) q (i :: seen)).Nodup :=
    List.Pairwise.filter _ (List.Pairwise.filter _ (List.nodup_finRange S))
  apply nd.length_le_of_subset
  intro j hj
  obtain ⟨pivot, outside⟩ := (mem_unpaid ..).mp hj
  have neq : i ≠ j := fun eq => outside (eq ▸ List.mem_cons_self ..)
  exact (mem_neighbors ..).mpr ⟨response_pivot_implies_edge y q loose i j a neq pivot,
    fun h => outside (List.mem_cons_of_mem _ h)⟩

theorem adverse_fee_eq_neighbors (y : Trace S T) (q : Nat) (loose : Loose y q)
    (seen : List (Fin S)) (i : Fin S) :
    sideFee y q seen i (adverse y q) = (neighbors y q seen i).length := by
  apply Nat.le_antisymm (sideFee_le_neighbors y q loose seen i _)
  have nd : (neighbors y q seen i).Nodup := List.Pairwise.filter _ (List.nodup_finRange S)
  apply nd.length_le_of_subset
  intro j hj
  obtain ⟨e, outside⟩ := (mem_neighbors ..).mp hj
  apply (mem_unpaid ..).mpr
  exact ⟨edge_implies_adverse_pivot y q loose i j e,
    fun h => (List.mem_cons.mp h).elim (fun eq => e.1 eq.symm) outside⟩

theorem offCost_eq_neighbors (y : Trace S T) (q : Nat) (loose : Loose y q)
    (seen : List (Fin S)) (i : Fin S) :
    offCost y (sideFee y q) seen i = (neighbors y q seen i).length := by
  apply Nat.le_antisymm
  · exact (offCost_le ..).mpr fun a _ => sideFee_le_neighbors y q loose seen i a
  · by_cases empty : neighbors y q seen i = []
    · simp [empty]
    · obtain ⟨j, inc⟩ := List.exists_mem_of_ne_nil _ empty
      have ne := edge_needs_different_answer y q loose i j ((mem_neighbors ..).mp inc).1
      have lb := (offCost_le y (sideFee y q) seen i _).mp (Nat.le_refl _) (adverse y q) ne
      rwa [adverse_fee_eq_neighbors y q loose] at lb

#print axioms mem_neighbors
#print axioms response_pivot_implies_edge
#print axioms edge_implies_adverse_pivot
#print axioms edge_needs_different_answer
#print axioms sideFee_le_neighbors
#print axioms adverse_fee_eq_neighbors
#print axioms offCost_eq_neighbors

#print axioms mem_unpaid

end M8Interaction
