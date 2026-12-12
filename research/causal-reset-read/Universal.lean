import Layer
namespace Reset

/-- Inspecting the full layer at weight s=a and z=j+1 blanks tests
exactly whether a units of suffix rank remain after j elapsed ticks. -/
theorem fingerprint (a j : ℕ) (cs : List ℕ) :
    capacity a (j+1) a cs=layer a (j+1) ↔ a≤rank (cs.drop j) := by
  rw [full_layer,fullTest,Nat.add_sub_cancel]
  omega

theorem layer_task (a j : ℕ) (cs : List ℕ) :
    Feasible (Fin (layer a (j+1))) Unit (a+(j+1)) a a cs ↔ a≤rank (cs.drop j) := by
  have h : 0<layer a (j+1) := Nat.choose_pos (Nat.le_add_right _ _)
  let : Nonempty (Fin (layer a (j+1))) := ⟨⟨0,h⟩⟩
  rw [calendar_exact,Fintype.card_fin,Fintype.card_unit,one_mul,
    Nat.add_sub_cancel_left,and_iff_right (Nat.le_add_right _ _),←fingerprint]
  exact ⟨fun g => Nat.le_antisymm (layer_bound _ _ _ _) g,fun e => e.ge⟩

theorem capacity_order {ds cs : List ℕ} :
    (∀ s z w,capacity s z w cs≤capacity s z w ds) ↔ Covers ds cs := by
  refine ⟨?_,cover_order⟩
  intro h j
  let a := rank (cs.drop j)
  have eq := (fingerprint a j cs).mpr le_rfl
  have ok := h a (j+1) a
  rw [eq] at ok
  exact (fingerprint a j ds).mp (Nat.le_antisymm (layer_bound _ _ _ _) ok)

theorem separator {ds cs : List ℕ} (fail : ¬Covers ds cs) :
    ∃ a j : ℕ, 0<a ∧
      Feasible (Fin (layer a (j+1))) Unit (a+(j+1)) a a cs ∧
      ¬Feasible (Fin (layer a (j+1))) Unit (a+(j+1)) a a ds := by
  unfold Covers at fail
  push Not at fail
  obtain ⟨j,h⟩ := fail
  let a := rank (ds.drop j)+1
  refine ⟨a,j,Nat.succ_pos _,?_⟩
  rw [layer_task,layer_task]
  unfold a
  omega

def Simulates (ds cs : List ℕ) :=
  ∀ (X M : Type) [Fintype X] [Nonempty X] [Fintype M] (H s w : ℕ),
    Feasible X M H s w cs → Feasible X M H s w ds

/-- An order of optimal feasibility regions; not a claim that the
very same implementation can be moved without recompilation. -/
theorem universal_order {ds cs : List ℕ} : Simulates ds cs ↔ Covers ds cs := by
  constructor
  · intro h
    by_contra u
    obtain ⟨a,j,_,yes,no⟩ := separator u
    have g : 0<layer a (j+1) := Nat.choose_pos (Nat.le_add_right _ _)
    let : Nonempty (Fin (layer a (j+1))) := ⟨⟨0,g⟩⟩
    exact no (h _ _ _ _ _ yes)
  intro ord X M _ _ _ H s w
  rw [calendar_exact,calendar_exact]
  exact fun h => ⟨h.1,h.2.trans (Nat.mul_le_mul_left _ (cover_order ord _ _ _))⟩

theorem universal_equivalence {ds cs : List ℕ} :
    Simulates ds cs ∧ Simulates cs ds ↔ ∀ j,rank (cs.drop j)=rank (ds.drop j) := by
  rw [universal_order,universal_order]
  exact ⟨fun h j => Nat.le_antisymm (h.1 j) (h.2 j),
    fun h => ⟨fun j => (h j).le,fun j => (h j).ge⟩⟩

theorem crossing :
    Feasible (Fin 6) Unit 6 4 2 [0,0,1,1,0] ∧
    ¬Feasible (Fin 6) Unit 6 4 2 [1,0,0,0,1] ∧
    ¬Feasible (Fin 6) Unit 6 1 2 [0,0,1,1,0] ∧
    Feasible (Fin 6) Unit 6 1 2 [1,0,0,0,1] := by
  simp only [calendar_exact,Fintype.card_fin,Fintype.card_unit]
  decide

#print axioms fingerprint
#print axioms layer_task
#print axioms capacity_order
#print axioms separator
#print axioms universal_order
#print axioms universal_equivalence
#print axioms crossing
end Reset
