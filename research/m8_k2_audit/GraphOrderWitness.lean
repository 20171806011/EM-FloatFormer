import GraphOrderLower
import GraphOrder

/-! Convert the recursive executable certificate into a finite indexed cover,
including the neighbor list to read at the first discrepant center. -/
namespace M8GraphOrder
open M8GraphEnvelope

structure OrderWitness (g : EdgePanel S T) (seen : List (Fin S)) (d : Nat) where
  size : Nat
  center : Fin size → Fin S
  rest : Fin size → List (Fin S)
  lengthBound : size ≤ d
  capacity : ∀ j, j.val + 1 + (rest j).length ≤ d
  cover : ∀ t, g.first t ∉ seen → g.second t ∉ seen →
    ∃ j, center j = g.first t ∨ center j = g.second t
  localCover : ∀ j t, g.first t ∉ seen → g.second t ∉ seen →
    (∀ l : Fin size, l.val < j.val → center l ≠ g.first t ∧ center l ≠ g.second t) →
      (center j = g.first t → g.second t ∈ rest j) ∧
      (center j = g.second t → g.first t ∈ rest j)

theorem to_indexed (g : EdgePanel S T) (seen : List (Fin S)) (rs : List (Fin S)) (d : Nat)
    (ok : fitsOrder g seen rs d = true) : Nonempty (OrderWitness g seen d) := by
  induction rs generalizing d seen with
  | nil =>
    have hc : ∀ t, g.first t ∈ seen ∨ g.second t ∈ seen := of_decide_eq_true ok
    refine ⟨⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, (fun j => j.elim0), ?_, (fun j => j.elim0)⟩⟩
    intro t ha hb
    exact ((hc t).elim ha hb).elim
  | cons r rs ih =>
    cases d with
    | zero => simp [fitsOrder] at ok
    | succ d =>
      obtain ⟨here,tail⟩ := (Bool.and_eq_true_iff.mp ok)
      have here' := of_decide_eq_true here
      obtain ⟨w⟩ := ih (r::seen) d tail
      let c : Fin (w.size+1) → Fin S := Fin.cases r w.center
      let ns : Fin (w.size+1) → List (Fin S) := Fin.cases (neighbors g seen r) w.rest
      refine ⟨⟨w.size+1,c,ns,Nat.succ_le_succ w.lengthBound,?_,?_,?_⟩⟩
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa [ns, Nat.add_comm] using Nat.succ_le_succ here'
        · have h := w.capacity j
          simp only [Fin.val_succ,ns, Fin.cases_succ]
          omega
      · intro t ha hb
        by_cases ra : r = g.first t
        · exact ⟨0, Or.inl ra⟩
        by_cases rb : r = g.second t
        · exact ⟨0, Or.inr rb⟩
        obtain ⟨j,hj⟩ := w.cover t (by simpa [List.mem_cons] using And.intro (Ne.symm ra) ha)
          (by simpa [List.mem_cons] using And.intro (Ne.symm rb) hb)
        exact ⟨j.succ,hj⟩
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro t ha hb prior
          exact ⟨fun ra => (mem_neighbors ..).mpr ⟨t,ha,hb,Or.inl ⟨ra,rfl⟩⟩,
                 fun rb => (mem_neighbors ..).mpr ⟨t,ha,hb,Or.inr ⟨rb,rfl⟩⟩⟩
        · intro t ha hb prior
          have root := prior 0 (by simp)
          have ra : r ≠ g.first t := root.1
          have rb : r ≠ g.second t := root.2
          apply w.localCover j t (by simpa [List.mem_cons] using And.intro (Ne.symm ra) ha)
            (by simpa [List.mem_cons] using And.intro (Ne.symm rb) hb)
          intro l hl
          exact prior l.succ (by simpa using hl)

/-- The search accepts a budget exactly when some whole-row policy attains it
for every admissible trajectory, including arbitrary replacement row values. -/
theorem order_search_exact (g : EdgePanel S T) (d : Nat) :
    orderSearch g [] d = true ↔
      ∃ p : M8Adaptive.AdaptivePolicy S T d,
        M8Adaptive.Correct p (fun x => M8Audit.rowDist x g.proxy ≤ 2) 1 := by
  constructor
  · intro feasible
    obtain ⟨rs,hrs⟩ := (search_iff ..).mp feasible
    obtain ⟨w⟩ := to_indexed g [] rs d hrs
    exact ordered_graph_upper g w.size d w.center w.rest w.lengthBound w.capacity
      (fun t => w.cover t (by simp) (by simp))
      (fun j t => w.localCover j t (by simp) (by simp))
  · rintro ⟨p,hp⟩
    exact (search_iff ..).mpr ⟨_, clean_order_necessary g p hp⟩

/-- Worst cost along a fixed clean order: one query now, then the greater
of the unpaid neighbors and the budget for the remaining clean order. -/
def orderPrice (g : EdgePanel S T) : List (Fin S) → List (Fin S) → Nat
  | _, [] => 0
  | seen, r::rs => 1 + max (neighbors g seen r).length (orderPrice g (r::seen) rs)

theorem fits_iff_price (g : EdgePanel S T) (seen rs : List (Fin S)) (d : Nat) :
    fitsOrder g seen rs d = true ↔
      (∀ t, g.first t ∈ seen ∨ g.first t ∈ rs ∨ g.second t ∈ seen ∨ g.second t ∈ rs) ∧
      orderPrice g seen rs ≤ d := by
  induction rs generalizing seen d with
  | nil => simp [fitsOrder, covered, orderPrice]
  | cons r rs ih =>
    cases d with
    | zero => simp [fitsOrder, orderPrice]
    | succ d =>
      simp only [fitsOrder, Bool.and_eq_true, decide_eq_true_eq, ih, orderPrice,
        List.mem_cons]
      constructor
      · rintro ⟨localCost,cover,tailCost⟩
        constructor
        · intro t
          have h := cover t
          grind
        · omega
      · rintro ⟨cover,price⟩
        refine ⟨by omega, ?_, by omega⟩
        intro t
        have h := cover t
        grind

/-- Certificate form of the minimax value: minimize orderPrice over all
vertex-cover orders. Repeated edges do not increase the distinct-neighbor cost. -/
theorem budget_iff_cover_price (g : EdgePanel S T) (d : Nat) :
    (∃ p : M8Adaptive.AdaptivePolicy S T d,
      M8Adaptive.Correct p (fun x => M8Audit.rowDist x g.proxy ≤ 2) 1) ↔
    ∃ rs, (∀ t, g.first t ∈ rs ∨ g.second t ∈ rs) ∧ orderPrice g [] rs ≤ d := by
  rw [← order_search_exact, search_iff]
  simp only [fits_iff_price, List.not_mem_nil, false_or]

#print axioms fits_iff_price
#print axioms budget_iff_cover_price
#print axioms to_indexed
#print axioms order_search_exact
end M8GraphOrder
