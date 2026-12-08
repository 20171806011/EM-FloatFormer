import AdaptiveAudit
import Solver

/-! Normal form on the proxy-answer path. Every deviation is priced by the
exact optimal remaining depth for that reply. A depth is feasible iff one
nonrepeating clean order has total worst cost within that depth. -/
namespace M8Backbone

open M8Lifetime M8Adaptive

abbrev Fee (S T : Nat) := List (Fin S) → Fin S → (Fin T → Bool) → Nat

def Clean {S T} (V : Trace S T → Prop) (y : Trace S T) (seen : List (Fin S))
    (x : Trace S T) : Prop := V x ∧ ∀ r ∈ seen, x r = y r

def Side {S T} (V : Trace S T → Prop) (y : Trace S T) (seen : List (Fin S))
    (i : Fin S) (a : Fin T → Bool) (x : Trace S T) : Prop :=
  Clean V y seen x ∧ x i = a

theorem clean_cons {S T} (V : Trace S T → Prop) (y : Trace S T)
    (seen : List (Fin S)) (i : Fin S) :
    Clean V y (i :: seen) = Side V y seen i (y i) := by
  funext x; apply propext
  simp [Clean, Side, and_left_comm, and_comm]

theorem clean_repeat {S T} (V : Trace S T → Prop) (y : Trace S T)
    {seen : List (Fin S)} {i : Fin S} (hi : i ∈ seen) :
    Side V y seen i (y i) = Clean V y seen := by
  funext x; apply propext
  exact ⟨And.left, fun h => ⟨h, h.2 i hi⟩⟩

/-- 'seen' is stored in reverse chronological order throughout. A clean leaf
may stop exactly when the lifetime is constant over all remaining worlds. -/
def ValidOrder {S T} (V : Trace S T → Prop) (y : Trace S T) (q : Nat) :
    List (Fin S) → List (Fin S) → Prop
  | seen, [] => ∃ h, ∀ x, Clean V y seen x → h = lifetime x q
  | seen, i :: tail => i ∉ seen ∧ ValidOrder V y q (i :: seen) tail

def maxCost : List Nat → Nat
  | [] => 0
  | n :: ns => max n (maxCost ns)

theorem maxCost_le (ns : List Nat) (d : Nat) :
    maxCost ns ≤ d ↔ ∀ n ∈ ns, n ≤ d := by
  induction ns with
  | nil => simp [maxCost]
  | cons n ns ih => simp [maxCost, Nat.max_le, ih]

/-- Include zero for the proxy reply. That reply's actual continuation is the
remaining clean order, handled separately by orderCost. -/
def offCost {S T} (y : Trace S T) (fee : Fee S T) (seen : List (Fin S))
    (i : Fin S) : Nat :=
  maxCost ((allMasks T).map (fun a =>
    if (List.finRange T).all (fun j => a j == y i j) then 0 else fee seen i a))

theorem offCost_le {S T} (y : Trace S T) (fee : Fee S T) (seen : List (Fin S))
    (i : Fin S) (d : Nat) :
    offCost y fee seen i ≤ d ↔ ∀ a, a ≠ y i → fee seen i a ≤ d := by
  have same (a : Fin T → Bool) :
      (List.finRange T).all (fun j => a j == y i j) = true ↔ a = y i := by
    simp [List.all_eq_true, List.finRange, List.mem_ofFn, funext_iff]
  unfold offCost
  rw [maxCost_le]
  constructor
  · intro all a ne
    have h := all _ (List.mem_map.mpr ⟨a, mem_allMasks a, rfl⟩)
    simpa only [ite_eq_right (fun h => ne ((same a).mp h))] using h
  · intro all n hn
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hn
    by_cases eq : a = y i
    · simp only [ite_eq_left ((same a).mpr eq), Nat.zero_le]
    · simpa only [ite_eq_right (fun h => eq ((same a).mp h))] using all a eq

def orderCost {S T} (y : Trace S T) (fee : Fee S T) :
    List (Fin S) → List (Fin S) → Nat
  | _, [] => 0
  | seen, i :: tail => 1 + max (offCost y fee seen i) (orderCost y fee (i :: seen) tail)

/-- All off-proxy children of a fresh query must have the indicated exact
depth. In the radius-two application these children have residual radius one. -/
def ExactFees {S T} (V : Trace S T → Prop) (y : Trace S T) (q : Nat)
    (fee : Fee S T) : Prop :=
  ∀ seen i, i ∉ seen → ∀ a, a ≠ y i → ∀ d,
    Bellman q (Side V y seen i a) d ↔ fee seen i a ≤ d

theorem bellman_iff_order {S T} (V : Trace S T → Prop) (y : Trace S T)
    (q : Nat) (fee : Fee S T) (exactFee : ExactFees V y q fee) (d : Nat)
    (seen : List (Fin S)) :
    Bellman q (Clean V y seen) d ↔
      ∃ order, ValidOrder V y q seen order ∧ orderCost y fee seen order ≤ d := by
  induction d generalizing seen with
  | zero =>
    constructor
    · exact fun leaf => ⟨[], leaf, Nat.zero_le _⟩
    · rintro ⟨order, good, cost⟩
      cases order with
      | nil => exact good
      | cons i tail => simp [orderCost] at cost
  | succ d ih =>
    constructor
    · rintro (leaf | ⟨i, children⟩)
      · exact ⟨[], leaf, Nat.zero_le _⟩
      · have cleanChild : Bellman q (Side V y seen i (y i)) d := children (y i)
        by_cases already : i ∈ seen
        · rw [clean_repeat V y already] at cleanChild
          obtain ⟨tail, good, cost⟩ := (ih seen).mp cleanChild
          exact ⟨tail, good, Nat.le_succ_of_le cost⟩
        · rw [← clean_cons] at cleanChild
          obtain ⟨tail, good, cost⟩ := (ih (i::seen)).mp cleanChild
          have off := (offCost_le y fee seen i d).mpr fun a ne =>
            (exactFee seen i already a ne d).mp (children a)
          refine ⟨i :: tail, ⟨already, good⟩, ?_⟩
          simp only [orderCost]; omega
    · rintro ⟨order, good, cost⟩
      cases order with
      | nil => exact Or.inl good
      | cons i tail =>
        obtain ⟨fresh, good⟩ := good
        change 1 + max _ _ ≤ d + 1 at cost
        have tailCost : orderCost y fee (i :: seen) tail ≤ d := by omega
        have off : offCost y fee seen i ≤ d := by omega
        refine Or.inr ⟨i, fun a => ?_⟩
        change Bellman q (Side V y seen i a) d
        by_cases eq : a = y i
        · rw [eq, ← clean_cons]
          exact (ih _).mpr ⟨tail, good, tailCost⟩
        · exact (exactFee seen i fresh a eq d).mpr ((offCost_le y fee seen i d).mp off a eq)

theorem policy_iff_order {S T} (V : Trace S T → Prop) (y : Trace S T)
    (q : Nat) (fee : Fee S T) (exactFee : ExactFees V y q fee) (d : Nat) :
    (∃ p : AdaptivePolicy S T d, Correct p V q) ↔
      ∃ order, ValidOrder V y q [] order ∧ orderCost y fee [] order ≤ d := by
  rw [minimax_iff]
  have eq : Clean V y [] = V := by funext x; simp [Clean]
  have answer := bellman_iff_order V y q fee exactFee d []
  rw [eq] at answer
  exact answer

/-- The original sharp mask criterion with all clean replies protected. -/
def cleanCandidate {S T} (y : Trace S T) (k q : Nat) (seen : List (Fin S)) (h : Nat) : Bool :=
  (allMasks S).any fun B => decide (Budget k B) && seen.all (fun r => !B r) &&
    decide (MaskPasses y B q h)

theorem cleanCandidate_iff {S T} (y : Trace S T) (k q : Nat) (seen : List (Fin S))
    (h : Nat) : cleanCandidate y k q seen h = true ↔
      ∃ x, Clean (fun x => M8Audit.rowDist x y ≤ k) y seen x ∧ lifetime x q = h := by
  simp only [cleanCandidate, List.any_eq_true, mem_allMasks, true_and, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨B, ⟨budget, protectedRows⟩, passes⟩
    obtain ⟨x, fit, life⟩ := (fixed_mask_iff y B q h).mpr passes
    exact ⟨x, ⟨(M8Design.distance_iff_mask x y k).mpr ⟨B, budget, fit⟩,
      fun i hi => funext (fit i (protectedRows i hi))⟩, lifetime_unique (lifetime_spec x q) life⟩
  · rintro ⟨x, ⟨dist, agrees⟩, rfl⟩
    let B := M8Design.mismatch x y
    have fit : Fits y x B := fun i hi => by simpa [B, M8Design.mismatch] using hi
    refine ⟨B, ⟨?_, ?_⟩, (fixed_mask_iff y B q _).mp ⟨x, fit, lifetime_spec x q⟩⟩
    · simpa [B, Budget, M8Design.distance_count] using dist
    · intro i hi; simp [B, M8Design.mismatch, agrees i hi]

def cleanStop {S T} (y : Trace S T) (k q : Nat) (seen : List (Fin S)) : Bool :=
  (List.range (T+1)).all (fun h => (h == lifetime y q) || !cleanCandidate y k q seen h)

theorem cleanStop_iff {S T} (y : Trace S T) (k q : Nat) (seen : List (Fin S)) :
    cleanStop y k q seen = true ↔ ValidOrder (fun x => M8Audit.rowDist x y ≤ k) y q seen [] := by
  unfold cleanStop
  rw [List.all_eq_true]
  constructor
  · intro stop
    refine ⟨lifetime y q, fun x hx => ?_⟩
    have onGrid : lifetime x q ∈ List.range (T+1) :=
      List.mem_range.mpr (Nat.lt_succ_of_le (lifetime_spec x q).1)
    have possible := (cleanCandidate_iff y k q seen _).mpr ⟨x, hx, rfl⟩
    have same := stop (lifetime x q) onGrid
    simp only [possible, Bool.not_true, Bool.or_false, beq_iff_eq] at same
    exact same.symm
  · rintro ⟨h, hspec⟩ j _
    by_cases possible : cleanCandidate y k q seen j = true
    · obtain ⟨x, hx, rfl⟩ := (cleanCandidate_iff y k q seen j).mp possible
      have hy : Clean (fun x => M8Audit.rowDist x y ≤ k) y seen y :=
        ⟨proxy_in_ball y k, fun _ _ => rfl⟩
      have eq := (hspec x hx).symm.trans (hspec y hy)
      simp [eq]
    · simp [possible]

def checkedOrder {S T} (y : Trace S T) (k q : Nat) : List (Fin S) → List (Fin S) → Bool
  | seen, [] => cleanStop y k q seen
  | seen, i :: tail => decide (i ∉ seen) && checkedOrder y k q (i :: seen) tail

theorem checkedOrder_iff {S T} (y : Trace S T) (k q : Nat) (seen order : List (Fin S)) :
    checkedOrder y k q seen order = true ↔ ValidOrder (fun x => M8Audit.rowDist x y ≤ k) y q seen order := by
  induction order generalizing seen with
  | nil => exact cleanStop_iff y k q seen
  | cons i tail ih => simp [checkedOrder, ValidOrder, ih]

theorem policy_iff_checked_order {S T} (y : Trace S T) (k q : Nat) (fee : Fee S T)
    (exactFee : ExactFees (fun x => M8Audit.rowDist x y ≤ k) y q fee) (d : Nat) :
    (∃ p : AdaptivePolicy S T d, Correct p (fun x => M8Audit.rowDist x y ≤ k) q) ↔
      ∃ order, checkedOrder y k q [] order = true ∧ orderCost y fee [] order ≤ d := by
  simpa only [checkedOrder_iff] using policy_iff_order _ y q fee exactFee d

#print axioms cleanCandidate_iff
#print axioms cleanStop_iff
#print axioms checkedOrder_iff
#print axioms policy_iff_checked_order

#print axioms clean_cons
#print axioms clean_repeat
#print axioms maxCost_le
#print axioms offCost_le
#print axioms bellman_iff_order
#print axioms policy_iff_order

end M8Backbone
