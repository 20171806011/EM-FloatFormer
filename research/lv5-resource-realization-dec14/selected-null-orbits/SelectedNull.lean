import Init.Data.List.MinMax

namespace SelectedNull

theorem filter_length_mono {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ a, a ∈ xs → p a = true → q a = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have hTail : ∀ b, b ∈ t → p b = true → q b = true :=
      fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ht := ih hTail
    cases hp : p a <;> cases hq : q a
    · simpa [hp, hq] using ht
    · simp [hp, hq]; omega
    · have := h a (by simp) hp
      simp [hq] at this
    · simpa [hp, hq] using ht

def rank (xs : List Nat) (s : Nat) : Nat :=
  (xs.filter (fun a => decide (s ≤ a))).length

def rejectionSet (xs : List Nat) (k : Nat) : List Nat :=
  xs.filter (fun x => decide (rank xs x ≤ k))

theorem tiesConservative (xs : List Nat) (k : Nat) :
    (rejectionSet xs k).length ≤ k := by
  cases hmin : (rejectionSet xs k).min? with
  | none =>
    rw [List.min?_eq_none_iff.mp hmin]
    simp
  | some a =>
    have amin := List.min?_eq_some_iff.mp hmin
    have ha := List.mem_filter.mp amin.1
    have hka : rank xs a ≤ k := of_decide_eq_true ha.2
    have hs : ∀ v, v ∈ xs → decide (rank xs v ≤ k) = true → decide (a ≤ v) = true := by
      intro v hx hv
      exact decide_eq_true (amin.2 v (List.mem_filter.mpr ⟨hx,hv⟩))
    exact Nat.le_trans (filter_length_mono xs _ _ hs) hka

-- Eligibility acts on indexed copies: duplicate scores remain separate entries.
def selectiveRank (pool : List (Nat × Bool)) (s : Nat) : Nat :=
  rank ((pool.filter Prod.snd).map Prod.fst) s

theorem selectedTiesConservative (pool : List (Nat × Bool)) (k : Nat) :
    (rejectionSet ((pool.filter Prod.snd).map Prod.fst) k).length ≤ k :=
  tiesConservative _ _

theorem selectiveCanImproveResolution :
    selectiveRank [(3,true),(2,false),(1,true)] 3 = 1 ∧
    selectiveRank [(3,true),(2,false),(1,true)] 1 = 2 := by decide

theorem tiedLargestCostsMultiplicity :
    rank [1,3,3,2] 3 = 2 ∧ (rejectionSet [1,3,3,2] 1).isEmpty = true := by decide

-- Actual event counts on an ordered pair of independent uniform group states.
def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun x => (List.range n).map (fun y => (x,y)))

def firstStrict (z : Nat × Nat) : Bool := decide (z.2 < z.1)

theorem ternaryNoSelection :
    ((pairs 3).filter firstStrict).length = 3 ∧ (pairs 3).length = 9 := by decide

theorem ternaryHighAcceptanceInflates :
    let q := (pairs 3).filter (fun z => z.1 == 2)
    (q.filter firstStrict).length = 2 ∧ q.length = 3 := by decide

theorem ternaryLowAcceptanceSuppresses :
    let q := (pairs 3).filter (fun z => z.1 == 0)
    (q.filter firstStrict).length = 0 ∧ q.length = 3 := by decide

-- Conditional rejection under a correction using a lower bound on eligible mass.
-- Scale denominators to integers; a successful selected event is a subset
-- of the unselected rejection event.  No exchangeability under E is assumed.
theorem acceptanceMassCorrection (r selected whole cap den acceptLo : Nat)
    (hSub : r ≤ whole)
    (hTail : den * whole ≤ cap * acceptLo)
    (hLo : acceptLo ≤ selected) :
    den * r ≤ cap * selected := by
  exact Nat.le_trans (Nat.mul_le_mul_left den hSub)
    (Nat.le_trans hTail (Nat.mul_le_mul_left cap hLo))

-- Envelope correction without a global acceptance-probability estimate.
-- x and y are the selected tail and selected non-tail counts.
-- X includes all possible tail indices; Y includes all certain non-tail indices.
theorem partialEligibilityEnvelope (x y X Y : Nat) (hx : x ≤ X) (hy : Y ≤ y) :
    x * (X + Y) ≤ X * (x + y) := by
  have h : x * Y ≤ X * y := Nat.le_trans (Nat.mul_le_mul_right Y hx)
    (Nat.mul_le_mul_left X hy)
  simpa [Nat.mul_add, Nat.mul_comm X x] using Nat.add_le_add_left h (x * X)

def bitKeep (a b : Bool) : List (Nat × Nat) :=
  (pairs 2).filter (fun z => if z.1 == 0 then a else b)

theorem swappedBitGroupCannotInflateStrictFirst (a b : Bool) :
    2 * ((bitKeep a b).filter firstStrict).length ≤ (bitKeep a b).length := by
  cases a <;> cases b <;> decide

theorem acceptedTailCanSaturate :
    let kept := (pairs 3).filter firstStrict
    (kept.filter firstStrict).length = kept.length ∧ kept.length > 0 := by decide

-- Finite unnormalised selected masses.  A positive common denominator does not
-- change equality of the normalized masses.  Equal base atoms need equal filter
-- weights, and vice versa, to stay exchangeable on the given orbit.
theorem selectiveOrbitMassEquality (base w₁ w₂ : Nat) (hb : 0 < base) :
    base * w₁ = base * w₂ ↔ w₁ = w₂ := by
  constructor
  · intro h
    exact Nat.le_antisymm
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) hb)
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h.symm) hb)
  · intro h
    rw [h]

end SelectedNull
