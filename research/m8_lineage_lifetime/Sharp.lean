import Std

/-!
Exact finite-panel identification of the first age whose binary-success count
falls below a prespecified threshold. A mask marks entire source lineages
whose proxy outcome may differ from the independently scored outcome.
-/
namespace M8Lifetime

abbrev Trace (S T : Nat) := Fin S → Fin T → Bool
abbrev Mask (S : Nat) := Fin S → Bool

def countRows {S : Nat} (p : Mask S) : Nat := (List.finRange S).countP p

def Budget {S : Nat} (k : Nat) (B : Mask S) : Prop := countRows B ≤ k

def total {S T : Nat} (x : Trace S T) (j : Fin T) : Nat :=
  countRows (fun i => x i j)

def Fits {S T : Nat} (y x : Trace S T) (B : Mask S) : Prop :=
  ∀ i, B i = false → ∀ j, x i j = y i j

/-- The state at later ages may recover. The endpoint T denotes right censoring. -/
def LifetimeIs {S T : Nat} (x : Trace S T) (q h : Nat) : Prop :=
  h ≤ T ∧ (∀ j : Fin T, j.val < h → q ≤ total x j) ∧
    (∀ j : Fin T, j.val = h → total x j < q)

/-- Executable first failing column; findIdx returns the length if all pass. -/
def lifetime {S T : Nat} (x : Trace S T) (q : Nat) : Nat :=
  (List.ofFn (total x)).findIdx (fun value => decide (value < q))

theorem lifetime_spec {S T : Nat} (x : Trace S T) (q : Nat) :
    LifetimeIs x q (lifetime x q) := by
  let values := List.ofFn (total x)
  let fails := fun value : Nat => decide (value < q)
  have bound : values.findIdx fails ≤ T := by
    simpa [values] using (List.findIdx_le_length (xs := values) (p := fails))
  refine ⟨bound, ?_, ?_⟩
  · intro j before
    have h := List.not_of_lt_findIdx (xs := values) (p := fails) before
    simpa [values, fails] using h
  · intro j atAge
    have inBounds : values.findIdx fails < values.length := by
      change j.val = values.findIdx fails at atAge
      rw [← atAge]
      simp [values]
    have h := List.findIdx_getElem (xs := values) (p := fails) (w := inBounds)
    change j.val = values.findIdx fails at atAge
    simp only [← atAge] at h
    simpa [values, fails] using h

theorem lifetime_unique {S T : Nat} {x : Trace S T} {q h h' : Nat}
    (a : LifetimeIs x q h) (b : LifetimeIs x q h') : h = h' := by
  obtain ⟨hBound, hBefore, hFail⟩ := a
  obtain ⟨hBound', hBefore', hFail'⟩ := b
  have incompatible (u v : Nat) (hv : v ≤ T)
      (before : ∀ j : Fin T, j.val < v → q ≤ total x j)
      (atU : ∀ j : Fin T, j.val = u → total x j < q) : ¬u < v := by
    intro lt
    let j : Fin T := ⟨u, Nat.lt_of_lt_of_le lt hv⟩
    exact (Nat.not_lt_of_le (before j lt)) (atU j rfl)
  exact Nat.le_antisymm
    (Nat.le_of_not_gt (incompatible h' h hBound hBefore hFail'))
    (Nat.le_of_not_gt (incompatible h h' hBound' hBefore' hFail))

def lower {S T : Nat} (y : Trace S T) (B : Mask S) (j : Fin T) : Nat :=
  countRows (fun i => if B i then false else y i j)

def upper {S T : Nat} (y : Trace S T) (B : Mask S) (j : Fin T) : Nat :=
  countRows (fun i => if B i then true else y i j)

theorem column_bounds {S T : Nat} {y x : Trace S T} {B : Mask S}
    (fits : Fits y x B) (j : Fin T) :
    lower y B j ≤ total x j ∧ total x j ≤ upper y B j := by
  constructor
  · apply List.countP_mono_left
    intro i _ bit
    cases hi : B i with
    | false => simpa [hi, fits i hi j] using bit
    | true => simp [hi] at bit
  · apply List.countP_mono_left
    intro i _ bit
    cases hi : B i with
    | false => simpa [hi, fits i hi j] using bit
    | true => simp [hi]

/-- One joint completion, using the same mask at every age. -/
def completion {S T : Nat} (y : Trace S T) (B : Mask S) (h : Nat) : Trace S T :=
  fun i j => if B i then decide (j.val < h) else y i j

theorem completion_fits {S T : Nat} (y : Trace S T) (B : Mask S) (h : Nat) :
    Fits y (completion y B h) B := by
  intro i hi j
  simp [completion, hi]

theorem completion_before {S T : Nat} (y : Trace S T) (B : Mask S) {h : Nat}
    {j : Fin T} (hj : j.val < h) :
    total (completion y B h) j = upper y B j := by
  simp [total, completion, upper, hj]

theorem completion_at {S T : Nat} (y : Trace S T) (B : Mask S) {h : Nat}
    {j : Fin T} (hj : j.val = h) :
    total (completion y B h) j = lower y B j := by
  simp [total, completion, lower, hj]

def MaskPasses {S T : Nat} (y : Trace S T) (B : Mask S) (q h : Nat) : Prop :=
  h ≤ T ∧ (∀ j : Fin T, j.val < h → q ≤ upper y B j) ∧
    (∀ j : Fin T, j.val = h → lower y B j < q)

theorem fixed_mask_iff {S T : Nat} (y : Trace S T) (B : Mask S) (q h : Nat) :
    (∃ x, Fits y x B ∧ LifetimeIs x q h) ↔ MaskPasses y B q h := by
  constructor
  · rintro ⟨x, fits, bound, before, atAge⟩
    exact ⟨bound,
      fun j hj => Nat.le_trans (before j hj) (column_bounds fits j).2,
      fun j hj => Nat.lt_of_le_of_lt (column_bounds fits j).1 (atAge j hj)⟩
  · rintro ⟨bound, before, atAge⟩
    refine ⟨completion y B h, completion_fits y B h, bound, ?_, ?_⟩
    · intro j hj
      rw [completion_before y B hj]
      exact before j hj
    · intro j hj
      rw [completion_at y B hj]
      exact atAge j hj

/-- Admissibility can account for both a lineage budget and verified rows. -/
def Possible {S T : Nat} (y : Trace S T) (allow : Mask S → Prop) (q h : Nat) : Prop :=
  ∃ B, allow B ∧ ∃ x, Fits y x B ∧ LifetimeIs x q h

theorem sharp_lifetime {S T : Nat} (y : Trace S T) (allow : Mask S → Prop)
    (q h : Nat) :
    Possible y allow q h ↔ ∃ B, allow B ∧ MaskPasses y B q h := by
  constructor
  · rintro ⟨B, valid, witness⟩
    exact ⟨B, valid, (fixed_mask_iff y B q h).mp witness⟩
  · rintro ⟨B, valid, checks⟩
    exact ⟨B, valid, (fixed_mask_iff y B q h).mpr checks⟩

#print axioms lifetime_spec
#print axioms lifetime_unique
#print axioms column_bounds
#print axioms completion_fits
#print axioms completion_before
#print axioms completion_at
#print axioms fixed_mask_iff
#print axioms sharp_lifetime

end M8Lifetime
