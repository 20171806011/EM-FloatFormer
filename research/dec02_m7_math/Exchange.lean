import Std

/-! One frozen question and block. Rows are the pre-reveal action (selected
window 1 or 0). Columns are future score differences +1, 0, -1. Scores and
gains here are counts; divide by the positive block size for accuracies. -/

namespace M7.Exchange

structure Table where
  sP : Nat
  sZ : Nat
  sM : Nat
  uP : Nat
  uZ : Nat
  uM : Nat
  deriving Repr

/-- Six off-diagonal pair counts. The first sign is the record in row 1 and
the second sign the record in row 0 before exchanging their outcome pairs.
Same-sign pairs can be discarded: they cost budget and preserve the table. -/
structure Moves where
  pz : Nat
  pm : Nat
  zp : Nat
  zm : Nat
  mp : Nat
  mz : Nat
  deriving Repr

/-- Row/column capacities enforce disjoint use of records. Each nonnegative
integer matrix obeying these constraints yields a matching of individual
record IDs; see `realize_pairs` below. -/
structure Legal (t : Table) (k : Nat) (v : Moves) : Prop where
  sP : v.pz + v.pm ≤ t.sP
  sZ : v.zp + v.zm ≤ t.sZ
  sM : v.mp + v.mz ≤ t.sM
  uP : v.zp + v.mp ≤ t.uP
  uZ : v.pz + v.mz ≤ t.uZ
  uM : v.pm + v.zm ≤ t.uM
  budget : v.pz + v.pm + v.zp + v.zm + v.mp + v.mz ≤ k

/-- Individual records may be enumerated within each sign in each row. -/
inductive Sign | plus | zero | minus deriving DecidableEq
inductive Edge | pz | pm | zp | zm | mp | mz deriving DecidableEq

def multiplicity (v : Moves) : Edge → Nat
  | .pz => v.pz | .pm => v.pm | .zp => v.zp
  | .zm => v.zm | .mp => v.mp | .mz => v.mz

def selectedCount (t : Table) : Sign → Nat
  | .plus => t.sP | .zero => t.sZ | .minus => t.sM
def unselectedCount (t : Table) : Sign → Nat
  | .plus => t.uP | .zero => t.uZ | .minus => t.uM

/-- For each edge, assign contiguous, nonoverlapping IDs at both ends.
The arguments identify the edge type and the within-type pair index. -/
def selectedId (v : Moves) (e : Edge) (i : Nat) : Sign × Nat :=
  match e with
  | .pz => (.plus, i) | .pm => (.plus, v.pz + i)
  | .zp => (.zero, i) | .zm => (.zero, v.zp + i)
  | .mp => (.minus, i) | .mz => (.minus, v.mp + i)

def unselectedId (v : Moves) (e : Edge) (i : Nat) : Sign × Nat :=
  match e with
  | .zp => (.plus, i) | .mp => (.plus, v.zp + i)
  | .pz => (.zero, i) | .mz => (.zero, v.pz + i)
  | .pm => (.minus, i) | .zm => (.minus, v.pm + i)

theorem realize_pairs {t : Table} {k : Nat} {v : Moves} (h : Legal t k v) :
    (∀ e i, i < multiplicity v e →
      (selectedId v e i).2 < selectedCount t (selectedId v e i).1 ∧
      (unselectedId v e i).2 < unselectedCount t (unselectedId v e i).1) ∧
    (∀ e d i j, i < multiplicity v e → j < multiplicity v d →
      (selectedId v e i = selectedId v d j ∨ unselectedId v e i = unselectedId v d j) →
      e = d ∧ i = j) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  constructor
  · intro e i hi
    cases e <;> simp_all [multiplicity, selectedId, unselectedId, selectedCount, unselectedCount] <;> omega
  · intro e d i j hi hj heq
    cases e <;> cases d <;> simp_all [multiplicity, selectedId, unselectedId] <;> omega

def afterMoves (t : Table) (v : Moves) : Table where
  sP := t.sP - (v.pz + v.pm) + (v.zp + v.mp)
  sZ := t.sZ - (v.zp + v.zm) + (v.pz + v.mz)
  sM := t.sM - (v.mp + v.mz) + (v.pm + v.zm)
  uP := t.uP - (v.zp + v.mp) + (v.pz + v.pm)
  uZ := t.uZ - (v.pz + v.mz) + (v.zp + v.zm)
  uM := t.uM - (v.pm + v.zm) + (v.mp + v.mz)

/-- History-group sizes and the complete contrast histogram. -/
def margins (t : Table) : Nat × Nat × Nat × Nat × Nat :=
  (t.sP + t.sZ + t.sM, t.uP + t.uZ + t.uM, t.sP + t.uP, t.sZ + t.uZ, t.sM + t.uM)

theorem margins_preserved {t : Table} {k : Nat} {v : Moves} (h : Legal t k v) :
    margins (afterMoves t v) = margins t := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  simp [margins, afterMoves]
  omega

/-- false compares with fixed window 0, true with fixed window 1. -/
def gain (t : Table) (fixedOne : Bool) : Int :=
  if fixedOne then (t.uM : Int) - t.uP else (t.sP : Int) - t.sM

def dropScore (v : Moves) : Int :=
  (v.pz : Int) + 2 * v.pm + v.zm - v.zp - 2 * v.mp - v.mz

theorem gain_after {t : Table} {k : Nat} {v : Moves} (h : Legal t k v)
    (f : Bool) : gain (afterMoves t v) f = gain t f - dropScore v := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  cases f <;> simp [gain, afterMoves, dropScore] <;> omega

def x (t : Table) (k : Nat) : Nat := min k (min t.sP (t.uM + t.uZ))
def y (t : Table) (k : Nat) : Nat := min k (min t.uM (t.sP + t.sZ))
def radius (t : Table) (k : Nat) : Int := (x t k : Int) + y t k

theorem drop_bound {t : Table} {k : Nat} {v : Moves} (h : Legal t k v) :
    dropScore v ≤ radius t k := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  have h₁ : v.pz + v.pm ≤ x t k := by
    unfold x
    omega
  have h₂ : v.zm + v.pm ≤ y t k := by
    unfold y
    omega
  unfold dropScore radius
  omega

/-- Use +/− pairs for both cuts, then give the remaining cut the necessary
zero partners. The two single-cut bounds thus share one feasible witness. -/
def worst (t : Table) (k : Nat) : Moves :=
  let a := x t k
  let b := y t k
  let common := min a b
  ⟨a - common, common, 0, b - common, 0, 0⟩

theorem worst_legal (t : Table) (k : Nat) : Legal t k (worst t k) := by
  constructor <;> simp [worst, x, y] <;> omega

theorem worst_drop (t : Table) (k : Nat) :
    dropScore (worst t k) = radius t k := by
  simp [worst, radius, dropScore]
  omega

/-- Reverse the signs of both potential-score contrasts. -/
def reverseSigns (t : Table) : Table := ⟨t.sM, t.sZ, t.sP, t.uM, t.uZ, t.uP⟩
def reverseMoves (v : Moves) : Moves := ⟨v.mz, v.mp, v.zm, v.zp, v.pm, v.pz⟩

theorem reverse_legal {t : Table} {k : Nat} {v : Moves} (h : Legal t k v) :
    Legal (reverseSigns t) k (reverseMoves v) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  constructor <;> simp [reverseSigns, reverseMoves] <;> omega

theorem reverse_drop (v : Moves) : dropScore (reverseMoves v) = -dropScore v := by
  simp [dropScore, reverseMoves]
  omega

def best (t : Table) (k : Nat) : Moves := reverseMoves (worst (reverseSigns t) k)

theorem best_legal (t : Table) (k : Nat) : Legal t k (best t k) :=
  reverse_legal (worst_legal (reverseSigns t) k)

theorem best_drop (t : Table) (k : Nat) :
    dropScore (best t k) = -radius (reverseSigns t) k := by
  rw [best, reverse_drop, worst_drop]

/-- Exact extrema, both attained, against either training-fixed action. -/
theorem sharp_bounds (t : Table) (k : Nat) (f : Bool) :
    (∀ v, Legal t k v →
      gain t f - radius t k ≤ gain (afterMoves t v) f ∧
      gain (afterMoves t v) f ≤ gain t f + radius (reverseSigns t) k) ∧
    (∃ v, Legal t k v ∧ gain (afterMoves t v) f = gain t f - radius t k) ∧
    (∃ v, Legal t k v ∧ gain (afterMoves t v) f = gain t f + radius (reverseSigns t) k) := by
  constructor
  · intro v h
    rw [gain_after h]
    have hl := drop_bound h
    have hu := drop_bound (reverse_legal h)
    rw [reverse_drop] at hu
    omega
  · constructor
    · exact ⟨_, worst_legal t k, (gain_after (worst_legal t k) f).trans
        (by rw [worst_drop])⟩
    · exact ⟨_, best_legal t k, (gain_after (best_legal t k) f).trans
        (by rw [best_drop]; omega)⟩

theorem guaranteed_positive_iff (t : Table) (k : Nat) (f : Bool) :
    (∀ v, Legal t k v → 0 < gain (afterMoves t v) f) ↔ radius t k < gain t f := by
  obtain ⟨bounds, ⟨v, hv, eqn⟩, _⟩ := sharp_bounds t k f
  constructor
  · intro hp
    have := hp v hv
    omega
  · intro hp v hv
    have := (bounds v hv).1
    omega

/-- Gain over the better of the two fixed windows on the evaluation block.
Both comparators have the same attainable extremizing moves. -/
def bestFixedGain (t : Table) : Int := min (gain t false) (gain t true)

theorem best_fixed_gain_after {t : Table} {k : Nat} {v : Moves} (h : Legal t k v) :
    bestFixedGain (afterMoves t v) = bestFixedGain t - dropScore v := by
  unfold bestFixedGain
  rw [gain_after h, gain_after h]
  omega

theorem best_fixed_sharp (t : Table) (k : Nat) :
    (∀ v, Legal t k v →
      bestFixedGain t - radius t k ≤ bestFixedGain (afterMoves t v) ∧
      bestFixedGain (afterMoves t v) ≤ bestFixedGain t + radius (reverseSigns t) k) ∧
    (bestFixedGain (afterMoves t (worst t k)) = bestFixedGain t - radius t k) ∧
    (bestFixedGain (afterMoves t (best t k)) = bestFixedGain t + radius (reverseSigns t) k) := by
  constructor
  · intro v h
    rw [best_fixed_gain_after h]
    have hl := drop_bound h
    have hu := drop_bound (reverse_legal h)
    rw [reverse_drop] at hu
    omega
  · rw [best_fixed_gain_after (worst_legal t k), worst_drop,
        best_fixed_gain_after (best_legal t k), best_drop]
    omega

/-- Two future blocks with the same row and sign margins can give either
+1 or -1 count against either fixed action, by just one exchanged pair. -/
theorem opposite_sign_example :
    let t : Table := ⟨1, 0, 0, 0, 0, 1⟩
    let v : Moves := ⟨0, 1, 0, 0, 0, 0⟩
    Legal t 1 v ∧ margins (afterMoves t v) = margins t ∧
    (∀ f, gain t f = 1 ∧ gain (afterMoves t v) f = -1) := by
  dsimp only
  refine ⟨?_, rfl, ?_⟩
  · constructor <;> decide
  · intro f
    cases f <;> decide

end M7.Exchange

#print axioms M7.Exchange.realize_pairs
#print axioms M7.Exchange.margins_preserved
#print axioms M7.Exchange.gain_after
#print axioms M7.Exchange.drop_bound
#print axioms M7.Exchange.worst_legal
#print axioms M7.Exchange.worst_drop
#print axioms M7.Exchange.reverse_legal
#print axioms M7.Exchange.reverse_drop
#print axioms M7.Exchange.best_legal
#print axioms M7.Exchange.best_drop
#print axioms M7.Exchange.sharp_bounds
#print axioms M7.Exchange.guaranteed_positive_iff
#print axioms M7.Exchange.best_fixed_gain_after
#print axioms M7.Exchange.best_fixed_sharp
#print axioms M7.Exchange.opposite_sign_example
