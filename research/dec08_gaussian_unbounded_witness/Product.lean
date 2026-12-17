import Std

namespace GaussianArity
/-- Remove a missing alphabet symbol by order-preserving index compression. -/
def skipSymbol (hole x : Nat) : Nat := if x < hole then x else x - 1
def insertHole (hole v : Nat) : Nat := if v < hole then v else v + 1

theorem omit_range (m hole x : Nat) (hh : hole < m) (hx : x < m)
    (hne : x ≠ hole) : skipSymbol hole x < m - 1 := by
  unfold skipSymbol; split <;> omega

theorem insert_omit (hole x : Nat) (hne : x ≠ hole) :
    insertHole hole (skipSymbol hole x) = x := by
  by_cases h : x < hole
  · simp [skipSymbol, insertHole, h]
  · have hp : ¬ (x - 1 < hole) := by omega
    simp [skipSymbol, insertHole, h, hp]
    omega

/-- The missing symbol can depend on the coordinate. A message cell with
    one missing symbol per coordinate thus injects into the shorter box. -/
theorem box_compression_injective {ι : Type} (hole x y : ι → Nat)
    (hx : ∀ i, x i ≠ hole i) (hy : ∀ i, y i ≠ hole i)
    (same : ∀ i, skipSymbol (hole i) (x i) = skipSymbol (hole i) (y i)) : x = y := by
  funext i
  calc x i = insertHole (hole i) (skipSymbol (hole i) (x i)) := (insert_omit _ _ (hx i)).symm
       _ = insertHole (hole i) (skipSymbol (hole i) (y i)) := congrArg _ (same i)
       _ = y i := insert_omit _ _ (hy i)


/-- A family of cells, each of bounded size, cannot represent an
    unrestricted m^n alphabet product unless this cardinality bound holds.
    Coverage is expressed by the total count, valid also when boxes overlap. -/
theorem cell_total_le (a : Nat) (counts : List Nat) (h : ∀ c ∈ counts, c ≤ a) :
    counts.sum ≤ counts.length * a := by
  induction counts with
  | nil => simp
  | cons c cs ih =>
    have hc : c ≤ a := h c (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem product_cover_bound (m n : Nat) (counts : List Nat)
    (cells : ∀ c ∈ counts, c ≤ (m-1)^n) (cover : m^n ≤ counts.sum) :
    m^n ≤ counts.length * (m-1)^n :=
  Nat.le_trans cover (cell_total_le _ _ cells)

#print axioms omit_range
#print axioms insert_omit
#print axioms box_compression_injective
#print axioms cell_total_le
#print axioms product_cover_bound
end GaussianArity
