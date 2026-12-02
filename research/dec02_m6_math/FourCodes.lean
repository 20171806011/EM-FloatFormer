import PairFrontier

namespace M6.FourCodes
open ThresholdLower

/-- A message identifies one of 0,1,2 absent from both observed coordinates. -/
def encode (x : Fin 4 × Fin 4) : Fin 3 :=
  if x.1 ≠ 0 ∧ x.2 ≠ 0 then 0
  else if x.1 ≠ 1 ∧ x.2 ≠ 1 then 1 else 2

/-- The sorted remaining triple has smallest code 0 or 1, middle code 1 or 2,
and largest code 3. Emit its smallest member early on the first false result. -/
def decoder (m : Fin 3) (_ : Bool) : Reader (2^0) (Fin (2^2)) (Fin (2^2)) where
  initial := 0
  threshold := fun j _ => if j = 0 then (if m = 2 then 1 else 2) else 3
  branch := fun j _ bit =>
    if j = 0 then
      if bit then .inl 0 else .inr (if m = 0 then 1 else 0)
    else .inr (if bit then 3 else if m = 2 then 1 else 2)
  finish := fun _ => 3

theorem threeMessages : PairFrontier.Feasible 4 3 2 0 2 := by
  refine ⟨encode, decoder, ?_⟩
  rintro ⟨a,b⟩ q
  have all : ∀ x y : Fin 4, ∀ question : Bool,
      (read (decoder (encode (x,y)) question) PairCacheUpper.comparator
        (PairCacheUpper.coordinate (x,y) question) 2).val =
        (PairCacheUpper.coordinate (x,y) question).val := by decide
  exact all a b q

private theorem missedCode (r : Reader (2^0) (Fin (2^2)) (Fin (2^2))) :
    ∃ x : Fin 4, (read r PairCacheUpper.comparator x 2).val ≠ x.val := by
  apply Classical.byContradiction
  intro no
  have ok (x : Fin 4) : (read r PairCacheUpper.comparator x 2).val = x.val := by
    apply Classical.byContradiction
    intro fail
    exact no ⟨x, fail⟩
  let grid := fun i : Nat => (⟨min i 3, by omega⟩ : Fin 4)
  have bound := ordered_capacity r PairCacheUpper.comparator grid (by
    intro c i h
    simp [PairCacheUpper.comparator, grid] at h ⊢
    omega) 2 3 (by
    intro i hi eq
    have ea := ok (grid i)
    have eb := ok (grid (i+1))
    rw [eq] at ea
    have eg := ea.symm.trans eb
    simp [grid] at eg
    omega)
  contradiction

theorem notTwoMessages : ¬ PairFrontier.Feasible 4 2 2 0 2 := by
  rintro ⟨enc, dec, ok⟩
  obtain ⟨a,ha⟩ := missedCode (dec 0 false)
  obtain ⟨b,hb⟩ := missedCode (dec 1 true)
  let m := enc (a,b)
  have either : m = 0 ∨ m = 1 := by
    by_cases e : m.val = 0
    · exact Or.inl (Fin.ext e)
    · right
      exact Fin.ext (show m.val = 1 by have := m.isLt; omega)
  rcases either with h | h
  · have eq := ok (a,b) false
    change (read (dec m false) PairCacheUpper.comparator a 2).val = a.val at eq
    rw [h] at eq
    exact ha eq
  · have eq := ok (a,b) true
    change (read (dec m true) PairCacheUpper.comparator b 2).val = b.val at eq
    rw [h] at eq
    exact hb eq

#print axioms threeMessages
#print axioms notTwoMessages
end M6.FourCodes
