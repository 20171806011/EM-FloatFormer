import Sharp

/-! A direct proxy-column test for whether changing one specified lineage can
change the finite-panel lifetime. Each positive test has a one-cell witness. -/
namespace M8Lifetime

def onlyRow {S : Nat} (i : Fin S) : Mask S := fun r => decide (r = i)

def writeCell {S T : Nat} (y : Trace S T) (i : Fin S) (j : Fin T)
    (bit : Bool) : Trace S T :=
  fun r t => if r = i ∧ t = j then bit else y r t

theorem writeCell_fits {S T : Nat} (y : Trace S T) (i : Fin S) (j : Fin T)
    (bit : Bool) : Fits y (writeCell y i j bit) (onlyRow i) := by
  intro r outside t
  have ne : r ≠ i := by simpa [onlyRow] using outside
  simp [writeCell, ne]

/-- A column's total changes by exactly its overwritten ballot. -/
theorem single_row_count {S T : Nat} {y x : Trace S T} {i : Fin S}
    (fits : Fits y x (onlyRow i)) (j : Fin T) :
    total x j + (if y i j then 1 else 0) =
      total y j + (if x i j then 1 else 0) := by
  let votes := fun (z : Trace S T) => (List.finRange S).map (fun r => z r j)
  have asCount (z : Trace S T) : total z j = (votes z).countP id := by
    simp [total, countRows, votes, Function.comp_def]
  have hi : i.val < (votes y).length := by simp [votes]
  have setEq : votes x = (votes y).set i.val (x i j) := by
    apply List.ext_getElem
    · simp [votes]
    · intro r hr hset
      have hrS : r < S := by simpa [votes] using hr
      let s : Fin S := ⟨r, hrS⟩
      rw [List.getElem_set]
      by_cases eq : i.val = r
      · have si : s = i := Fin.ext eq.symm
        simpa [votes, eq, s] using congrArg (fun u => x u j) si
      · have ne : s ≠ i := fun e => eq (congrArg Fin.val e).symm
        have outside : onlyRow i s = false := by simp [onlyRow, ne]
        simpa [votes, eq, s] using fits s outside j
  have indexVote : (votes y)[i.val] = y i j := by simp [votes]
  have bitBound := List.boole_getElem_le_countP (p := id) hi
  have edit := List.countP_set (p := id) (a := x i j) hi
  rw [asCount x, asCount y, setEq]
  rw [edit, indexVote]
  rw [indexVote] at bitBound
  simp only [id_eq] at *
  omega

theorem countRows_onlyRow {S : Nat} (i : Fin S) : countRows (onlyRow i) = 1 := by
  let blank : Trace S 1 := fun _ _ => false
  let unit : Trace S 1 := fun r _ => onlyRow i r
  have fits : Fits blank unit (onlyRow i) := by
    intro r outside _
    exact outside
  have count := single_row_count fits (0 : Fin 1)
  change (List.finRange S).countP (fun r => decide (r = i)) = 1
  simpa [total, blank, unit, onlyRow, countRows] using count

theorem budget_one_iff_empty_or_onlyRow {S : Nat} (B : Mask S) :
    Budget 1 B ↔ B = (fun _ => false) ∨ ∃ i, B = onlyRow i := by
  let marked := (List.finRange S).filter B
  have mem (r : Fin S) : r ∈ marked ↔ B r = true := by
    simp [marked, List.mem_filter, List.finRange, List.mem_ofFn]
  constructor
  · intro budget
    have small : marked.length ≤ 1 := by
      simpa [Budget, countRows, List.countP_eq_length_filter, marked] using budget
    by_cases empty : marked.length = 0
    · left
      have noRows := List.eq_nil_iff_length_eq_zero.mpr empty
      funext r
      have absent := mem r
      simp [noRows] at absent
      exact absent
    · right
      obtain ⟨i, rows⟩ := List.length_eq_one_iff.mp (show marked.length = 1 by omega)
      refine ⟨i, ?_⟩
      funext r
      have member := mem r
      simp [rows] at member
      by_cases eq : r = i
      · have inside := member.mp eq
        simp only [onlyRow, eq, decide_true] at *
        exact inside
      · have outside : B r = false := by
          cases hr : B r
          · rfl
          · exact False.elim (eq (member.mpr hr))
        simp [onlyRow, eq, outside]
  · rintro (rfl | ⟨i, rfl⟩)
    · simp [Budget, countRows]
    · simp [Budget, countRows_onlyRow]

def PivotAt {S T : Nat} (y : Trace S T) (q : Nat) (i : Fin S) : Prop :=
  (∃ j : Fin T, j.val < lifetime y q ∧ total y j = q ∧ y i j = true) ∨
  (∃ j : Fin T, j.val = lifetime y q ∧ total y j + 1 = q ∧ y i j = false)

theorem pivot_necessary {S T : Nat} {y x : Trace S T} {i : Fin S} {q : Nat}
    (fits : Fits y x (onlyRow i)) (changed : lifetime x q ≠ lifetime y q) :
    PivotAt y q i := by
  obtain ⟨xBound, xBefore, xFails⟩ := lifetime_spec x q
  obtain ⟨yBound, yBefore, yFails⟩ := lifetime_spec y q
  rcases Nat.lt_or_gt_of_ne changed with earlier | later
  · let j : Fin T := ⟨lifetime x q, Nat.lt_of_lt_of_le earlier yBound⟩
    have oldPass := yBefore j earlier
    have newFail := xFails j rfl
    have count := single_row_count fits j
    left
    refine ⟨j, earlier, ?_⟩
    cases hy : y i j <;> cases hx : x i j <;> simp [hy, hx] at count ⊢ <;> omega
  · let j : Fin T := ⟨lifetime y q, Nat.lt_of_lt_of_le later xBound⟩
    have oldFail := yFails j rfl
    have newPass := xBefore j later
    have count := single_row_count fits j
    right
    refine ⟨j, rfl, ?_⟩
    cases hy : y i j <;> cases hx : x i j <;> simp [hy, hx] at count ⊢ <;> omega

theorem pivot_one_cell {S T : Nat} {y : Trace S T} {i : Fin S} {q : Nat}
    (pivot : PivotAt y q i) :
    ∃ j : Fin T, ∃ bit : Bool, lifetime (writeCell y i j bit) q ≠ lifetime y q := by
  rcases pivot with ⟨j, early, count, bit⟩ | ⟨j, atEnd, count, bit⟩
  · refine ⟨j, false, ?_⟩
    intro same
    have before := (lifetime_spec (writeCell y i j false) q).2.1 j (same ▸ early)
    have edit := single_row_count (writeCell_fits y i j false) j
    simp [writeCell, bit] at edit
    omega
  · refine ⟨j, true, ?_⟩
    intro same
    have atAge := (lifetime_spec (writeCell y i j true) q).2.2 j (atEnd.trans same.symm)
    have edit := single_row_count (writeCell_fits y i j true) j
    simp [writeCell, bit] at edit
    omega

theorem single_row_pivot_iff {S T : Nat} (y : Trace S T) (i : Fin S) (q : Nat) :
    (∃ x, Fits y x (onlyRow i) ∧ lifetime x q ≠ lifetime y q) ↔ PivotAt y q i := by
  constructor
  · rintro ⟨x, fits, changed⟩
    exact pivot_necessary fits changed
  · intro pivot
    obtain ⟨j, bit, changed⟩ := pivot_one_cell pivot
    exact ⟨writeCell y i j bit, writeCell_fits y i j bit, changed⟩

#print axioms writeCell_fits
#print axioms single_row_count
#print axioms countRows_onlyRow
#print axioms budget_one_iff_empty_or_onlyRow
#print axioms pivot_necessary
#print axioms pivot_one_cell
#print axioms single_row_pivot_iff

end M8Lifetime
