import GraphEnvelope

/-! A staircase star forest in the exact finite row and age types of the
general two-support bound. Centers come first in the row numbering. Ages
are grouped by star from the shortest star to the longest. -/
namespace M8Stair

open M8GraphEnvelope

def ages : Nat → Nat
  | 0 => 0
  | m+1 => ages m + (m+1)

def rows (m : Nat) : Nat := m + ages m

theorem rows_cap (m : Nat) : rows m = cap (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold rows at *
    simp only [ages, cap]
    omega

theorem row_count (m : Nat) : 2 * rows m + 2 = (m+1)*(m+2) := by
  rw [rows_cap, cap_formula]

theorem age_count (m : Nat) : 2 * ages m = m * (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change 2 * (ages m + (m+1)) = (m+1)*((m+1)+1)
    rw [Nat.mul_add, Nat.mul_succ (m+1) (m+1), Nat.succ_mul m (m+1)]
    omega

theorem ages_mono {i m : Nat} (h : i ≤ m) : ages i ≤ ages m := by
  induction m with
  | zero => have : i = 0 := by omega
            subst i; exact Nat.le_refl _
  | succ m ih =>
    by_cases eq : i = m+1
    · subst i; exact Nat.le_refl _
    · have := ih (by omega)
      simp only [ages]
      omega

def centerRow {m : Nat} (i : Fin m) : Fin (rows m) :=
  ⟨i.val, by have := i.isLt; unfold rows; omega⟩

def leafRow {m : Nat} (t : Fin (ages m)) : Fin (rows m) :=
  ⟨m + t.val, by have := t.isLt; unfold rows; omega⟩

theorem center_inj {m : Nat} {i j : Fin m} (h : centerRow i = centerRow j) : i = j :=
  Fin.ext (congrArg (fun a : Fin (rows m) => a.val) h)

theorem leaf_inj {m : Nat} {a b : Fin (ages m)} (h : leafRow a = leafRow b) : a = b := by
  have eq := congrArg Fin.val h
  change m + a.val = m + b.val at eq
  apply Fin.ext
  omega

theorem center_ne_leaf {m : Nat} (i : Fin m) (t : Fin (ages m)) : centerRow i ≠ leafRow t := by
  intro e
  have h := congrArg Fin.val e
  change i.val = m + t.val at h
  have := i.isLt
  omega

def owner : (m : Nat) → Fin (ages m) → Fin m
  | 0, t => Fin.elim0 t
  | m+1, t =>
    if h : t.val < ages m then (owner m ⟨t.val,h⟩).succ else 0

/-- The j-th leaf of center i corresponds to the j-th age in its own block. -/
def ageOf {m : Nat} (i : Fin m) (j : Fin (m-i.val)) : Fin (ages m) :=
  ⟨ages (m-i.val-1) + j.val, by
    have pos : 0 < m-i.val := by have := i.isLt; omega
    have hj := j.isLt
    have eq : m-i.val = (m-i.val-1)+1 := by omega
    have step : ages (m-i.val) = ages (m-i.val-1) + (m-i.val) := by
      conv => lhs; rw [eq, ages]
      omega
    have ub := ages_mono (Nat.sub_le m i.val)
    omega⟩

theorem ageOf_inj {m : Nat} {i : Fin m} {j k : Fin (m-i.val)}
    (e : ageOf i j = ageOf i k) : j=k := by
  have h := congrArg Fin.val e
  change ages _ + j.val = ages _ + k.val at h
  apply Fin.ext
  omega

theorem owner_ageOf {m : Nat} (i : Fin m) (j : Fin (m-i.val)) :
    owner m (ageOf i j) = i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rcases i with ⟨idx,hi⟩
    cases idx with
    | zero =>
      have hn : ¬(ageOf (m:=m+1) ⟨0,hi⟩ j).val < ages m := by
        change ¬(ages ((m+1)-0-1) + j.val < ages m)
        simp
      rw [owner, dite_eq_right hn]
      rfl
    | succ k =>
      let i' : Fin m := ⟨k, by omega⟩
      let j' : Fin (m-i'.val) := ⟨j.val, by simpa [i'] using j.isLt⟩
      have hv : (ageOf (m:=m+1) ⟨k+1,hi⟩ j).val = (ageOf i' j').val := by
        simp [ageOf, i', j']
      have lt : (ageOf (m:=m+1) ⟨k+1,hi⟩ j).val < ages m := hv ▸ (ageOf i' j').isLt
      rw [owner, dite_eq_left lt]
      have castAge : (⟨_,lt⟩ : Fin (ages m)) = ageOf i' j' := Fin.ext hv
      rw [castAge, ih i' j']
      rfl

theorem ageOf_covers (m : Nat) (t : Fin (ages m)) :
    ∃ j : Fin (m-(owner m t).val), ageOf (owner m t) j = t := by
  induction m with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    by_cases h : t.val < ages m
    · let u : Fin (ages m) := ⟨t.val,h⟩
      obtain ⟨j,hj⟩ := ih u
      rw [owner, dite_eq_left h]
      let j' : Fin (m+1-(owner m u).succ.val) := ⟨j.val, by simp⟩
      refine ⟨j', Fin.ext ?_⟩
      have ht := congrArg Fin.val hj
      simpa [ageOf, u, j'] using ht
    · rw [owner, dite_eq_right h]
      have ht := t.isLt
      simp only [ages] at ht
      refine ⟨⟨t.val-ages m, by simp; omega⟩, Fin.ext ?_⟩
      simp [ageOf]
      omega

def graph (m : Nat) : EdgePanel (rows m) (ages m) where
  first t := centerRow (owner m t)
  second t := leafRow t
  distinct _ := center_ne_leaf _ _

theorem no_isolates (m : Nat) (r : Fin (rows m)) : (graph m).incident r := by
  by_cases h : r.val < m
  · let i : Fin m := ⟨r.val,h⟩
    let j : Fin (m-i.val) := ⟨0, by have := i.isLt; omega⟩
    refine ⟨ageOf i j, Or.inl ?_⟩
    change r = centerRow (owner m (ageOf i j))
    rw [owner_ageOf]
    rfl
  · have ub := r.isLt
    unfold rows at ub
    let t : Fin (ages m) := ⟨r.val-m, by omega⟩
    refine ⟨t, Or.inr (Fin.ext ?_)⟩
    change r.val = m + (r.val-m)
    omega

/-- Every as-yet unaudited neighbor of center i is one of its m-i leaves. -/
def neighbors {m : Nat} (i : Fin m) : List (Fin (rows m)) :=
  (List.finRange (m-i.val)).map (fun h => leafRow (ageOf i h))

theorem neighbors_length {m : Nat} (i : Fin m) :
    (neighbors i).length = m-i.val := by simp [neighbors]

theorem neighbor_mem {m : Nat} (t : Fin (ages m)) :
    leafRow t ∈ neighbors (owner m t) := by
  obtain ⟨j, hj⟩ := ageOf_covers m t
  exact List.mem_map.mpr ⟨j, List.mem_finRange _, congrArg leafRow hj⟩

theorem neighbor_budget {m : Nat} (i : Fin m) :
    i.val + 1 + (neighbors i).length = m+1 := by
  rw [neighbors_length]
  have := i.isLt
  omega

theorem centers_cover {m : Nat} (t : Fin (ages m)) :
    ∃ i : Fin m, centerRow i = (graph m).first t ∨ centerRow i = (graph m).second t :=
  ⟨owner m t, Or.inl rfl⟩

theorem local_cover {m : Nat} (i : Fin m) (t : Fin (ages m)) :
    (centerRow i = (graph m).first t → (graph m).second t ∈ neighbors i) ∧
    (centerRow i = (graph m).second t → (graph m).first t ∈ neighbors i) := by
  constructor
  · intro e
    rw [center_inj e]
    exact neighbor_mem t
  · intro e
    exact False.elim (center_ne_leaf i t e)

theorem neighbors_nodup {m : Nat} (i : Fin m) : (neighbors i).Nodup := by
  apply List.Pairwise.map (R := fun a b => a ≠ b)
  · intro a b hab eq
    exact hab (ageOf_inj (leaf_inj eq))
  · exact List.nodup_finRange _

theorem neighbor_iff {m : Nat} (i : Fin m) (r : Fin (rows m)) :
    r ∈ neighbors i ↔ ∃ t, (graph m).first t = centerRow i ∧ (graph m).second t = r := by
  constructor
  · intro h
    obtain ⟨j,_,eq⟩ := List.mem_map.mp h
    exact ⟨ageOf i j, congrArg centerRow (owner_ageOf i j), eq⟩
  · rintro ⟨t,ec,er⟩
    rw [← er]
    exact (local_cover i t).1 ec.symm

theorem rows_formula (m : Nat) : rows m = m*(m+3)/2 := by
  have h := age_count m
  change m + ages m = (m*((m+1)+2))/2
  rw [Nat.mul_add, Nat.mul_two]
  omega

#print axioms rows_cap
#print axioms row_count
#print axioms age_count
#print axioms ages_mono
#print axioms center_inj
#print axioms leaf_inj
#print axioms center_ne_leaf
#print axioms ageOf_inj
#print axioms owner_ageOf
#print axioms ageOf_covers
#print axioms no_isolates
#print axioms neighbors_length
#print axioms neighbor_mem
#print axioms neighbor_budget
#print axioms centers_cover
#print axioms local_cover
#print axioms neighbors_nodup
#print axioms neighbor_iff
#print axioms rows_formula

end M8Stair
