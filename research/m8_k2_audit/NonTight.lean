import GraphEnvelope

/-! Radius-two audit envelope without a one-vote tight column. -/
namespace M8NonTight

open M8Lifetime M8Design M8Adaptive M8GraphEnvelope

def Loose (y : Trace S T) (q : Nat) : Prop :=
  (∀ j : Fin T, j.val < lifetime y q → q < total y j) ∧
  (∀ j : Fin T, j.val = lifetime y q → total y j + 1 < q)

def alters (x y : Trace S T) : List (Fin S) :=
  (List.finRange S).filter (mismatch x y)

theorem mem_alters (x y : Trace S T) (r : Fin S) :
    r ∈ alters x y ↔ x r ≠ y r := by
  simp [alters, mismatch, funext_iff]

theorem length_alters (x y : Trace S T) :
    (alters x y).length = M8Audit.rowDist x y := by
  rw [distance_count]
  simp [alters, countRows, List.countP_eq_length_filter]

theorem singleton_invisible (y x : Trace S T) (q : Nat) (loose : Loose y q)
    (r : Fin S) (off : ∀ v, v ≠ r → x v = y v) : lifetime x q = lifetime y q := by
  have fit : Fits y x (onlyRow r) := by
    intro v outside j
    exact congrFun (off v (by simpa [onlyRow] using outside)) j
  apply lifetime_unique (lifetime_spec x q)
  refine ⟨(lifetime_spec y q).1, ?_, ?_⟩
  · intro j hj
    have hg := loose.1 j hj
    have cnt := single_row_count fit j
    split at cnt <;> split at cnt <;> omega
  · intro j hj
    have hg := loose.2 j hj
    have cnt := single_row_count fit j
    split at cnt <;> split at cnt <;> omega

/-- A horizon change consumes both discrepancies. -/
theorem active_pair (y x : Trace S T) (q : Nat) (loose : Loose y q)
    (valid : M8Audit.rowDist x y ≤ 2) (changed : lifetime x q ≠ lifetime y q) :
    ∃ i j, i ≠ j ∧ alters x y = [i,j] := by
  have nd : (alters x y).Nodup := List.Pairwise.filter _ (List.nodup_finRange S)
  rw [← length_alters] at valid
  cases he : alters x y with
  | nil =>
    have eq : x = y := by
      funext v
      apply Classical.byContradiction
      intro hv
      have inc := (mem_alters x y v).mpr hv
      simp [he] at inc
    exact False.elim (changed (eq ▸ rfl))
  | cons i tail =>
    cases tail with
    | nil =>
      apply False.elim (changed (singleton_invisible y x q loose i ?_))
      intro v hv
      apply Classical.byContradiction
      intro ne
      have inc := (mem_alters x y v).mpr ne
      simp [he, hv] at inc
    | cons j tail =>
      have nil : tail = [] := by
        rw [he] at valid
        simpa using valid
      subst tail
      simp [he] at nd
      exact ⟨i,j,nd,rfl⟩

/-- Two panels with this same mismatching pair agree globally once both rows
are audited. Further differences would require at least three lineages. -/
theorem locked_pair (x z y : Trace S T) (i j : Fin S) (hne : i ≠ j)
    (hpair : alters x y = [i,j]) (valid : M8Audit.rowDist z y ≤ 2)
    (atI : x i = z i) (atJ : x j = z j) : z = x := by
  have hi : i ∈ alters z y := (mem_alters z y i).mpr
    (atI ▸ (mem_alters x y i).mp (by simp [hpair]))
  have hj : j ∈ alters z y := (mem_alters z y j).mpr
    (atJ ▸ (mem_alters x y j).mp (by simp [hpair]))
  funext v
  by_cases ei : v = i
  · exact ei ▸ atI.symm
  by_cases ej : v = j
  · exact ej ▸ atJ.symm
  have xeq : x v = y v := by
    apply Classical.byContradiction
    intro ne
    have inc := (mem_alters x y v).mpr ne
    simp [hpair, ei, ej] at inc
  rw [xeq]
  apply Classical.byContradiction
  intro ne
  have hv := (mem_alters z y v).mpr ne
  have nod : [v,i,j].Nodup := by simp [ei,ej,hne]
  have sub : [v,i,j] ⊆ alters z y := by simpa using And.intro hv ⟨hi,hj⟩
  have count := nod.length_le_of_subset sub
  rw [length_alters] at count
  simp only [List.length_cons, List.length_nil] at count
  omega

def adverse (y : Trace S T) (q : Nat) (j : Fin T) : Bool :=
  decide (lifetime y q ≤ j.val)

/-- Both discrepant rows receive the same trajectory. It can only worsen the
earlier critical column or improve the proxy's first failed column. -/
theorem adverse_moves (y x : Trace S T) (q : Nat) (i j : Fin S)
    (hpair : alters x y = [i,j]) (changed : lifetime x q ≠ lifetime y q) :
    let a := adverse y q
    lifetime (dropRow (dropRow y i a) j a) q ≠ lifetime y q := by
  let w := dropRow (dropRow y i (adverse y q)) j (adverse y q)
  have off (r : Fin S) (ri : r ≠ i) (rj : r ≠ j) : x r = y r := by
    apply Classical.byContradiction
    intro ne
    have inc := (mem_alters x y r).mpr ne
    simp [hpair, ri, rj] at inc
  dsimp only
  intro he
  change lifetime w q = lifetime y q at he
  have sb := lifetime_spec x q
  have wb := lifetime_spec w q
  by_cases lt : lifetime x q < lifetime y q
  · let t : Fin T := ⟨lifetime x q, by have := (lifetime_spec y q).1; omega⟩
    have tg : t.val < lifetime y q := lt
    have isFalse : adverse y q t = false := by simp [adverse, Nat.not_le_of_gt tg]
    have bound : total w t ≤ total x t := by
      apply List.countP_mono_left
      intro r _ hv
      by_cases ri : r = i <;> by_cases rj : r = j <;>
        simp_all [w, dropRow]
    have below := sb.2.2 t rfl
    have above := wb.2.1 t (he ▸ tg)
    omega
  · let t : Fin T := ⟨lifetime y q, by have := sb.1; omega⟩
    have isTrue : adverse y q t = true := by simp [t, adverse]
    have bound : total x t ≤ total w t := by
      apply List.countP_mono_left
      intro r _ hv
      by_cases ri : r = i <;> by_cases rj : r = j <;>
        simp_all [w, dropRow]
    have below := wb.2.2 t he.symm
    have before := sb.2.1 t (by dsimp [t]; omega)
    omega

theorem loose_static_cover (y : Trace S T) (q : Nat) (loose : Loose y q)
    (p : AdaptivePolicy S T d) (hp : Correct p (fun x => M8Audit.rowDist x y ≤ 2) q) :
    let c := cover p y (adverse y q)
    HasDecoder (fun x => M8Audit.rowDist x y ≤ 2) q (fun r => decide (r ∈ c)) := by
  let a := adverse y q
  let c := cover p y a
  have lock (x z : Trace S T) (vx : M8Audit.rowDist x y ≤ 2) (vz : M8Audit.rowDist z y ≤ 2)
      (hx : lifetime x q ≠ lifetime y q) (agree : ∀ r ∈ c, x r = z r) : z = x := by
    obtain ⟨i,j,ne,eq⟩ := active_pair y x q loose vx hx
    have one (r : Fin S) : run p (dropRow y r a) = lifetime y q := by
      rw [hp _ (one_drop_valid y r a)]
      exact singleton_invisible y _ q loose r (fun v hv => by simp [dropRow, hv])
    have two : run p (dropRow (dropRow y i a) j a) ≠ lifetime y q := by
      rw [hp _ (two_drop_valid y i j a)]
      exact adverse_moves y x q i j eq hx
    have inc := edge_in_cover p y i j a ne (by rw [one]; exact Ne.symm two) (by rw [one]; exact Ne.symm two)
    exact locked_pair x z y i j ne eq vz (agree i inc.1) (agree j inc.2)
  apply (decoder_iff _ _ _).mpr
  intro x z vx vz ag
  have agree (r) (hr : r ∈ c) : x r = z r := funext (ag r (by simpa using hr))
  by_cases hx : lifetime x q = lifetime y q
  · by_cases hz : lifetime z q = lifetime y q
    · exact hx.trans hz.symm
    · exact (congrArg (fun w => lifetime w q) (lock z x vz vx hz (fun r hr => (agree r hr).symm)))
  · exact (congrArg (fun w => lifetime w q) (lock x z vx vz hx agree)).symm

#print axioms mem_alters
#print axioms length_alters
#print axioms singleton_invisible
#print axioms active_pair
#print axioms locked_pair
#print axioms adverse_moves
#print axioms loose_static_cover
end M8NonTight
