import NonTight
import Backbone

/-! In a loose panel the proxy and every single-row overwrite have the same
horizon. A pair is an edge precisely when one canonical adverse answer at
both endpoints can change that horizon. -/
namespace M8Interaction

open M8Lifetime M8Design M8Adaptive M8GraphEnvelope M8NonTight M8Backbone

def pairPanel (y : Trace S T) (q : Nat) (i j : Fin S) : Trace S T :=
  dropRow (dropRow y i (adverse y q)) j (adverse y q)

def Edge (y : Trace S T) (q : Nat) (i j : Fin S) : Prop :=
  i ≠ j ∧ lifetime (pairPanel y q i j) q ≠ lifetime y q

instance (y : Trace S T) (q : Nat) (i j : Fin S) : Decidable (Edge y q i j) := by
  unfold Edge
  infer_instance

theorem edge_symmetric (y : Trace S T) (q : Nat) (i j : Fin S) :
    Edge y q i j ↔ Edge y q j i := by
  have eq : pairPanel y q i j = pairPanel y q j i := by
    funext r
    by_cases hi : r = i <;> by_cases hj : r = j <;> simp [pairPanel,dropRow,hi,hj]
  simp [Edge,eq,ne_comm]

theorem changed_on_edge (y x : Trace S T) (q : Nat) (loose : Loose y q)
    (valid : M8Audit.rowDist x y ≤ 2) (change : lifetime x q ≠ lifetime y q) :
    ∃ i j, alters x y = [i,j] ∧ Edge y q i j := by
  obtain ⟨i,j,ne,hpair⟩ := active_pair y x q loose valid change
  exact ⟨i,j,hpair,ne,adverse_moves y x q i j hpair change⟩

/-- A changed world supported on a specified pair witnesses that exact edge. -/
theorem pair_forces_edge (y x : Trace S T) (q : Nat) (loose : Loose y q) (i j : Fin S)
    (_distinct : i ≠ j) (outside : ∀ r, r ≠ i → r ≠ j → x r = y r)
    (changed : lifetime x q ≠ lifetime y q) : Edge y q i j := by
  have subset : alters x y ⊆ [i,j] := by
    intro r inc
    by_cases hi : r = i
    · simp [hi]
    by_cases hj : r = j
    · simp [hj]
    exact False.elim ((mem_alters x y r).mp inc (outside r hi hj))
  have nd : (alters x y).Nodup := List.Pairwise.filter _ (List.nodup_finRange S)
  have valid := nd.length_le_of_subset subset
  rw [length_alters] at valid
  obtain ⟨u,v,h,e⟩ := changed_on_edge y x q loose valid changed
  have hu : u = i ∨ u = j := by simpa using subset (a := u) (by simp [h])
  have hv : v = i ∨ v = j := by simpa using subset (a := v) (by simp [h])
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact False.elim (e.1 rfl)
  · exact e
  · exact (edge_symmetric ..).mp e
  · exact False.elim (e.1 rfl)

theorem clean_stop_iff_edge_cover (y : Trace S T) (q : Nat) (loose : Loose y q)
    (seen : List (Fin S)) :
    ValidOrder (fun x => M8Audit.rowDist x y ≤ 2) y q seen [] ↔
      ∀ i j, Edge y q i j → i ∈ seen ∨ j ∈ seen := by
  constructor
  · rintro ⟨h,stop⟩ i j edge
    apply Classical.byContradiction
    intro neither
    have base := stop y ⟨proxy_in_ball y _, fun _ _ => rfl⟩
    have other := stop (pairPanel y q i j) ⟨two_drop_valid _ _ _ _, ?_⟩
    · exact edge.2 (other.symm.trans base)
    · intro r hr
      have hi : r ≠ i := fun eq => neither (.inl (eq ▸ hr))
      have hj : r ≠ j := fun eq => neither (.inr (eq ▸ hr))
      simp [pairPanel,dropRow,hi,hj]
  · intro covers
    refine ⟨lifetime y q, fun x hx => ?_⟩
    apply Classical.byContradiction
    intro diff
    obtain ⟨i,j,eq,e⟩ := changed_on_edge y x q loose hx.1 (Ne.symm diff)
    rcases covers i j e with ci | cj
    · exact (mem_alters x y i).mp (by simp [eq]) (hx.2 i ci)
    · exact (mem_alters x y j).mp (by simp [eq]) (hx.2 j cj)

theorem static_iff_incident (y : Trace S T) (q : Nat) (loose : Loose y q) (A : Mask S) :
    HasDecoder (fun x => M8Audit.rowDist x y ≤ 2) q A ↔
      ∀ i j, Edge y q i j → A i = true ∧ A j = true := by
  constructor
  · intro h
    have every (i j : Fin S) (e : Edge y q i j) : A i = true := by
      let a := adverse y q
      have single : lifetime (dropRow y j a) q = lifetime y q :=
        singleton_invisible y _ q loose j (fun r hn => by simp [dropRow,hn])
      apply Classical.byContradiction
      intro missing
      have eq := (decoder_iff _ _ _).mp h (dropRow y j a) (pairPanel y q i j)
        (one_drop_valid y j a) (two_drop_valid y i j a) (by
          intro r hr t
          have hn : r ≠ i := fun eq => missing (eq ▸ hr)
          simp [pairPanel,dropRow,a,hn])
      exact e.2 (eq.symm.trans single)
    exact fun i j e => ⟨every i j e, every j i ((edge_symmetric ..).mp e)⟩
  · intro all
    apply (decoder_iff _ _ _).mpr
    intro x z vx vz ag
    have lock (w v : Trace S T) (hw : M8Audit.rowDist w y ≤ 2) (hv : M8Audit.rowDist v y ≤ 2)
        (diff : lifetime w q ≠ lifetime y q) (agree : M8Audit.agrees A w v) : v = w := by
      obtain ⟨i,j,hpair,e⟩ := changed_on_edge y w q loose hw diff
      obtain ⟨hi,hj⟩ := all i j e
      exact locked_pair w v y i j e.1 hpair hv (funext (agree i hi)) (funext (agree j hj))
    by_cases hx : lifetime x q = lifetime y q
    · by_cases hz : lifetime z q = lifetime y q
      · exact hx.trans hz.symm
      · rw [lock z x vz vx hz (fun i hi j => (ag i hi j).symm)]
    · rw [lock x z vx vz hx ag]

def incidentMask (y : Trace S T) (q : Nat) : Mask S := fun i =>
  (List.finRange S).any (fun j => decide (Edge y q i j))

theorem mem_incidentMask (y : Trace S T) (q : Nat) (i : Fin S) :
    incidentMask y q i = true ↔ ∃ j, Edge y q i j := by
  simp [incidentMask, List.any_eq_true]

theorem minimal_static (y : Trace S T) (q : Nat) (loose : Loose y q) :
    HasDecoder (fun x => M8Audit.rowDist x y ≤ 2) q (incidentMask y q) ∧
    ∀ A, HasDecoder (fun x => M8Audit.rowDist x y ≤ 2) q A →
       countRows (incidentMask y q) ≤ countRows A := by
  constructor
  · apply (static_iff_incident y q loose _).mpr
    intro i j edge
    exact ⟨(mem_incidentMask ..).mpr ⟨j,edge⟩,
      (mem_incidentMask ..).mpr ⟨i,(edge_symmetric ..).mp edge⟩⟩
  · intro A dec
    apply List.countP_mono_left
    intro i _ hi
    obtain ⟨j,edge⟩ := (mem_incidentMask ..).mp hi
    exact ((static_iff_incident y q loose A).mp dec i j edge).1

/-- Precompute the original column totals. Each critical column then adds
a clique on its one-voters (before H0) or zero-voters (at H0). -/
def ColumnEdge (y : Trace S T) (q : Nat) (i j : Fin S) : Prop :=
  i ≠ j ∧ ∃ t : Fin T,
    (t.val < lifetime y q ∧ total y t = q+1 ∧ y i t = true ∧ y j t = true) ∨
    (t.val = lifetime y q ∧ total y t + 2 = q ∧ y i t = false ∧ y j t = false)

theorem pair_column_count (y : Trace S T) (q : Nat) (i j : Fin S)
    (ne : i ≠ j) (t : Fin T) :
    total (pairPanel y q i j) t + (if y i t then 1 else 0) + (if y j t then 1 else 0) =
      total y t + 2*(if adverse y q t then 1 else 0) := by
  let a := adverse y q
  have fit (w : Trace S T) (r : Fin S) : Fits w (dropRow w r a) (onlyRow r) := by
    intro s hs l
    have sr : s ≠ r := by simpa [onlyRow] using hs
    simp [dropRow,sr]
  have first := single_row_count (fit y i) t
  have second := single_row_count (fit (dropRow y i a) j) t
  have f : dropRow y i a i t = a t := by simp [dropRow]
  have v : dropRow y i a j t = y j t := by simp [dropRow,Ne.symm ne]
  have s : dropRow (dropRow y i a) j a j t = a t := by simp [dropRow]
  rw [f] at first
  rw [v,s] at second
  change total (dropRow (dropRow y i a) j a) t + _ + _ = total y t + 2*(if a t then 1 else 0)
  omega

theorem edge_iff_column (y : Trace S T) (q : Nat) (loose : Loose y q) (i j : Fin S) :
    Edge y q i j ↔ ColumnEdge y q i j := by
  let w := pairPanel y q i j
  have spec := lifetime_spec w q
  constructor
  · rintro ⟨ne,changed⟩
    change lifetime w q ≠ lifetime y q at changed
    refine ⟨ne,?_⟩
    by_cases earlier : lifetime w q < lifetime y q
    · let t : Fin T := ⟨lifetime w q, by have := (lifetime_spec y q).1; omega⟩
      have lt : t.val < lifetime y q := earlier
      have bad := spec.2.2 t rfl
      have strong := loose.1 t lt
      have cnt := pair_column_count y q i j ne t
      change total w t + _ + _ = _ at cnt
      have a : adverse y q t = false := by simp [adverse,Nat.not_le_of_gt lt]
      refine ⟨t, .inl ⟨lt,?_⟩⟩
      cases bi : y i t <;> cases bj : y j t <;> simp [a,bi,bj] at cnt ⊢ <;> omega
    · let t : Fin T := ⟨lifetime y q, by have := spec.1; omega⟩
      have ok := spec.2.1 t (by dsimp [t]; omega)
      have weak := loose.2 t rfl
      have cnt := pair_column_count y q i j ne t
      change total w t + _ + _ = _ at cnt
      have a : adverse y q t = true := by simp [adverse,t]
      refine ⟨t,.inr ⟨rfl,?_⟩⟩
      cases bi : y i t <;> cases bj : y j t <;> simp [a,bi,bj] at cnt ⊢ <;> omega
  · rintro ⟨ne,t,edge⟩
    refine ⟨ne,?_⟩
    intro eq
    change lifetime w q = lifetime y q at eq
    have cnt := pair_column_count y q i j ne t
    change total w t + _ + _ = _ at cnt
    rcases edge with ⟨ht,c,bi,bj⟩ | ⟨ht,c,bi,bj⟩
    · have pass := spec.2.1 t (eq ▸ ht)
      simp [adverse,Nat.not_le_of_gt ht,bi,bj] at cnt
      omega
    · have fail := spec.2.2 t (ht.trans eq.symm)
      simp [adverse,ht,bi,bj] at cnt
      omega

#print axioms pair_column_count
#print axioms edge_iff_column
#print axioms edge_symmetric
#print axioms changed_on_edge
#print axioms pair_forces_edge
#print axioms clean_stop_iff_edge_cover
#print axioms static_iff_incident
#print axioms mem_incidentMask
#print axioms minimal_static
end M8Interaction
