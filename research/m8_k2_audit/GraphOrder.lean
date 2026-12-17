import GraphEnvelope

/-! Sufficient adaptive depth for an ordered vertex cover. A non-proxy
full-row reply spends one discrepancy. Every possible first failure must
then involve that row and an as-yet-uncovered neighbor. -/
namespace M8GraphOrder

open M8Lifetime M8Adaptive M8Design M8GraphEnvelope

theorem no_third {x y : Trace S T} (valid : M8Audit.rowDist x y ≤ 2)
    {a b r : Fin S} (ab : a ≠ b) (ra : r ≠ a) (rb : r ≠ b)
    (aDiff : x a ≠ y a) (bDiff : x b ≠ y b) : x r = y r := by
  classical
  apply Classical.byContradiction
  intro rDiff
  let bad := (List.finRange S).filter (mismatch x y)
  have mem (i : Fin S) : i ∈ bad ↔ x i ≠ y i := by
    simp [bad, mismatch, funext_iff]
  have distinct : [r,a,b].Nodup := by simp [ra,rb,ab]
  have sub : [r,a,b] ⊆ bad := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact (mem _).mpr rDiff
    · exact (mem _).mpr aDiff
    · exact (mem _).mpr bDiff
  have bound := distinct.length_le_of_subset sub
  have lengthBound : bad.length ≤ 2 := by
    simpa [bad, distance_count, countRows, List.countP_eq_length_filter] using valid
  simp at bound
  omega

theorem no_votes {x : Trace S T} {t : Fin T} :
    total x t = 0 ↔ ∀ i, x i t = false := by
  simp [total, countRows, List.countP_eq_zero]

theorem ends_changed (g : EdgePanel S T) {x : Trace S T} {t : Fin T}
    (a : x (g.first t) t = false) (b : x (g.second t) t = false) :
    x (g.first t) ≠ g.proxy (g.first t) ∧ x (g.second t) ≠ g.proxy (g.second t) := by
  constructor
  · intro eq; simp [eq, EdgePanel.proxy] at a
  · intro eq; simp [eq, EdgePanel.proxy] at b

theorem zero_iff_ends (g : EdgePanel S T) {x : Trace S T}
    (valid : M8Audit.rowDist x g.proxy ≤ 2) (t : Fin T) :
    total x t = 0 ↔ x (g.first t) t = false ∧ x (g.second t) t = false := by
  rw [no_votes]
  constructor
  · exact fun h => ⟨h _, h _⟩
  · rintro ⟨a,b⟩ r
    by_cases ra : r = g.first t
    · simpa only [ra] using a
    by_cases rb : r = g.second t
    · simpa only [rb] using b
    have diff := ends_changed g a b
    have eq := no_third valid (g.distinct t) ra rb diff.1 diff.2
    simp [eq, EdgePanel.proxy, ra, rb]

def prefixOK (g : EdgePanel S T) (c : Fin m → Fin S) (s : Nat) (x : Trace S T) : Prop :=
  M8Audit.rowDist x g.proxy ≤ 2 ∧ ∀ j : Fin m, j.val < s → x (c j) = g.proxy (c j)

/-- Under a common non-proxy answer at the scheduled vertex, the neighbors
of uncovered incident edges suffice to decide whether each column fails. -/
theorem side_decoder (g : EdgePanel S T) {c : Fin m → Fin S} (j : Fin m)
    (neighbors : List (Fin S))
    (near : ∀ t, (∀ l : Fin m, l.val < j.val → c l ≠ g.first t ∧ c l ≠ g.second t) →
      (c j = g.first t → g.second t ∈ neighbors) ∧
      (c j = g.second t → g.first t ∈ neighbors))
    {a : Fin T → Bool} (changed : a ≠ g.proxy (c j)) :
    HasDecoder (fun x => prefixOK g c j.val x ∧ x (c j) = a) 1
      (fun r => decide (r ∈ neighbors)) := by
  apply (decoder_iff ..).mpr
  intro x z hx hz agree
  have transfer (u v : Trace S T)
      (hu : prefixOK g c j.val u ∧ u (c j) = a)
      (hv : prefixOK g c j.val v ∧ v (c j) = a)
      (matchBits : ∀ r ∈ neighbors, ∀ t, u r t = v r t)
      (t : Fin T) (empty : total u t = 0) : total v t = 0 := by
    obtain ⟨aa,bb⟩ := (zero_iff_ends g hu.1.1 t).mp empty
    have ends := ends_changed g aa bb
    have openEnds (l : Fin m) (lt : l.val < j.val) : c l ≠ g.first t ∧ c l ≠ g.second t := by
      have eq := hu.1.2 l lt
      exact ⟨fun e => ends.1 (e ▸ eq), fun e => ends.2 (e ▸ eq)⟩
    have atQuery : u (c j) = v (c j) := hu.2.trans hv.2.symm
    have localRows := near t openEnds
    apply (zero_iff_ends g hv.1.1 t).mpr
    by_cases left : c j = g.first t
    · rw [left] at atQuery
      exact ⟨(congrFun atQuery t).symm.trans aa,
        (matchBits _ (localRows.1 left) t).symm.trans bb⟩
    · have right : c j = g.second t := by
        apply Classical.byContradiction
        intro missing
        have eq := no_third hu.1.1 (g.distinct t) left missing ends.1 ends.2
        exact changed (hu.2.symm.trans eq)
      rw [right] at atQuery
      exact ⟨(matchBits _ (localRows.2 right) t).symm.trans aa,
        (congrFun atQuery t).symm.trans bb⟩
  have edgeEq (t : Fin T) : total x t = 0 ↔ total z t = 0 :=
    ⟨transfer x z hx hz (fun r hr => agree r (by simpa using hr)) t,
     transfer z x hz hx (fun r hr u => (agree r (by simpa using hr) u).symm) t⟩
  have ⟨bound, before, atAge⟩ := lifetime_spec x 1
  apply lifetime_unique (x := z) (q := 1) _ (lifetime_spec z 1)
  refine ⟨bound, ?_, ?_⟩
  · intro t ht
    have h := before t ht
    have ne : total z t ≠ 0 := fun zero => (show total x t ≠ 0 by omega) ((edgeEq t).mpr zero)
    omega
  · intro t ht
    have h := atAge t ht
    have zero := (edgeEq t).mp (show total x t = 0 by omega)
    omega

theorem bellman_pad {S T} (V : Trace S T → Prop) (q : Nat) {lo hi : Nat}
    (h : Bellman q V lo) (le : lo ≤ hi) : Bellman q V hi := by
  have step (n : Nat) (U : Trace S T → Prop) : Bellman q U n → Bellman q U (n+1) := by
    induction n generalizing U with
    | zero => exact Or.inl
    | succ n ih =>
      rintro (stop | ⟨i, next⟩)
      · exact Or.inl stop
      · exact Or.inr ⟨i, fun a => ih _ (next a)⟩
  induction le with
  | refl => exact h
  | step _ ih => exact step _ V ih

theorem ordered_graph_upper (g : EdgePanel S T) (m d : Nat) (c : Fin m → Fin S)
    (neighbors : Fin m → List (Fin S)) (cleanBudget : m ≤ d)
    (cap : ∀ j : Fin m, j.val + 1 + (neighbors j).length ≤ d)
    (covers : ∀ t, ∃ j, c j = g.first t ∨ c j = g.second t)
    (localCover : ∀ j t, (∀ l : Fin m, l.val < j.val → c l ≠ g.first t ∧ c l ≠ g.second t) →
      (c j = g.first t → g.second t ∈ neighbors j) ∧
      (c j = g.second t → g.first t ∈ neighbors j)) :
    ∃ p : AdaptivePolicy S T d, Correct p (fun x => M8Audit.rowDist x g.proxy ≤ 2) 1 := by
  have allCovered : ∀ x, prefixOK g c m x → T = lifetime x 1 := by
    intro x hx
    apply lifetime_unique (x := x) (q := 1) _ (lifetime_spec x 1)
    refine ⟨Nat.le_refl _, ?_, fun t h => by omega⟩
    intro t _
    obtain ⟨j, e⟩ := covers t
    have eq := hx.2 j j.isLt
    have yes : x (c j) t = true := by
      rw [eq]; simpa [EdgePanel.proxy] using e
    have ne : total x t ≠ 0 := by
      intro empty
      have no := no_votes.mp empty (c j)
      simp [yes] at no
    omega
  have build (fuel s : Nat) (room : s+fuel = d) (atMost : s ≤ m) :
      Bellman 1 (prefixOK g c s) fuel := by
    induction fuel generalizing s with
    | zero =>
      have eq : s = m := by omega
      subst s; exact ⟨T, allCovered⟩
    | succ fuel ih =>
      by_cases done : s = m
      · subst s; exact Or.inl ⟨T, allCovered⟩
      · let j : Fin m := ⟨s, by omega⟩
        refine Or.inr ⟨c j, fun a => ?_⟩
        by_cases eq : a = g.proxy (c j)
        · subst a
          have same : (fun x => prefixOK g c s x ∧ x (c j) = g.proxy (c j)) =
              prefixOK g c (s+1) := by
            funext x; apply propext
            constructor
            · rintro ⟨⟨hx,prev⟩, cur⟩
              refine ⟨hx, fun l bound => ?_⟩
              by_cases e : l.val = s
              · exact (show l = j from Fin.ext e) ▸ cur
              · exact prev l (by omega)
            · intro hx
              exact ⟨⟨hx.1, fun l h => hx.2 l (by omega)⟩, hx.2 j (by simp [j])⟩
          rw [same]; exact ih (s+1) (by omega) (by omega)
        · have E := static_policy _ _ _ (side_decoder g j (neighbors j) (localCover j) eq)
          have side := (minimax_iff ..).mp E
          have budget := cap j
          have val : j.val = s := rfl
          exact bellman_pad _ _ side (by omega)
  have start := build d 0 (by omega) (Nat.zero_le m)
  have empty : prefixOK g c 0 = (fun x => M8Audit.rowDist x g.proxy ≤ 2) := by
    funext x; simp [prefixOK]
  rw [empty] at start
  exact (minimax_iff ..).mpr start

#print axioms no_third
#print axioms no_votes
#print axioms ends_changed
#print axioms zero_iff_ends
#print axioms side_decoder
#print axioms bellman_pad
#print axioms ordered_graph_upper

end M8GraphOrder
