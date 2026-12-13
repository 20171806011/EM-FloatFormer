import Clock

noncomputable section
open Finset
namespace Spectral

variable {I J M X A Y : Type} {k D : ℕ}
section
variable [Fintype I]

/-- A finite auxiliary signal is identifiable from the name at each absolute
    date. Distinct signals can then charge disjoint sets of marks. -/
theorem parallel_bound [Fintype J] [Fintype M] (hk : 0 < k)
    (C : J × Fin k → Counting I (ℕ × M) k D)
    (date : ∀ {s t m x}, (C s).atCut t m x → m.1 = s.2.val + (k+t))
    (sep : ∀ {s r t u m x y}, (C s).atCut t m x → (C r).atCut u m y → s.1 = r.1 ∧ t = u) :
    Fintype.card J * (k+1)^Fintype.card I * (k - Fintype.card I * D) ≤ 2 * Fintype.card M := by
  classical
  let P := (J × Fin k) × (I → Fin (k+1))
  let val := fun p : P => fun i => (p.2 i).val
  choose S hs hcard using fun p : P => hit_marks (C p.1) (val p)
    (fun i => Nat.le_of_lt_succ (p.2 i).isLt)
  have hd : (↑(univ : Finset P) : Set P).PairwiseDisjoint S := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro m hm hn
    obtain ⟨he,t,_,x,hx⟩ := hs p m hm
    obtain ⟨hf,u,_,y,hy⟩ := hs q m hn
    obtain ⟨hj,hu⟩ := sep hx hy
    have h₁ := date hx
    have h₂ := date hy
    have h : p.1 = q.1 := Prod.ext hj (Fin.ext (by omega))
    rw [h] at he
    exact hpq (Prod.ext h (funext fun i => Fin.ext (congrFun (he.symm.trans hf) i)))
  have incl : univ.biUnion S ⊆ Ico k (3*k) ×ˢ (univ : Finset M) := by
    intro m hm
    obtain ⟨p,_,h⟩ := mem_biUnion.mp hm
    obtain ⟨_,t,ht,x,hx⟩ := hs p m h
    have he := date hx
    exact mem_product.mpr ⟨mem_Ico.mpr (by omega),mem_univ _⟩
  have h0 := sum_le_sum (s := (univ : Finset P)) (fun p _ => hcard p)
  rw [← card_biUnion hd, sum_const, card_univ, nsmul_eq_mul] at h0
  have hh := h0.trans (card_le_card incl)
  have he : Fintype.card P = k * (Fintype.card J * (k+1)^Fintype.card I) := by
    simp [P,Nat.mul_assoc,Nat.mul_comm]
  rw [he, Nat.cast_id, card_product, Nat.card_Ico, card_univ, show 3*k-k = k*2 by omega,
    Nat.mul_assoc k 2, Nat.mul_assoc k] at hh
  exact Nat.le_of_mul_le_mul_left hh hk
end

variable [PseudoMetricSpace Y]

theorem simultaneous_lower [Fintype I] [Fintype M] [Fintype J]
    (E : Experiment X Y A) (F : X → Bits I → X) (x₀ : X)
    (P : J → Timed I M A) {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ j, ∀ s : Fin k, Succeeds F x₀ E.regret (started (P j) s.val) (E.lo*r^2))
    (sep : ∀ v w, List.length v = 2*k → 2*k < List.length w → List.length w ≤ 3*k →
      2*r < dist (E.target (advance F x₀ v)) (E.target (advance F x₀ w)))
    (spanCap : ∀ v w, List.length v = 2*k → List.length w = 2*k →
      dist (E.target (advance F x₀ v)) (E.target (advance F x₀ w)) ≤ 2*r →
      ∀ i, counts v i ≤ counts w i + D)
    (aux : ∀ {j l : J} {s q : Fin k} {t u m x y},
      Layer (started (P j) s.val) k t m x →
      Layer (started (P l) q.val) k u m y → j = l)
    (hk : 0 < k) :
    Fintype.card J * (k+1)^Fintype.card I * (k-Fintype.card I * D) ≤ 2 * Fintype.card M := by
  apply parallel_bound hk (fun s : J × Fin k =>
    countSystem E F x₀ (started (P s.1) s.2.val) hr (hs s.1 s.2) sep spanCap)
  · intro s t m x h
    change Layer _ _ _ _ _ at h
    obtain ⟨_,v,hv,he,_⟩ := h
    rw [←he,started_date,hv]
  · rintro ⟨j,s⟩ ⟨l,q⟩ t u m x y hx hy
    have h := aux (j:=j) (l:=l) (s:=s) (q:=q) hx hy
    subst l
    exact ⟨rfl,le_antisymm (clock_order E F x₀ (P j) hr (hs j) sep (s:=s) (q:=q) hx hy)
      (clock_order E F x₀ (P j) hr (hs j) sep (s:=q) (q:=s) hy hx)⟩

end Spectral

#print axioms Spectral.parallel_bound
#print axioms Spectral.simultaneous_lower
