import Rigid

namespace TapeCube.LastCut
open Finset

variable {M : Type} {C : ℕ → Finset M} {L : ℕ}

def overlap (C : ℕ → Finset M) (i j : ℕ) :=
  ∃ z, z ∈ C i ∧ z ∈ C j

theorem advance
    (move : ∀ i j, i < j → j < L → overlap C i j → C (i+1) = C (j+1))
    (nonempty : ∀ j, j ≤ L → (C j).Nonempty)
    {i j : ℕ} (ij : i < j) (share : overlap C i j)
    (d : ℕ) (hd : 1 ≤ d) (ok : j+d ≤ L) : C (i+d) = C (j+d) := by
  induction d,hd using Nat.le_induction with
  | base => exact move i j ij (by omega) share
  | succ n _ ih =>
    have atn := ih (by omega)
    obtain ⟨x,hx⟩ := nonempty (j+n) (by omega)
    have ali : overlap C (i+n) (j+n) := ⟨x,atn.symm ▸ hx,hx⟩
    exact move (i+n) (j+n) (by omega : i+n < j+n) (by omega) ali

/-- Binary equality case after dropping the singleton-multiplicity prefix.
    Every name in this suffix must occur exactly twice. -/
theorem eliminate
    (first : (C 0).card = 2)
    (later : ∀ i, 0 < i → i ≤ L → (C i).card = 4)
    (paired : ∀ i, i ≤ L → ∀ z ∈ C i, ∃ j, j ≤ L ∧ j ≠ i ∧ z ∈ C j)
    (unique : ∀ z i j k, i ≤ L → j ≤ L → k ≤ L →
      z ∈ C i → z ∈ C j → z ∈ C k → i ≠ j → i ≠ k → j = k)
    (move : ∀ i j, i < j → j < L → overlap C i j → C (i+1) = C (j+1)) :
    False := by
  classical
  have live (i) (h : i ≤ L) : (C i).Nonempty := by
    apply card_pos.mp
    by_cases e : i=0
    · rw [e,first]; decide
    · rw [later i (by omega) h]; decide
  obtain ⟨x,hx⟩ := live 0 (by omega)
  obtain ⟨u,hu,un,xu⟩ := paired 0 (by omega) x hx
  have step : overlap C 0 u := ⟨x,hx,xu⟩
  have not_sub : ¬ C u ⊆ C 0 := by
    intro sub
    have := card_le_card sub
    rw [first,later u (by omega) hu] at this
    omega
  obtain ⟨y,hy,ny⟩ := not_subset.mp not_sub
  obtain ⟨v,hv,vu,yv⟩ := paired u hu y hy
  have vn : v ≠ 0 := fun h => ny (h ▸ yv)
  have lock (i j : ℕ) (ij : i<j) (jl : j<L) (o : overlap C i j) :
      C (L-(j-i)) = C L := by
    have t := advance move live ij o (L-j) (by omega) (by omega)
    rwa [show i+(L-j)=L-(j-i) by omega,show j+(L-j)=L by omega] at t
  rcases lt_or_eq_of_le hu with lt|eq
  · have l := lock 0 u (by omega) lt step
    rw [Nat.sub_zero] at l
    have distance (i j : ℕ) (ij : i<j) (jl : j≤L) (o : overlap C i j) : j-i=u := by
      have common : overlap C (L-(j-i)) L := by
        rcases lt_or_eq_of_le jl with a|a
        · obtain ⟨z,hz⟩ := live L le_rfl
          exact ⟨z,(lock i j ij a o).symm ▸ hz,hz⟩
        · rwa [show L-(j-i)=i by omega, ←a]
      obtain ⟨z,zz,zl⟩ := common
      have r := unique z L (L-(j-i)) (L-u) le_rfl (by omega) (by omega)
        zl zz (l.symm ▸ zl) (by omega) (by omega)
      omega
    have uv : u<v := by
      by_contra! no
      have a := distance v u (by omega) hu ⟨y,yv,hy⟩
      omega
    have d := distance u v uv hv ⟨y,hy,yv⟩
    have dup := advance move live (show 0<u by omega) step u (by omega) (by omega)
    rw [Nat.zero_add] at dup
    have xv : x ∈ C (u+u) := dup ▸ xu
    have h := unique x u 0 (u+u) hu (by omega) (by omega) xu hx xv un (by omega)
    omega
  · subst u
    have none (i j : ℕ) (ij : i<j) (jl : j<L) (o : overlap C i j) : False := by
      have l := lock i j ij jl o
      have h := unique x L 0 (L-(j-i)) le_rfl (by omega) (by omega)
        xu hx (l.symm ▸ xu) un (by omega)
      omega
    have sub : C v ⊆ C L := by
      intro z hz
      obtain ⟨w,hw,ne,zw⟩ := paired v hv z hz
      rcases lt_or_eq_of_le hw with a|a
      · rcases lt_or_gt_of_ne ne with h|h
        · exact False.elim (none w v h (by omega) ⟨z,zw,hz⟩)
        · exact False.elim (none v w h a ⟨z,hz,zw⟩)
      · exact a ▸ zw
    have e : C v = C L := eq_of_subset_of_card_le sub (by
      rw [later v (by omega) hv,later L (by omega) le_rfl])
    have h := unique x L 0 v le_rfl (by omega) hv xu hx (e.symm ▸ xu) un (by omega)
    omega

#print axioms advance
#print axioms eliminate
end TapeCube.LastCut
