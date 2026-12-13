import Weighted
namespace Sealed.Rate
open Finset
open scoped Classical
noncomputable section
variable {I U Ω R : Type} [Fintype I] [DecidableEq I] [Fintype U] [Fintype Ω]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {δ : R} {E : Draw I U Ω} {D : Decoder I U} {μ : Law Ω R}

theorem all_mass (val : U → Bool) (bk : U → I → Slot) :
    (∑ x : World I, ∑ u, flag ℕ (inside (val u) (bk u) x))≤
      Fintype.card U*2^Fintype.card I := by
  rw [sum_comm]
  exact le_trans (sum_le_sum fun u _ => box_mass (val u) (bk u)) (by simp)

theorem finite_lower (h : marginal μ E D δ) (a : I) (L : ℕ) (nonneg : 0≤δ)
    (cut : δ*↑(Fintype.card I+L-1)<(2:R)) :
    L*(2*2^Fintype.card I) ≤ Fintype.card U*(Fintype.card I+L) := by
  have total := sum_le_sum (s:=univ)
    (fun x _ => local_incidence h a x L nonneg cut)
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,world_card] at total
  have upper := Nat.add_le_add
    (Nat.mul_le_mul_left L (all_mass (sign D a) (pick D)))
    (layer_mass (sign D a) (pick D))
  apply Nat.le_of_mul_le_mul_right (c:=2^Fintype.card I) _ (by exact Nat.pow_pos (by decide))
  calc
    _ = 2*2^Fintype.card I*2^Fintype.card I*L := by ring
    _ ≤ _ := total.trans upper
    _ = _ := by ring

omit [DecidableEq I] in
theorem incidence [Nonempty I] {W : ℕ} (h : feasible I δ W) (L : ℕ)
    (nonneg : 0≤δ) (cut : δ*↑(Fintype.card I+L-1)<(2:R)) :
    L*(2*2^Fintype.card I) ≤ W*(Fintype.card I+L) := by
  classical
  obtain ⟨V,fin,c,T,f,law,e,d,g⟩ := h
  exact (finite_lower g (Classical.choice ‹Nonempty I›) L nonneg cut).trans
    (Nat.mul_le_mul_right _ c)

/-- Defined by actual marked coordinate sets, not an entropy approximation. -/
abbrev patterns (I : Type) [Fintype I] (k : ℕ) :=
  {A : Finset I // A.card≤k}

omit [DecidableEq I] in
theorem sphere_lower (h : marginal μ E D δ) (a : I) (k : ℕ)
    (cut : δ*Fintype.card I<(k:R)+1) :
    2*2^Fintype.card I ≤ Fintype.card U * Fintype.card (patterns I k) := by
  let val : U × patterns I k → Bool := fun u => sign D a u.1
  let bk : U × patterns I k → I → Slot := fun u => reverseOn (pick D u.1) u.2.val
  have cover : covers (unrestricted I) val bk := by
    intro θ x _
    let y : World I := (θ,x)
    obtain ⟨w,near⟩ := radius h y k cut
    let u := message (E w) y
    let z : U × patterns I k := (u,⟨missed (pick D u) y,near⟩)
    have yes : inside (val z) (bk z) y :=
      (flip_box _).mpr ⟨knows_sign (h.1 w) y a,rfl⟩
    exact ⟨z,yes⟩
  have low := projection_bound (id : I → I)
    (show freeOn (unrestricted I) id from fun y => ⟨y,trivial,fun _ => rfl⟩) val bk cover
  simpa only [Fintype.card_prod] using low

#print axioms all_mass
#print axioms finite_lower
#print axioms incidence
#print axioms sphere_lower
end
end Sealed.Rate
