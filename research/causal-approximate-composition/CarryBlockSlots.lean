import CarryFirstBlock

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n m r s : ℕ} [NeZero n] {x d : ℝ} {p : Law (Fin n)} {h : Fin m → Fin n}

def capitalSlot (r s g j y : ℕ) : Prop :=
  (j = 0 ∧ y ≤ r-s) ∨
  (0 < j ∧ j < g ∧ r-s + 2*j-1 ≤ y ∧ y ≤ r-s + 2*j) ∨
  (g ≤ j ∧ y = r+j-1)

theorem capital_disjoint {y j k g : ℕ} (a : 0 < g) (b : g ≤ s) (w : s ≤ r)
    (u : capitalSlot r s g j y) (v : capitalSlot r s g k y) : j = k := by
  unfold capitalSlot at *
  omega

theorem rank_last (u : Hits (geometricRow n) p fare 0 h) (i : Fin n)
    (top : i.val+1 = n) : ∃ j, h j = i := by
  have k : i = topI (uniform n) := (last_rank i).mpr top
  have a : cdf p i = 1 := by rw [k,cdf_top]
  have b : cdf (geometricRow n) i = 1 := by rw [k,cdf_top]
  rw [cdf_add] at b
  have v : before (geometricRow n) i < cdf p i := by linarith [geometric_pos i]
  obtain ⟨j,q,t⟩ := must_hit u i i v
  exact ⟨j,le_antisymm t q⟩

theorem capital_witness {y f : ℝ} (e : n = r+m) (a : 0 < m) (b : 0 < s) (z : s ≤ r)
    (l : 0 ≤ x) (u : Hits (geometricRow n) p fare 0 h)
    (w : ∀ i, (1/3+x)*cdf (geometricRow n) i-(2/3+x)*cdf p i ≤ d)
    (first : d < frontPrice n x (r-s+1))
    (v : 0 ≤ y) (t : ∀ i, (1/3+y)*cdf (geometricRow n) i-(2/3+y)*cdf p i ≤ f)
    (last : m ≤ s ∨ f < omitPrice n y (r+s-1)) (k : Fin (m+1)) :
    ∃ j, capitalSlot r s (min s m) k.val (h j).val := by
  have need {x d : ℝ} (l' : 0 ≤ x) (w' : ∀ i, (1/3+x)*cdf (geometricRow n) i-(2/3+x)*cdf p i ≤ d) (i j : Fin n)
      (v : d < (1/3+x)*cdf (geometricRow n) i-(2/3+x)*before (geometricRow n) j) :
      ∃ t, j ≤ h t ∧ h t ≤ i := by
    apply must_hit u
    by_contra! bad
    have c := mul_le_mul_of_nonneg_left bad (show 0 ≤ 2/3+x by linarith)
    linarith only [c,w' i,v]
  by_cases k₀ : k.val = 0
  · let i : Fin n := ⟨r-s,by omega⟩
    have y : d < (1/3+x)*cdf (geometricRow n) i := first.trans_eq (front_total i)
    have j : 0 < cdf p i := by
      by_contra! t
      have q := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2/3+x by linarith) t
      linarith only [w i,q,y]
    obtain ⟨t,f,_⟩ := u i j
    exact ⟨t,Or.inl ⟨k₀,Nat.le_of_succ_le_succ (fare_rank.mp f)⟩⟩
  rcases lt_or_ge k.val (min s m) with j|j
  · let i : Fin n := ⟨r-s + 2*k.val,by omega⟩
    let t : Fin n := ⟨r-s + 2*k.val-1,by omega⟩
    have y : d < frontPrice n x i.val := first.trans_le (front_mono n l (by unfold i;dsimp;omega))
    obtain ⟨q,c,d'⟩ := need l w i t (y.trans_le (front_double l i t (by unfold t i;dsimp;omega)))
    exact ⟨q,Or.inr (Or.inl ⟨by omega,j,c,d'⟩)⟩
  let i : Fin n := ⟨r+k.val-1,by omega⟩
  have v : ∃ t, h t = i := by
    by_cases g : k.val = m
    · exact rank_last u i (by unfold i;dsimp;omega)
    have c : s ≤ k.val := by omega
    have α : f < omitPrice n y i.val :=
      (last.resolve_left (by omega)).trans_le (omit_mono n v (by unfold i;dsimp;omega))
    obtain ⟨t,d',p'⟩ := need v t i i (α.trans_eq (missing_charge y i).symm)
    exact ⟨t,le_antisymm p' d'⟩
  obtain ⟨t,f⟩ := v
  exact ⟨t,Or.inr (Or.inr ⟨j,congrArg Fin.val f⟩)⟩

end Carry

#print axioms Carry.capital_disjoint
#print axioms Carry.rank_last
#print axioms Carry.capital_witness
