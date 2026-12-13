import CarryBlockLower

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n m r s : ℕ} [NeZero n] {x : ℝ}

/-- In one-based indexing keep t+1,t+3,...,t+2s+1 and every later
rank, where t = r-s. Exactly m names are used. -/
def delayed (e : n = r+m) (z : s < min r m) (j : Fin m) : Fin n :=
  ⟨if j.val ≤ s then r-s+2*j.val else r+j.val,by split <;> omega⟩

def delayCap (e : n = r+m) (z : s < min r m) :=
  capacity (geometricRow n) fare 0 (delayed e z)

theorem delay_late (e : n = r+m) (z : s < min r m) (i : Fin n) (w : r+s ≤ i.val) :
    cdf (geometricRow n) i ≤ delayCap e z i := by
  let j : Fin m := ⟨i.val-r,by omega⟩
  have h : delayed e z j = i := by
    apply Fin.ext
    simp only [delayed,j]
    split <;> omega
  have k := cap_member (c := fare) (b := 0) (i := i) (h := delayed e z) (geometricRow n)
    j (by rw [h,add_zero])
  rw [h] at k
  exact k

theorem delay_middle (e : n = r+m) (z : s < min r m) (i : Fin n)
    (w : r-s ≤ i.val) (u : i.val < r+s) :
    before (geometricRow n) i ≤ delayCap e z i := by
  let j : Fin m := ⟨(i.val-(r-s))/2,by omega⟩
  have h : i.val-1 ≤ (delayed e z j).val ∧ (delayed e z j).val ≤ i.val := by
    simp only [delayed,j]
    split <;> omega
  let p : Fin n := ⟨i.val-1,by omega⟩
  have d : fare (delayed e z j) ≤ fare i + 0 := fare_rank.mpr (Nat.succ_le_succ h.2)
  rw [← prefix_previous _ p i (show i.val-1+1=i.val by omega)]
  exact (cdf_mono _ (show p ≤ delayed e z j from h.1)).trans (cap_member _ j d)

theorem delay_full (e : n = r+m) (z : s < min r m) :
    1 ≤ delayCap e z (topI (uniform n)) := by
  have k := (last_rank (topI (uniform n))).mp rfl
  unfold rank at k
  have h := delay_late e z (topI (uniform n)) (by omega)
  rw [cdf_top] at h
  exact h

theorem delay_ready (e : n = r+m) (z : s < min r m) :
    ∃ p, Hits (geometricRow n) p fare 0 (delayed e z) := by
  let t := topI (uniform n)
  refine ⟨pureLaw t,capacity_iff.mp (fun i => ?_)⟩
  by_cases g : 0 < cdf (pureLaw t) i
  · obtain ⟨j,u,p⟩ := (cdf_witness _ _).mp g
    have h : t = j := (pure_pos _ _).mp p
    have y : i = t := le_antisymm (le_topI _ _) (h.symm ▸ u)
    rw [y]
    exact (cdf_le _ _).trans (delay_full e z)
  exact (le_of_not_gt g).trans (capacity_nn _ _ _ _ _)

end Carry

#print axioms Carry.delay_late
#print axioms Carry.delay_middle
#print axioms Carry.delay_full
#print axioms Carry.delay_ready
