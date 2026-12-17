import Evidence
/- Discrete front for r live copies and b rotating writes. The
   exact order-statistic comparison is stated separately from the
   arithmetic recurrence (real-valued reasoning in the note). -/
namespace Revision
set_option maxHeartbeats 1900000

def waitRate (r b : Nat) := (r-1)/b

def tier (s t : Nat) := if t=0 then 0 else (t-1)/s

theorem positiveRate (r b : Nat) (hb : 0<b) (hr : b<r) : 0<waitRate r b := by
  unfold waitRate
  have h : 1 ≤ (r-1)/b := (Nat.le_div_iff_mul_le hb).mpr (by simp;omega)
  omega

theorem tier_zero (s t : Nat) (ht : t≤s) : tier s t=0 := by
  by_cases h : t=0
  · simp [tier,h]
  · simp only [tier,h,ite_false]
    exact Nat.div_eq_of_lt (by omega)

theorem tier_succ (s t : Nat) (hs : 0<s) (ht : 0<t) :
    tier s (t+s)=tier s t+1 := by
  simp only [tier,show t+s≠0 by omega,show t≠0 by omega,ite_false]
  rw [show t+s-1=(t-1)+s*1 by simp;omega, Nat.add_mul_div_left _ _ hs]

theorem tier_late (s t : Nat) (ht : s<t) (hs : 0<s) :
    tier s t=1+tier s (t-s) := by
  have hh := tier_succ s (t-s) hs (by omega)
  rw [show t-s+s=t by omega] at hh
  omega

theorem deadline_exact (s t blocks : Nat) (hs : 0<s) (hb : 0<blocks) :
    blocks ≤ tier s t ↔ blocks*s+1≤t := by
  by_cases hz : t=0
  · simp only [tier,hz,ite_true]
    omega
  · simp only [tier,hz,ite_false]
    rw [Nat.le_div_iff_mul_le hs]
    omega

theorem rate_exact (r b t blocks : Nat) (hb : 0<b) (hr : b<r) (hk : 0<blocks) :
    blocks≤tier (waitRate r b) t ↔ blocks*waitRate r b+1≤t :=
  deadline_exact _ _ _ (positiveRate r b hb hr) hk

/-- For thresholds below a candidate pivot the most any allocation
    can contribute is its new rows + prior rows over threshold. -/
theorem count_frontier (r b oldCount survivor newCount : Nat)
    (h1 : survivor≤oldCount) (h2 : newCount≤b) (h3 : survivor+newCount≤r) :
    survivor+newCount≤min r (b+oldCount) := by omega

theorem pivot_upper (lag prior pivot x : Rat) (hle : prior≤pivot)
    (hcohere : x≤prior+lag) : x≤pivot+lag := by grind

theorem clipped_increment (old lag maxVal : Int) :
    min maxVal (old+lag) = min maxVal (min maxVal old +lag) ∨ lag<0 := by
  by_cases hh : lag<0
  · exact Or.inr hh
  · exact Or.inl (by omega)

/-- Zero coherence tolerance on a changed scalar forces every live
    table which returns it to cross the commit together. -/
theorem exact_shared_write (vs : List V) (hv : vs.Nodup) (p q : Rat)
    (h : p≠q) (writes : List V)
    (hw : ∀ v, v∉writes → p=q) :
    vs.length≤writes.length := by
  apply List.Nodup.length_le_of_subset hv
  intro v _
  by_cases he : v∈writes
  · exact he
  · exact False.elim (h (hw v he))

end Revision
