import Packing
noncomputable section
namespace Marginal

abbrev Bin (U : ℝ) := Fin (⌊U⌋₊+1)
def rankIn (U x : ℝ) : Bin U := ⟨min ⌊x⌋₊ ⌊U⌋₊,Nat.lt_succ_iff.mpr (min_le_right _ _)⟩

variable {d w v s t a r x y U : ℝ} {p : ℕ}

theorem rank_val (h : x ≤ U) : (rankIn U x).val = ⌊x⌋₊ := min_eq_left (Nat.floor_mono h)

theorem one_bin (h : x ≤ U) (g : y ≤ U) (z : 0 ≤ x) (e : rankIn U x = rankIn U y) :
    y < x+1 := by
  have q := congrArg Fin.val e
  rw [rank_val h,rank_val g] at q
  have u := Nat.floor_le z
  rw [q] at u
  linarith [Nat.lt_floor_add_one y]

theorem bin_size (h : 0 ≤ U) : (Fintype.card (Bin U):ℝ) ≤ U+1 := by
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (Nat.floor_le h) _

def span (p : ℕ) (r : ℝ) := 32*p/r
def coordinate (p : ℕ) (r s : ℝ) := 16*p*phi p s/r
abbrev LaneBin (p : ℕ) (r U : ℝ) := Bin U ⊕ Bin (span p r)

def laneIndex (p : ℕ) (r d U s w : ℝ) : LaneBin p r U :=
  if w=d then Sum.inl (rankIn U (s/d)) else Sum.inr (rankIn (span p r) (coordinate p r s))

structure Active (p : ℕ) (t d r U s w : ℝ) : Prop extends Full p t d r s w where
  live : r^p*s ≤ 1
  right : 1 ≤ s+w
  count : s ≤ U*d

theorem coordinate_cap (hp : 0 < p) (hr : 0 < r) (a : Active p t d r U s w) :
    coordinate p r s ≤ span p r := by
  have q := (not_too_old a.size hp a.live a.right).2
  have z := phi_law hp a.size.1
  have h : phi p s ≤ 2 := by
    apply le_of_pow_le_pow_left₀ hp.ne' (by norm_num)
    apply le_trans _ (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) hp.ne')
    apply le_of_mul_le_mul_left _ a.size.1
    linarith
  unfold coordinate span
  apply div_le_div_of_nonneg_right _ hr.le
  nlinarith [(show 0 ≤ (p:ℝ) by positivity)]

theorem lane_sorted (hp : 0 < p) (hr : 0 < r) (hd : 0 < d)
    (f : Active p t d r U s w) (g : Active p t d r U a v)
    (same : laneIndex p r d U s w = laneIndex p r d U a v) (sa : s ≤ a) :
    s=a ∧ w=v := by
  apply spaced hd f.toFull g.toFull sa
  by_contra! apart
  unfold laneIndex at same
  split at same <;> split at same
  · next i j =>
      have z := one_bin ((div_le_iff₀ hd).mpr f.count) ((div_le_iff₀ hd).mpr g.count)
        (div_nonneg f.size.1.le hd.le) (Sum.inl.inj same)
      have u := mul_lt_mul_of_pos_right z hd
      rw [add_mul,div_mul_cancel₀ _ hd.ne',div_mul_cancel₀ _ hd.ne'] at u
      linarith
  · contradiction
  · contradiction
  next free _ =>
    have z := one_bin (coordinate_cap hp hr g) (coordinate_cap hp hr f)
      (by unfold coordinate; have m := phi_pos p a; positivity) (Sum.inr.inj same.symm)
    unfold coordinate at z
    have u := mul_lt_mul_of_pos_right z hr
    rw [add_mul,div_mul_cancel₀ _ hr.ne',div_mul_cancel₀ _ hr.ne'] at u
    linarith [rank_gap hp hr f.toFull f.live f.right free apart]

theorem lane_injective (hp : 0 < p) (hr : 0 < r) (hd : 0 < d)
    (f : Active p t d r U s w) (g : Active p t d r U a v)
    (same : laneIndex p r d U s w = laneIndex p r d U a v) :
    s=a ∧ w=v := by
  rcases le_total s a with z|z
  · exact lane_sorted hp hr hd f g same z
  obtain ⟨m,n⟩ := lane_sorted hp hr hd g f same.symm z
  exact ⟨m.symm,n.symm⟩

end Marginal
#print axioms Marginal.rank_val
#print axioms Marginal.one_bin
#print axioms Marginal.bin_size
#print axioms Marginal.coordinate_cap
#print axioms Marginal.lane_sorted
#print axioms Marginal.lane_injective
