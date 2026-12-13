import SeamLinear

open Finset
open scoped Classical
noncomputable section
namespace Seam

structure Mass (n : ℕ) where
  p : Fin n → ℝ
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

variable {n : ℕ}

/-- Mass strictly below a level. -/
def below (p : Mass n) (k : ℕ) : ℝ := ∑ i : Fin n, if i.val < k then p.p i else 0

theorem below_zero (p : Mass n) : below p 0 = 0 := by simp [below]

theorem below_all (p : Mass n) : below p n = 1 := by
  simpa [below] using p.total

theorem below_mono (p : Mass n) {i j : ℕ} (le : i ≤ j) : below p i ≤ below p j := by
  unfold below
  apply sum_le_sum
  intro t _
  split
  · rw [ite_eq_left (by omega)]
  · split
    · exact p.nn _
    · exact le_rfl

theorem below_bounds (p : Mass n) (i : ℕ) (le : i ≤ n) : 0 ≤ below p i ∧ below p i ≤ 1 := by
  exact ⟨(below_zero p).ge.trans (below_mono _ (Nat.zero_le i)),
    (below_mono _ le).trans (below_all p).le⟩

theorem below_step (p : Mass n) (i : Fin n) : below p (i.val+1) - below p i.val = p.p i := by
  unfold below
  rw [← sum_sub_distrib]
  rw [sum_eq_single i]
  · simp
  · intro j _ ne
    have noteq : j.val ≠ i.val := fun h => ne (Fin.ext h)
    have eq : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp [eq]
  · simp

theorem telescope (p : Mass n) (f : ℝ → ℝ) :
    (∑ i : Fin n, (f (below p (i.val+1)) - f (below p i.val))) = f 1 - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (below p (k+1)) - f (below p k)),
      sum_range_sub (fun k => f (below p k)),below_zero,below_all]

def corner (a b c d : ℝ) := (min b d - min a d) - (min b c - min a c)

theorem corner_length {a b c d : ℝ} (ab : a ≤ b) (cd : c ≤ d) :
    corner a b c d = max (min b d - max a c) 0 := by
  unfold corner
  rcases le_total a c with ac|ca
  · rw [max_eq_right ac,min_eq_left ac,min_eq_left (ac.trans cd)]
    rcases le_total b c with bc|cb
    · rw [min_eq_left bc,min_eq_left (bc.trans cd),max_eq_right (sub_nonpos.mpr bc)]
      ring
    rw [min_eq_right cb,max_eq_left (sub_nonneg.mpr (le_min cb cd))]
    ring
  rw [max_eq_left ca,min_eq_right ca,min_eq_right (ca.trans ab)]
  rcases le_total a d with ad|da
  · rw [min_eq_left ad,max_eq_left (sub_nonneg.mpr (le_min ab ad))]
    ring
  rw [min_eq_right da,min_eq_right (da.trans ab),max_eq_right (sub_nonpos.mpr da)]
  ring

def segment (q p : Mass n) (e : ℝ) (i j : Fin n) :=
  corner (below q i.val + e) (below q (i.val+1) + e) (below p j.val) (below p (j.val+1))

theorem segment_length (q p : Mass n) (e : ℝ) (i j : Fin n) :
    segment q p e i j = max (min (below q (i.val+1) + e) (below p (j.val+1)) -
      max (below q i.val+e) (below p j.val)) 0 := by
  exact corner_length (add_le_add_left (below_mono q (Nat.le_succ _)) _)
    (below_mono p (Nat.le_succ _))

theorem segment_nn (q p : Mass n) (e : ℝ) (i j : Fin n) :
    0 ≤ segment q p e i j := by rw [segment_length];exact le_max_right _ _

theorem segment_order (q p : Mass n) {e : ℝ} (gap : ∀ t : Fin n, below p t.val - below q t.val ≤ e)
    {i j : Fin n} (pos : 0 < segment q p e i j) : i ≤ j := by
  rw [segment_length] at pos
  by_contra! lt
  have h := below_mono p (show j.val+1 ≤ i.val from lt)
  have d := (min_le_right (below q (i.val+1)+e) (below p (j.val+1))).trans
    (h.trans ((sub_le_iff_le_add'.mp (gap i)).trans (le_max_left _ (below p j.val))))
  exact not_le.mpr pos (max_le (sub_nonpos.mpr d) le_rfl)

theorem clip_sub {a b : ℝ} (le : a ≤ b) (c : ℝ) : min b c - min a c ≤ b-a := by
  rcases le_total a c with ac|ca
  · rw [min_eq_left ac]
    exact sub_le_sub_right (min_le_left _ _) _
  rw [min_eq_right ca,min_eq_right (ca.trans le),sub_self]
  exact sub_nonneg.mpr le

theorem segment_row (q p : Mass n) (e : ℝ) (nn : 0 ≤ e) (i : Fin n) :
    ∑ j, segment q p e i j =
      min (below q (i.val+1)+e) 1 - min (below q i.val+e) 1 := by
  have lo := add_nonneg (below_bounds q i.val i.isLt.le).1 nn
  have hi := add_nonneg (below_bounds q _ i.isLt).1 nn
  have h := telescope p (fun z => min (below q (i.val+1)+e) z - min (below q i.val+e) z)
  rw [min_eq_right hi,min_eq_right lo,sub_self,sub_zero] at h
  exact h

theorem segment_col (q p : Mass n) (e : ℝ) (j : Fin n) : ∑ i, segment q p e i j ≤ p.p j := by
  have h : ∑ i, segment q p e i j =
      (min (1+e) (below p (j.val+1)) - min (1+e) (below p j.val)) -
        (min (0+e) (below p (j.val+1)) - min (0+e) (below p j.val)) := by
    rw [← telescope q (fun z => min (z+e) (below p (j.val+1)) - min (z+e) (below p j.val))]
    apply sum_congr rfl
    intro i _
    unfold segment corner
    ring
  rw [h,← below_step p j]
  apply le_trans (sub_le_self _ (sub_nonneg.mpr (min_le_min_left (0+e) (below_mono p (Nat.le_succ j.val)))))
  rw [min_comm (1+e),min_comm (1+e)]
  exact clip_sub (below_mono p (Nat.le_succ _)) _

theorem segment_sum (q p : Mass n) {e : ℝ} (nn : 0 ≤ e) :
    1-e ≤ ∑ j, ∑ i, segment q p e i j := by
  rw [sum_comm]
  simp only [segment_row q p e nn]
  rw [telescope q (fun z => min (z+e) 1),min_eq_right (le_add_of_nonneg_right nn),zero_add]
  exact sub_le_sub_left (min_le_left _ _) _

theorem segment_cap (q p : Mass n) {e : ℝ} (nn : 0 ≤ e) (i : Fin n) :
    ∑ j, segment q p e i j ≤ q.p i := by
  rw [segment_row q p e nn,← below_step q i]
  have h := clip_sub (add_le_add_left (below_mono q (Nat.le_succ i.val)) e) 1
  linarith

/-- Put leftover mass on its own level. No persistent extra coin or level is needed. -/
def transport (q p : Mass n) (e : ℝ) (nn : 0 ≤ e) : Channel (Fin n) (Fin n) where
  p i j := if 0 < q.p i then
    (segment q p e i j + if i = j then q.p i - ∑ s, segment q p e i s else 0) / q.p i
      else if i = j then 1 else 0
  nn i j := by
    split
    · apply div_nonneg _ (q.nn i)
      apply add_nonneg (segment_nn q p e i j)
      split
      · exact sub_nonneg.mpr (segment_cap q p nn i)
      · exact le_rfl
    split <;> norm_num
  rows i := by
    by_cases h : 0 < q.p i
    · simp only [ite_eq_left h,div_eq_mul_inv,← sum_mul,sum_add_distrib]
      simp [mul_inv_cancel₀ h.ne']
    simp [h]

theorem transport_order (q p : Mass n) {e : ℝ} (nn : 0 ≤ e)
    (gap : ∀ t : Fin n, below p t.val - below q t.val ≤ e)
    {i j : Fin n} (pos : 0 < (transport q p e nn).p i j) : i ≤ j := by
  by_cases ij : i = j
  · exact ij.le
  by_cases h : 0 < q.p i
  · simp only [transport,ite_eq_left h,ite_eq_right ij,add_zero] at pos
    exact segment_order q p gap ((div_pos_iff_of_pos_right h).mp pos)
  simp [transport,h,ij] at pos

theorem transport_funds (q p : Mass n) {e : ℝ} (nn : 0 ≤ e) (i j : Fin n) :
    segment q p e i j ≤ q.p i * (transport q p e nn).p i j := by
  rcases (q.nn i).eq_or_lt with h|h
  · apply le_trans (single_le_sum (fun s _ => segment_nn q p e i s) (mem_univ j))
    exact (segment_cap q p nn i).trans (by rw [← h,zero_mul])
  simp only [transport,ite_eq_left h,mul_div_cancel₀ _ h.ne']
  apply le_add_of_nonneg_right
  split
  · exact sub_nonneg.mpr (segment_cap q p nn i)
  · exact le_rfl

theorem transport_exact (q p : Mass n) {e : ℝ} (nn : 0 ≤ e) :
    variation (fun j => ∑ i, q.p i * (transport q p e nn).p i j) p.p ≤ e := by
  let u := fun j => ∑ i, q.p i * (transport q p e nn).p i j
  have total : ∑ j, u j = 1 := by
    unfold u
    rw [sum_comm]
    simp only [← mul_sum, Channel.rows,mul_one,q.total]
  have h : 1-e ≤ coveredMass u p.p := by
    apply le_trans (segment_sum q p nn)
    unfold coveredMass
    exact sum_le_sum fun j _ => le_min
      (sum_le_sum fun i _ => transport_funds q p nn i j) (segment_col q p e j)
  change variation u p.p ≤ e
  linarith [covered_exact u p.p total]

def imageMass {M : Type} [Fintype M] (p : Mass n) (F : Channel (Fin n) M)
    (label : M → Fin n) : Mass n where
  p i := ∑ r, p.p r * ∑ m, if label m = i then F.p r m else 0
  nn i := by
    apply sum_nonneg
    intro r _
    apply mul_nonneg (p.nn _)
    apply sum_nonneg
    intro m _
    split
    · exact F.nn _ _
    · exact le_rfl
  total := by
    rw [sum_comm]
    simp only [← mul_sum]
    apply Eq.trans _ p.total
    apply sum_congr rfl
    intro r _
    rw [sum_comm]
    simp [F.rows]

variable {M : Type} [Fintype M]

def labelMass (p : Mass n) (F : Channel (Fin n) M) (m : M) :=
  ∑ r, p.p r * F.p r m

theorem label_nn (p : Mass n) (F : Channel (Fin n) M) (m : M) : 0 ≤ labelMass p F m :=
  sum_nonneg fun r _ => mul_nonneg (p.nn r) (F.nn r m)

theorem label_total (p : Mass n) (F : Channel (Fin n) M) : ∑ m, labelMass p F m = 1 := by
  unfold labelMass
  rw [sum_comm]
  simp only [← mul_sum,F.rows,mul_one,p.total]

theorem image_pay (p : Mass n) (F : Channel (Fin n) M)
    (label : M → Fin n) (f : Fin n → ℝ) :
    ∑ i, (imageMass p F label).p i * f i = ∑ m, labelMass p F m * f (label m) := by
  simp only [imageMass,labelMass,sum_mul,mul_sum,mul_assoc,ite_mul,zero_mul]
  rw [sum_comm,sum_comm (f := fun m r => p.p r * (F.p r m * f (label m)))]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  simp [mul_ite]

theorem image_below (p : Mass n) (F : Channel (Fin n) M) (label : M → Fin n) (k : ℕ) :
    below (imageMass p F label) k =
      ∑ m, if (label m).val < k then labelMass p F m else 0 := by
  simpa [below,mul_ite] using image_pay p F label (fun i => if i.val < k then 1 else 0)

end Seam

#print axioms Seam.below_zero
#print axioms Seam.below_all
#print axioms Seam.below_mono
#print axioms Seam.below_bounds
#print axioms Seam.below_step
#print axioms Seam.telescope
#print axioms Seam.corner_length
#print axioms Seam.segment_length
#print axioms Seam.segment_nn
#print axioms Seam.segment_order
#print axioms Seam.clip_sub
#print axioms Seam.segment_row
#print axioms Seam.segment_col
#print axioms Seam.segment_sum
#print axioms Seam.segment_cap
#print axioms Seam.transport_order
#print axioms Seam.transport_funds
#print axioms Seam.transport_exact
#print axioms Seam.label_nn
#print axioms Seam.label_total
#print axioms Seam.image_pay
#print axioms Seam.image_below
