import CarryPerturb

open Finset
open scoped Classical
noncomputable section
namespace Carry

/-- Drop the first r odd ranks (in one-based indexing). -/
def remaining (n r : ℕ) (v : 2*r ≤ n) (j : Fin (n-r)) : Fin n :=
  ⟨if j.val < r then 2*j.val+1 else j.val+r,by split <;> omega⟩

def omitPrice (n : ℕ) (x : ℝ) (j : ℕ) := (1/3+x*(2:ℝ)^j)*firstMass n
def breakCost (n r : ℕ) (x : ℝ) := omitPrice n x (2*r-2)

variable {n r : ℕ} [NeZero n] {x : ℝ}

theorem omit_pos (n : ℕ) [NeZero n] (l : 0 ≤ x) (j : ℕ) : 0 < omitPrice n x j := by
  exact mul_pos (by positivity) (mass_pos n)

theorem omit_mono (n : ℕ) [NeZero n] (l : 0 ≤ x) : Monotone (omitPrice n x) := by
  intro i j h
  exact mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) l) _) (mass_pos n).le

theorem missing_charge (x : ℝ) (i : Fin n) :
    (1/3+x)*cdf (geometricRow n) i-(2/3+x)*before (geometricRow n) i =
      omitPrice n x i.val := by
  rw [geometric_prefix,omitPrice,add_mul _ _ (firstMass n),mul_assoc x _ (firstMass n)]
  change _ = 1/3*firstMass n+x*(geometricRow n).p i
  rw [geometric_before]
  ring

def remCap (n r : ℕ) [NeZero n] (v : 2*r ≤ n) :=
  capacity (geometricRow n) fare 0 (remaining n r v)

theorem late_cap (v : 2*r ≤ n) (i : Fin n) (s : 2*r ≤ i.val+1) :
    cdf (geometricRow n) i ≤ remCap n r v i := by
  let j : Fin (n-r) := ⟨i.val-r,by omega⟩
  have w : remaining n r v j = i := by
    apply Fin.ext
    simp only [remaining,j]
    split <;> omega
  have h := cap_member (c := fare) (b := 0) (i := i) (h := remaining n r v) (geometricRow n)
    j (by rw [w,add_zero])
  rw [w] at h
  exact h

theorem prior_cap (v : 2*r ≤ n) (i : Fin n) :
    before (geometricRow n) i ≤ remCap n r v i := by
  by_cases z : 2*r ≤ i.val+1
  · exact (before_le _ _).trans (late_cap v i z)
  by_cases y : i.val = 0
  · have q : univ.filter (· < i) = ∅ := by ext j; simp [Fin.lt_def,y]
    rw [before,q,sum_empty]
    exact capacity_nn _ _ _ _ _
  let j : Fin (n-r) := ⟨(i.val-1)/2,by omega⟩
  have a : i.val-1 ≤ (remaining n r v j).val ∧ (remaining n r v j).val ≤ i.val := by
    simp only [remaining,j]
    split <;> omega
  let p : Fin n := ⟨i.val-1,by omega⟩
  have h : fare (remaining n r v j) ≤ fare i + 0 := fare_rank.mpr (Nat.succ_le_succ a.2)
  rw [← prefix_previous _ p i (show i.val-1+1=i.val by omega)]
  exact (cdf_mono _ (show p ≤ remaining n r v j from a.1)).trans (cap_member _ j h)

theorem final_capacity (v : 2*r ≤ n) :
    1 ≤ remCap n r v (topI (uniform n)) := by
  have k := (last_rank (topI (uniform n))).mp rfl
  unfold rank at k
  have h := late_cap v (topI (uniform n)) (by omega)
  rw [cdf_top] at h
  exact h

theorem rem_feasible (n r : ℕ) [NeZero n] (v : 2*r ≤ n) :
    ∃ p, Hits (geometricRow n) p fare 0 (remaining n r v) := by
  let z := topI (uniform n)
  refine ⟨pureLaw z,capacity_iff.mp (fun i => ?_)⟩
  by_cases g : 0 < cdf (pureLaw z) i
  · obtain ⟨j,t,p⟩ := (cdf_witness _ _).mp g
    have h : z = j := (pure_pos _ _).mp p
    have y : i = z := le_antisymm (le_topI _ _) (h.symm ▸ t)
    rw [y]
    exact (cdf_le _ _).trans (final_capacity v)
  exact (le_of_not_gt g).trans (capacity_nn _ _ _ _ _)

theorem lower_endpoint (v : 2*r ≤ n) (l : 0 ≤ x) (i : Fin n) :
    (2/3+x)*(1-remCap n r v i)-(1/3+x)*(1-cdf (geometricRow n) i) ≤ 1/3+breakCost n r x := by
  by_cases z : 2*r ≤ i.val+1
  · have h := mul_le_mul_of_nonneg_left (late_cap v i z) (by linarith : 0 ≤ 2/3+x)
    have w : 0 ≤ breakCost n r x := (omit_pos n l _).le
    linarith only [h,w,cdf_nn (geometricRow n) i]
  have h := mul_le_mul_of_nonneg_left (prior_cap v i) (by linarith : 0 ≤ 2/3+x)
  have b : omitPrice n x i.val ≤ breakCost n r x := omit_mono n l (by omega : i.val ≤ 2*r-2)
  linarith only [h,b,missing_charge x i]

theorem upper_endpoint (v : 2*r ≤ n) (l : 0 ≤ x) (h : x < 1/3) (i : Fin n) :
    (1/3-x)*(1-remCap n r v i)-(2/3-x)*(1-cdf (geometricRow n) i) ≤ 0 := by
  by_cases p : i = topI (uniform n)
  · rw [p,cdf_top]
    have m := mul_le_mul_of_nonneg_left (final_capacity v) (sub_nonneg.mpr h.le)
    linarith only [m]
  have m := mt (last_rank i).mpr p
  unfold rank at m
  have k := mul_le_mul_of_nonneg_left (geometric_half i (by omega))
    (show 0 ≤ 2/3-x by linarith)
  have g : 0 ≤ remCap n r v i := capacity_nn _ _ _ _ _
  linarith only [k,mul_nonneg (sub_nonneg.mpr h.le) g,l]

/-- At this width a single writer and a single reader work for the
whole perturbation interval. Neither uses the shift or the test. -/
theorem omit_attain (n r : ℕ) [NeZero n] (v : 2*r ≤ n) :
    let q := geometricRow n
    Feasible q fare 0 (fun p => ∀ (x : ℝ) (l : 0 ≤ x) (h : x < 1/3),
      premium (⟨p,q⟩ : Pair _) (shifted x l h) ≤ breakCost n r x) (Fin (n-r)) := by
  intro q
  obtain ⟨f,G,_,a,g,_⟩ := best_thresholds fare_mono geometric_pos (rem_feasible n r v)
  refine ⟨pureLaw ∘ f,G,a,?_⟩
  intro x l h
  have b : 0 ≤ breakCost n r x := (omit_pos n l _).le
  have d := weighted_above g geometric_pos (by linarith : 0 < 2/3+x)
    (by linarith : 0 ≤ 1/3+breakCost n r x) (by linarith : 2/3+x-(1/3+x) ≤ _) (lower_endpoint v l)
  have e := weighted_above g geometric_pos (by linarith : 0 < 1/3-x)
    (le_refl 0) (by linarith : 1/3-x-(2/3-x) ≤ _) (upper_endpoint v l h)
  rw [premium,shift_fixed,shift_tv]
  linarith only [d,e]

end Carry

#print axioms Carry.omit_pos
#print axioms Carry.omit_mono
#print axioms Carry.missing_charge
#print axioms Carry.late_cap
#print axioms Carry.prior_cap
#print axioms Carry.final_capacity
#print axioms Carry.rem_feasible
#print axioms Carry.lower_endpoint
#print axioms Carry.upper_endpoint
#print axioms Carry.omit_attain
