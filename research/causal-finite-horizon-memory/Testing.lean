import FirstHit
import Tapes
noncomputable section
namespace Marginal.Horizon

variable {M : Type} [Fintype M] {p H m : ℕ} {δ y : ℝ}
variable (C : Private M) (I : TestWindow) {E : Rate}
def endTime (I : TestWindow) := I.L + I.W

/-- Gap in true hidden values between the early and late parts. -/
def splitBand (p : ℕ) (δ : ℝ) (I : TestWindow) :=
  3*δ < phi p (I.L+1) - phi p (I.L+1+I.W)

open Classical in
def liveAt (p : ℕ) (δ : ℝ) (w : Word) :=
  Finset.univ.filter (fun i => ¬passes C p δ (wait (endTime I) w) i)

theorem early_live (hp : 0 < p) (hd : 0 < δ) (g : splitBand p δ I)
    (w : Word) (start : age 0 w ≤ 2) {t : ℕ} (early : t < I.L) (i : M)
    (a : passes C p δ (wait t w) i) : i ∈ liveAt C I p δ w := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro b
  have z := age_one 0 le_rfl w
  have band (j : ℕ) : world p (wait j w) ≤ 1 := phi_cap hp (age_one 0 le_rfl _)
  have excess_ok (j : ℕ) (h : passes C p δ (wait j w) i) :
      excess (C.stop i) (world p (wait j w)) ≤ δ^2 := by
    unfold passes at h; rw [← raw_identity]; linarith
  have d := same_plan (phi_pos _ _).le (band t) (phi_pos _ _).le
    (band (endTime I)) hd.le (excess_ok _ a) (excess_ok _ b)
  have e : phi p (I.L+1) ≤ world p (wait t w) := by
    have v : (t:ℝ)+1 ≤ I.L := by exact_mod_cast early
    rw [world,wait_age]
    exact phi_anti hp (by linarith [show (0:ℝ) ≤ t by positivity]) (by linarith)
  have u : world p (wait (endTime I) w) ≤ phi p (I.L+1+I.W) := by
    rw [world,wait_age,endTime,Nat.cast_add]
    exact phi_anti hp (by positivity) (by linarith)
  unfold splitBand at g
  unfold world at e u
  linarith [(abs_le.mp d).2]

variable [DecidableEq M]
def testFlow (p : ℕ) (δ : ℝ) (w : Word) :=
  score (C.step .idle) (liveAt C I p δ w) (fun _ => 1) (endTime I) (payout I)

theorem test_nn (w : Word) (t : ℕ) (i : M) :
    0 ≤ testFlow C I p δ w t i := by
  unfold testFlow score mean
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (first_nn _ _ (fun _ => zero_le_one) _ _) ((basic ⟨0,le_rfl,zero_lt_one⟩ I).sF _).1

theorem test_dead (w : Word) (t : ℕ) (i : M) (dead : i ∉ liveAt C I p δ w)
    (l : I.L ≤ t) (u : t ≤ endTime I) :
    testFlow C I p δ w t i = 1 := by
  rw [testFlow,score_out _ _ _ _ _ dead,payout,ite_eq_left ⟨l,u⟩,one_mul]

theorem path_comparison (hp : 0 < p) (hd : 0 < δ) (g : splitBand p δ I)
    (w : Word) (start : age 0 w ≤ 2) (hy : 0 ≤ y)
    {F : Word → M → ℝ} (bound : ∀ v i, F v i ≤ y)
    (n t : ℕ) (len : t+n = endTime I) (i : M) :
    stretchPass C p δ F n (wait t w) i ≤ y*testFlow C I p δ w t i := by
  classical
  induction n generalizing t i with
  | zero =>
    have h : t=endTime I := by omega
    subst t
    rw [stretchPass]
    split
    next a =>
      have d : i ∉ liveAt C I p δ w := fun z => (Finset.mem_filter.mp z).2 a
      rw [test_dead C I w _ i d (by unfold endTime; omega) le_rfl,mul_one]
      exact bound _ _
    exact mul_nonneg hy (test_nn _ _ _ _ _)
  | succ n ih =>
    by_cases a : passes C p δ (wait t w) i
    · by_cases q : i ∈ liveAt C I p δ w
      · have v : testFlow C I p δ w t i = avg (C.step .idle i) (testFlow C I p δ w (t+1)) :=
          score_in _ _ (basic ⟨0,le_rfl,zero_lt_one⟩ I).cF _ q
        rw [stretchPass,ite_eq_left a,v,← avg_mul]
        have eq : Input.idle::wait t w = wait (t+1) w := by simp [wait,List.replicate_succ]
        rw [eq]
        exact avg_mono _ (ih (t+1) (by omega))
      have l : I.L ≤ t := le_of_not_gt fun h => q (early_live C I hp hd g w start h i a)
      rw [test_dead C I w t i q l (by omega),mul_one]
      exact tail_le C p δ hy bound _ _ _
    rw [stretchPass,ite_eq_right a]
    exact mul_nonneg hy (test_nn _ _ _ _ _)

omit [DecidableEq M] in
theorem block_test (hp : 0 < p) (hd : 0 < δ) (g : splitBand p δ I)
    (w : Word) (start : age 0 w ≤ 2) (hy : 0 ≤ y)
    {F : Word → M → ℝ} (bound : ∀ v i, F v i ≤ y)
    (size : Fintype.card M ≤ m) (gap : 6*(I.W:ℝ) ≤ E.e*((I.L-m:ℕ):ℝ)) (i : M) :
    stretchPass C p δ F (endTime I) w i ≤ y*survive E m := by
  classical
  have b := path_comparison C I hp hd g w start hy bound (endTime I) 0 (zero_add _) i
  rw [show wait 0 w=w by simp [wait]] at b
  exact b.trans (mul_le_mul_of_nonneg_left
    (window_obstruction (C.step .idle) (liveAt C I p δ w) i
      ((Finset.card_le_univ _).trans size) gap) hy)

omit [DecidableEq M] in
theorem block_obstruction (hp : 0 < p) (hd : 0 < δ) (g : splitBand p δ I)
    (size : Fintype.card M ≤ m) (gap : 6*(I.W:ℝ) ≤ E.e*((I.L-m:ℕ):ℝ)) (n : ℕ) :
    commonPass C p δ (endTime I) n ≤ survive E m ^ n := by
  have b (j : ℕ) : ∀ w i, repeatPass C p δ (endTime I) j w i ≤ survive E m ^ j := by
    induction j with
    | zero => simp [repeatPass]
    | succ j ih =>
      intro w i
      rw [repeatPass,pow_succ]
      exact avg_upper _ (block_test C I hp hd g _ (reset_band w)
        (pow_nonneg (survive_nn _ _) j) ih size gap)
  exact avg_upper _ (b n [])

end Marginal.Horizon
#print axioms Marginal.Horizon.early_live
#print axioms Marginal.Horizon.test_nn
#print axioms Marginal.Horizon.test_dead
#print axioms Marginal.Horizon.path_comparison
#print axioms Marginal.Horizon.block_test
#print axioms Marginal.Horizon.block_obstruction
