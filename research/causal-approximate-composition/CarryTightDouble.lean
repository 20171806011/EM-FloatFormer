import CarryGeometric
import CarryScalar

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {k : ℕ} [NeZero (2*k)] {M : Type} [Fintype M]

def evenRank (j : Fin k) : Fin (2*k) := ⟨2*j.val + 1,by omega⟩

def stepsAt (k : ℕ) [NeZero (2*k)] := capacity (geometricRow (2*k)) fare 0 evenRank

theorem covered_top :
    ∃ m : Fin k, evenRank m = topI (uniform (2*k)) := by
  have u : 2*k ≠ 0 := NeZero.ne _
  exact ⟨⟨k-1,by omega⟩,(last_rank _).mpr (by unfold rank evenRank;dsimp;omega)⟩

theorem steps_max (k : ℕ) [NeZero (2*k)] :
    1 ≤ stepsAt k (topI (uniform (2*k))) := by
  obtain ⟨m,t⟩ := covered_top (k := k)
  have u := cap_member (h := evenRank) (b := 0) (c := fare) (i := topI (uniform (2*k)))
    (geometricRow (2*k)) m (by rw [t,add_zero])
  rw [t,cdf_top] at u
  exact u

theorem steps_floor (i : Fin (2*k)) :
    before (geometricRow (2*k)) i ≤ stepsAt k i := by
  by_cases y : i.val = 0
  · have q : univ.filter (· < i) = ∅ := by ext j; simp [Fin.lt_def,y]
    rw [before,q,sum_empty]
    exact capacity_nn _ _ _ _ _
  let m : Fin k := ⟨(i.val-1)/2,by omega⟩
  have h : i.val-1 ≤ (evenRank m).val ∧ (evenRank m).val ≤ i.val := by
    simp only [m,evenRank]
    omega
  let j : Fin (2*k) := ⟨i.val-1,by omega⟩
  have a : fare (evenRank m) ≤ fare i + 0 := fare_rank.mpr (Nat.succ_le_succ h.2)
  rw [← prefix_previous _ j i (show i.val-1+1=i.val by omega)]
  exact (cdf_mono _ (show j ≤ evenRank m from h.1)).trans (cap_member _ m a)

theorem steps_ceiling (i : Fin (2*k)) :
    1 - stepsAt k i - 2*(1-cdf (geometricRow (2*k)) i) ≤ 0 := by
  by_cases p : i = topI (uniform (2*k))
  · rw [p,cdf_top]
    linarith [steps_max k]
  have m := mt (last_rank i).mpr p
  unfold rank at m
  have z : 0 ≤ stepsAt k i := capacity_nn _ _ _ _ _
  linarith [geometric_half i (by omega)]

theorem steps_exist (k : ℕ) [NeZero (2*k)] :
    ∃ p, Hits (geometricRow (2*k)) p fare 0 evenRank := by
  let z := topI (uniform (2*k))
  refine ⟨pureLaw z,capacity_iff.mp (fun i => ?_)⟩
  by_cases g : 0 < cdf (pureLaw z) i
  · obtain ⟨j,t,p⟩ := (cdf_witness _ _).mp g
    have v : z = j := (pure_pos _ _).mp p
    have r : i = z := le_antisymm (le_topI _ _) (v.symm ▸ t)
    rw [r]
    exact (cdf_le _ _).trans (steps_max k)
  exact (le_of_not_gt g).trans (capacity_nn _ _ _ _ _)

theorem geometric_half_width (k : ℕ) [NeZero (2*k)] :
    let q := geometricRow (2*k)
    Feasible q fare 0 (fun s => premium (⟨s,q⟩ : Pair _) halfMirror ≤ tightFee (2*k)) (Fin k) := by
  intro q
  obtain ⟨f,G,_,u,j,_⟩ := best_thresholds fare_mono geometric_pos (steps_exist k)
  let s := outputLaw q (pureLaw ∘ f) G
  let A : Pair (Fin (2*k)) := ⟨s,q⟩
  have g := mass_pos (2*k)
  have l : deficit A (1/2) ≤ firstMass (2*k)/2 := by
    rw [deficit_price,sub_le_iff_le_add]
    apply (price_formula j geometric_pos _ _).mpr
    refine ⟨by linarith,by linarith,fun i => ?_⟩
    change 1-stepsAt k i-(1/2)*(1-cdf (geometricRow (2*k)) i) ≤ _
    linarith [steps_floor i,geometric_prefix i]
  have r : profile A 2 ≤ 0 :=
    (price_formula j geometric_pos _ _).mpr ⟨le_rfl,by norm_num,steps_ceiling⟩
  have t : deficit (flipPair A) (1/2) ≤ 0 := by
    rw [reverse_price _ (by norm_num : (0:ℝ)<1/2),show 1/((1:ℝ)/2)=2 by norm_num]
    linarith
  refine ⟨pureLaw ∘ f,G,u,?_⟩
  change premium A (mirror (show (0:ℝ) < 1/2 by norm_num)) ≤ tightFee (2*k)
  rw [mirror_premium _ _ (by norm_num),tightFee,div_le_iff₀ (by norm_num)]
  linarith

omit [NeZero (2*k)] in
theorem geometric_all_lower {n : ℕ} [NeZero n]
    (z : Feasible (geometricRow n) fare 0 (fun s =>
       ContextBound (fun _ : Unit => (⟨s,geometricRow n⟩ : Pair _)) halfMirror (tightFee n)) M) :
    n ≤ Fintype.card M := by
  obtain ⟨F,G,u,a⟩ := z
  obtain ⟨_,w⟩ := names_needed (p := outputLaw (geometricRow n) F G) fare_mono u
    (fun _ => le_rfl)
  exact geometric_need _ a w

omit [NeZero (2*k)] in
theorem double_geometric {n : ℕ} [NeZero n]
    (z : Feasible (geometricRow n) fare 0 (fun s =>
      premium (⟨s,geometricRow n⟩ : Pair _) halfMirror ≤ tightFee n) M) :
    Feasible (geometricRow n) fare 0 (fun s =>
       ContextBound (fun _ : Unit => (⟨s,geometricRow n⟩ : Pair _)) halfMirror (tightFee n))
       (M ⊕ M) := by
  have e : 0 ≤ tightFee n := div_nonneg (mass_pos n).le (by norm_num)
  obtain ⟨f,G,u,w⟩ := double_suffices (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    e fare_mono le_rfl geometric_pos z
  exact ⟨pureLaw ∘ f,G,(spend_test _ _).mp u,w⟩

/-- Fixed optimum k versus universal optimum exactly 2k. All masses
are strictly positive and neither interface pays any budget slack. -/
theorem double_is_sharp (k : ℕ) [NeZero (2*k)] :
    let n := 2*k
    let q := geometricRow n
    let C := fun s => premium (⟨s,q⟩ : Pair _) halfMirror ≤ tightFee n
    let D := fun s => ContextBound (fun _ : Unit => (⟨s,q⟩ : Pair _)) halfMirror (tightFee n)
    Feasible q fare 0 C (Fin k) ∧
    (∀ (M : Type) [Fintype M], Feasible q fare 0 C M → k ≤ Fintype.card M) ∧
    Feasible q fare 0 D (Fin k ⊕ Fin k) ∧
    (∀ (M : Type) [Fintype M], Feasible q fare 0 D M → 2*k ≤ Fintype.card M) := by
  intro n q C D
  have z := geometric_half_width k
  refine ⟨z,?_,double_geometric z,fun _ _ w => geometric_all_lower w⟩
  intro M _ f
  have y := geometric_all_lower (double_geometric f)
  change 2*k ≤ Fintype.card (M ⊕ M) at y
  rw [Fintype.card_sum] at y
  omega

end Carry

#print axioms Carry.covered_top
#print axioms Carry.steps_max
#print axioms Carry.steps_floor
#print axioms Carry.steps_ceiling
#print axioms Carry.steps_exist
#print axioms Carry.geometric_half_width
#print axioms Carry.geometric_all_lower
#print axioms Carry.double_geometric
#print axioms Carry.double_is_sharp
