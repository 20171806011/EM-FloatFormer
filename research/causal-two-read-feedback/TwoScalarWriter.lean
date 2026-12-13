import TwoRateBarrier
import TwoBarriers
import TwoSixTable

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section ScalarTicks

def scalarCuts (n : ℕ) := lattice (2^11) ∪ cutOrbit crossReal n

theorem scalar_inside (n : ℕ) : CutsIn (scalarCuts n) :=
  cuts_in_union (lattice_in _) (orbit_inside _ _)

theorem scalar_forward (n : ℕ) : Forward (scalarCuts n) :=
  forward_union (lattice_forward _) (orbit_forward _ _)

theorem scalar_size (n : ℕ) : Fintype.card (Cell (scalarCuts n))≤n+2049 := by
  rw [cell_count (scalar_inside _)]
  unfold scalarCuts
  have h := Finset.card_union_le (lattice (2^11)) (cutOrbit crossReal n)
  have hu := orbit_capacity crossReal n
  have hv := lattice_size (2^11)
  omega

def scalarIndex {n : ℕ} (m : Cell (scalarCuts n)) :=
  roundBin 11 m.val (cell_bounded (scalar_inside n) m)

theorem scalar_same {m : ℕ} {x y : ℝ} {i j : Fin m} (hp : (0:ℝ)<m)
    (hx : inBin x i) (hy : inBin y j) (hh : y≤x) (hn : (i.val:ℝ)≤↑m*y) : j=i := by
  apply Fin.ext
  by_contra! he
  rcases lt_or_gt_of_ne he with h|h
  · have hq : (j.val:ℝ)+1≤ i.val := by exact_mod_cast h
    exact hy.2.not_ge (hq.trans hn)
  have hq : (i.val:ℝ)+1≤j.val := by exact_mod_cast h
  exact hx.2.not_ge ((hq.trans hy.1).trans (mul_le_mul_of_nonneg_left hh hp.le))

theorem scalar_indexed (n : ℕ) {x : ℝ} (hx : 0≤x) (hu : x<1) :
    inBin x (scalarIndex (leftCell (scalarCuts n) hx)) := by
  let j := roundBin 11 x ⟨hx,hu⟩
  let m := leftCell (scalarCuts n) hx
  have ht : (j.val:ℝ)/↑(2^11:ℕ)∈(insert 0 (scalarCuts n) : Finset ℝ) := by
    by_cases hh : (j.val:ℝ)/↑(2^11:ℕ)=0
    · rw [hh]
      exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mpr
      ⟨hh,Finset.mem_image.mpr ⟨j.val,Finset.mem_range.mpr j.isLt,rfl⟩⟩))
  have hh : inBin x j := rounded 11 ⟨hx,hu⟩
  have hp : (0:ℝ)<↑(2^11:ℕ) := by positivity
  have hn : (j.val:ℝ)≤↑(2^11:ℕ)*m.val := (div_le_iff₀' hp).mp
    (cell_greatest hx ht ((div_le_iff₀' hp).mpr hh.1))
  have hy : inBin m.val (scalarIndex m) := rounded _ _
  have he : scalarIndex m=j := scalar_same hp hh hy (cell_lower _ _) hn
  change inBin x (scalarIndex m)
  rw [he]
  exact hh

end ScalarTicks

section ScalarLabel

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}

abbrev ScalarKey := (RateGrid × Bool) × Bool

def scalarView {n : ℕ} (j : Cell (scalarCuts n)) :=
  (scalarIndex j,decide (roundedGate crossReal n≤j.val))

theorem simplified_mid {y : ℝ} (n : ℕ) {x : Action}
    (hh : y<roundedGate crossReal n ↔ x.val<roundedGate crossReal n) :
    decide (roundedGate crossReal n≤y)=sideOf x ∨ |x.val-crossReal|≤pix n := by
  have hu := rounded_distance crossReal n
  by_cases h : x.val<roundedGate crossReal n
  · left
    rw [sideOf,decide_eq_false (not_le.mpr (hh.mpr h)),decide_eq_false
      (not_le.mpr (by linarith only [hu,h] : x.val<crossReal))]
  by_cases hv : crossReal≤x.val
  · left
    rw [sideOf,decide_eq_true (le_of_not_gt (mt hh.mp h)),decide_eq_true hv]
  right
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hv))]
  linarith only [hu,h]

theorem scalar_mid (n : ℕ) {x : Action} :
    (scalarView (leftCell (scalarCuts n) x.property.1)).2=sideOf x ∨
    |x.val-crossReal|≤pix n := by
  have ht : roundedGate crossReal n∈(insert 0 (scalarCuts n) : Finset ℝ) := by
    have he := rounded_included (x:=crossReal) (by linarith only [cross_range])
      (by linarith only [cross_range]) n
    rcases Finset.mem_insert.mp he with he|he
    · rw [he]
      exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ he)
  exact simplified_mid (x:=x) (y:=(leftCell (scalarCuts n) x.property.1).val) n
    (threshold_exact x.property.1 ht)

def scalarWriter (d r n : ℕ) : Writer (BankBits d r) (Cell (scalarCuts n)) where
  start := leftCell _ (show (0:ℝ)≤0 from le_rfl)
  move j a := leftCell _ (step_nonnegative (cell_bounded (scalar_inside _) j).1 a.2)

theorem scalar_reached (n : ℕ) (w : List (BankBits d r)) :
    (scalarWriter d r n).atWord w=leftCell (scalarCuts n) (bankAt w).rate.property.1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Writer.atWord,ih]
    exact rank_shift (scalar_inside n) (scalar_forward n) _ (bank_in w).1 a.2

def scalarPlan {J M : Type} [Fintype J] (t : Facing J) (v : M → RateGrid × Bool) :
    BallTables J M ScalarKey CueEnds where
  pick m a := (v m,a)
  slot j := rateSlot t (rateAnchor j.1.1) j.1.2 j.2
  last j y := (widthTag j.2 j.1.2,y)
  book := widthBook

theorem scalar_wired {J M : Type} [Fintype J] (t : Facing J) (v : M → RateGrid × Bool) (m : M) :
    ballWired (scalarPlan t v) m :=
  fun a => ⟨rfl,fun y => book_pays a _ y⟩

end ScalarLabel

section ScalarFits

variable {J : Type} [Fintype J]

theorem scalar_fee {x : Action} {b : RateGrid} {s : Bool} {δ : ℝ}
    (hb : inBin x.val b) (hs : s=sideOf x ∨ |x.val-crossReal|≤δ)
    (hd : 0≤δ) (t : Facing J) :
    (fair fun a => flatBill (starVec t x) (rateSlot t (rateAnchor b) s a))≤levelBill+δ := by
  have he : payRate x s≤levelBill-contactGap x/40+δ := by
    rcases hs with rfl|hu
    · exact (fee_contactGap x).trans (le_add_of_nonneg_right hd)
    have hh := (amp_pair x crossRate).2
    rw [level_c] at hh
    change |rateAmp x-levelMid|≤ |x.val-crossReal| at hh
    linarith only [hu,hh,pay_switch x s,fee_contactGap x]
  apply (fair_mono (rate_upper t t x (rateAnchor b) s)).trans
  simp only [payRate,fair,sub_self,norm_zero] at he ⊢
  linarith only [he,anchor_bound hb,contactGap_pos x]

theorem muted_terminal (d r : ℕ) :
    fogFits false (starWorld (fun _ : Fin d => zeroCoordinate) r)
      (RateGrid × Bool) ScalarKey CueEnds levelBill := by
  apply fog_deploy
  let t := sphereChart (0 : Plane (Fin d))
  let m (w : List (BankBits d r)) :=
    (roundBin 11 (bankAt w).rate.val ⟨(bankAt w).rate.property.1,(bank_in w).1⟩,
      sideOf (bankAt w).rate)
  refine ⟨m,scalarPlan t id,fun h => (Bool.false_ne_true h).elim,
    fun w => ⟨scalar_wired _ _ _,?_⟩⟩
  simp only [starWorld,rate_mean,mute_world]
  exact (scalar_fee (x:=(bankAt w).rate) (s:=sideOf (bankAt w).rate) (rounded 11
    ⟨(bankAt w).rate.property.1,(bank_in w).1⟩) (Or.inl rfl) (le_refl 0) t).trans_eq (add_zero _)

theorem muted_stream (d r n : ℕ) :
    fogFits true (starWorld (fun _ : Fin d => zeroCoordinate) r)
      (Cell (scalarCuts n)) ScalarKey CueEnds (levelBill+pix n) := by
  apply fog_deploy
  let t := sphereChart (0 : Plane (Fin d))
  refine ⟨(scalarWriter d r n).atWord,scalarPlan t scalarView,fun _ => ⟨_,rfl⟩,
    fun w => ⟨scalar_wired _ _ _,?_⟩⟩
  simp only [starWorld,rate_mean,mute_world,scalar_reached]
  exact scalar_fee (x:=(bankAt w).rate)
    (scalar_indexed n (bankAt w).rate.property.1 (bank_in w).1) (scalar_mid n) (pix_pos _).le t

theorem muted_integer (d r n : ℕ) :
    Fintype.card (Cell (scalarCuts n))≤n+2049 ∧
    Fintype.card ScalarKey=8192 ∧ Fintype.card CueEnds=6 ∧
    codedAt true (starWorld (fun _ : Fin d => zeroCoordinate) r)
      (Cell (scalarCuts n)) ScalarKey CueEnds n (levelBill+121*pix n) := by
  have he := global_round n (muted_stream d r n)
  rw [show levelBill+pix n+120*pix n=levelBill+121*pix n by ring] at he
  exact ⟨scalar_size n,by norm_num [ScalarKey,RateGrid,Bin],by simp [CueEnds],he⟩

end ScalarFits

end Feedback

#print axioms Feedback.scalar_inside
#print axioms Feedback.scalar_forward
#print axioms Feedback.scalar_size
#print axioms Feedback.scalar_same
#print axioms Feedback.scalar_indexed
#print axioms Feedback.simplified_mid
#print axioms Feedback.scalar_mid
#print axioms Feedback.scalar_reached
#print axioms Feedback.scalar_wired
#print axioms Feedback.scalar_fee
#print axioms Feedback.muted_terminal
#print axioms Feedback.muted_stream
#print axioms Feedback.muted_integer
