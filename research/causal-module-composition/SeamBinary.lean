import SeamPivot
import SeamLinear

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {I X M D : Type} [Fintype X] [Fintype M]

def floorBit (A : Kernel I (X × Bool) D) (F : Channel Bool M) (m : M) : ℝ :=
  if Eligible A F m false then 0 else 1

def roofBit (A : Kernel I (X × Bool) D) (F : Channel Bool M) (m : M) : ℝ :=
  if Eligible A F m true then 1 else 0

def probOne (G : Channel M Bool) (m : M) := G.p m true

omit [Fintype M] in
theorem probZero (G : Channel M Bool) (m : M) : G.p m false = 1 - probOne G m := by
  have h := G.rows m
  rw [Fintype.sum_bool] at h
  unfold probOne
  linarith

omit [Fintype M] in
theorem probOne_le (G : Channel M Bool) (m : M) : probOne G m ≤ 1 := by
  apply sub_nonneg.mp
  rw [← probZero]
  exact G.nn _ _

theorem bit_box (A : Kernel I (X × Bool) D) (F : Channel Bool M) (G : Channel M Bool) :
    LedgerSafe A F G ↔ Between (floorBit A F) (roofBit A F) (probOne G) := by
  constructor
  · intro h m
    constructor
    · unfold floorBit
      split
      · exact G.nn _ _
      · apply le_of_not_gt
        intro lt
        have p : 0 < G.p m false := by rw [probZero];exact sub_pos.mpr lt
        exact ‹¬ Eligible A F m false› (h m _ p)
    · unfold roofBit
      split
      · exact probOne_le _ _
      · exact le_of_not_gt fun g => ‹¬ Eligible A F m true› (h m true g)
  · intro h m r p
    cases r
    · by_contra bad
      have s := (h m).1
      rw [floorBit,ite_eq_right bad] at s
      rw [probZero] at p
      linarith
    · by_contra bad
      have s := (h m).2
      rw [roofBit,ite_eq_right bad] at s
      exact not_le.mpr p s

theorem bit_extremes (A : Kernel I (X × Bool) D) (F : Channel Bool M) :
    (∀ m, 0 ≤ floorBit A F m) ∧ (∀ m, roofBit A F m ≤ 1) := by
  constructor <;> intro m
  · unfold floorBit
    split <;> norm_num
  · unfold roofBit
    split <;> norm_num

theorem channel_from_box {A : Kernel I (X × Bool) D} {F : Channel Bool M} {p : M → ℝ}
    (box : Between (floorBit A F) (roofBit A F) p) :
    ∃ G : Channel M Bool, LedgerSafe A F G ∧ probOne G = p := by
  obtain ⟨l,h⟩ := bit_extremes A F
  let G : Channel M Bool :=
    { p := fun m r => if r then p m else 1-p m
      nn := by
        intro m r
        cases r
        · exact sub_nonneg.mpr ((box m).2.trans (h m))
        · exact (l m).trans (box m).1
      rows := by intro m; simp }
  exact ⟨G,(bit_box _ _ _).mpr box,rfl⟩

def deltaBit (A : Kernel I (X × Bool) D) (i : I) (u v : ℝ) (x : X) :=
  A.p i (x,false) * u - A.p i (x,true) * v

def envelope (A : Kernel I (X × Bool) D) (i : I) (u v : ℝ) :=
  ∑ x, |deltaBit A i u v x|

theorem dot_complement (F : Channel Bool M) (p : M → ℝ) (z : Bool) :
    massDot (F.p z) p + miss (F.p z) p = 1 := by
  rw [massDot,miss,← sum_add_distrib]
  conv_rhs => rw [← F.rows z]
  exact sum_congr rfl fun _ _ => by ring

theorem redraw_delta (A : Kernel I (X × Bool) D) (F : Channel Bool M) (G : Channel M Bool)
    (i : I) (x : X) (r : Bool) :
    redraw A F G i (x,r) - A.p i (x,r) =
      (if r then (1:ℝ) else -1) * deltaBit A i (massDot (F.p false) (probOne G))
        (miss (F.p true) (probOne G)) x := by
  have h (z : Bool) : massDot (F.p z) (probOne G) + miss (F.p z) (probOne G) = 1 :=
    dot_complement F _ _
  cases r
  · simp only [redraw,Fintype.sum_bool,probZero,Bool.false_eq_true,↓reduceIte]
    change A.p i (x,true)*miss (F.p true) (probOne G) +
      A.p i (x,false)*miss (F.p false) (probOne G) - A.p i (x,false) = _
    unfold deltaBit
    rw [show miss (F.p false) (probOne G) = 1-massDot (F.p false) (probOne G) by linarith [h false]]
    ring
  · simp only [redraw,Fintype.sum_bool,↓reduceIte]
    change A.p i (x,true)*massDot (F.p true) (probOne G) +
      A.p i (x,false)*massDot (F.p false) (probOne G) - A.p i (x,true) = _
    unfold deltaBit
    rw [show massDot (F.p true) (probOne G) = 1-miss (F.p true) (probOne G) by linarith [h true]]
    ring

theorem binary_variation (A : Kernel I (X × Bool) D) (F : Channel Bool M) (G : Channel M Bool)
    (i : I) :
    variation (redraw A F G i) (A.p i) =
      envelope A i (massDot (F.p false) (probOne G)) (miss (F.p true) (probOne G)) := by
  unfold variation envelope
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simp only [Fintype.sum_bool,redraw_delta,↓reduceIte,Bool.false_eq_true,one_mul,neg_mul]
  let d := deltaBit A i (massDot (F.p false) (probOne G)) (miss (F.p true) (probOne G)) x
  change max d 0 + max (-d) 0 = |d|
  rcases le_total 0 d with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero,abs_of_nonneg h]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add,abs_of_nonpos h]

omit [Fintype M] in
theorem envelope_ray (A : Kernel I (X × Bool) D) (i : I) (u v : ℝ) {t : ℝ}
    (n : 0 ≤ t) (h : t ≤ 1) : envelope A i (t*u) (t*v) ≤ envelope A i u v := by
  apply sum_le_sum
  intro x _
  rw [show deltaBit A i (t*u) (t*v) x = t*deltaBit A i u v x by unfold deltaBit;ring,
      abs_mul,abs_of_nonneg n]
  exact mul_le_of_le_one_left (abs_nonneg _) h

def Ramp [LinearOrder M] (A : Kernel I (X × Bool) D) (F : Channel Bool M) (p : M → ℝ) :=
  Sweep (F.p false) (floorBit A F) (roofBit A F) p

theorem ramp_sparse [LinearOrder M] {A : Kernel I (X × Bool) D} {F : Channel Bool M}
    {p : M → ℝ} (s : Ramp A F p) (i j : M)
    (fi : 0 < p i ∧ p i < 1) (fj : 0 < p j ∧ p j < 1) : i = j := by
  have lo (m) : ¬(0 < floorBit A F m ∧ floorBit A F m < 1) := by
    unfold floorBit
    split <;> norm_num
  have hi (m) : ¬(0 < roofBit A F m ∧ roofBit A F m < 1) := by
    unfold roofBit
    split <;> norm_num
  rcases s with rfl | rfl | ⟨k,t,_,_,rfl⟩
  · exact False.elim (lo i fi)
  · unfold leftEnd at fi
    split at fi
    · exact False.elim (hi i fi)
    · exact False.elim (lo i fi)
  · have only (m) (e : 0 < pivotRule (floorBit A F) (roofBit A F) k t m ∧
        pivotRule (floorBit A F) (roofBit A F) k t m < 1) : m = k := by
      rcases lt_trichotomy m k with a|a|a
      · rw [pivot_prior _ _ _ a] at e
        exact False.elim (hi m e)
      · exact a
      rw [pivot_post _ _ _ a] at e
      exact False.elim (lo m e)
    exact (only i fi).trans (only j fj).symm

variable [Fintype I]

theorem binary_box (A : Kernel I (X × Bool) D) (ok : ∀ i, A.ok i)
    (F : Channel Bool M) (e : ℝ) :
    ContextMargin (freeGate X Bool D) (decoded A F Set.univ) {A} e ↔
      ∃ p, Between (floorBit A F) (roofBit A F) p ∧
        ∀ i, envelope A i (massDot (F.p false) p) (miss (F.p true) p) ≤ e := by
  rw [price_iff A ok]
  constructor
  · rintro ⟨G,h,le⟩
    exact ⟨_,(bit_box _ _ _).mp h,fun i => by rw [← binary_variation];exact le i⟩
  · rintro ⟨p,h,g⟩
    obtain ⟨G,hs,rfl⟩ := channel_from_box h
    exact ⟨G,hs,fun i => by rw [binary_variation];exact g i⟩

/-- Sort the admissible code rows by the likelihood ratio of the two old records.
Every feasible price is attained by a rule from a linear list of segments. -/
theorem binary_sweep [LinearOrder M] [Nonempty M]
    (A : Kernel I (X × Bool) D) (ok : ∀ i, A.ok i)
    (F : Channel Bool M) (order : OrderedOdds (F.p false) (F.p true)) (e : ℝ) :
    ContextMargin (freeGate X Bool D) (decoded A F Set.univ) {A} e ↔
      ∃ p, Ramp A F p ∧ Between (floorBit A F) (roofBit A F) p ∧
        ∀ i, envelope A i (massDot (F.p false) p) (miss (F.p true) p) ≤ e := by
  rw [binary_box A ok]
  constructor
  · rintro ⟨p,h,g⟩
    obtain ⟨nn,hi⟩ := bit_extremes A F
    obtain ⟨q,s,b,c,l,u,a,d⟩ := ray_witness (F.nn false) (F.nn true) nn h hi order
    refine ⟨q,s,b,fun i => ?_⟩
    rw [a,d]
    exact (envelope_ray A i _ _ l u).trans (g i)
  · rintro ⟨p,_,h,g⟩
    exact ⟨p,h,g⟩

end Seam

#print axioms Seam.probZero
#print axioms Seam.probOne_le
#print axioms Seam.bit_box
#print axioms Seam.bit_extremes
#print axioms Seam.channel_from_box
#print axioms Seam.dot_complement
#print axioms Seam.redraw_delta
#print axioms Seam.binary_variation
#print axioms Seam.envelope_ray
#print axioms Seam.ramp_sparse
#print axioms Seam.binary_box
#print axioms Seam.binary_sweep
