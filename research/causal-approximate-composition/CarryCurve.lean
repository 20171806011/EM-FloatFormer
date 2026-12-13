import CarryLaw

open Finset
open scoped Classical
noncomputable section
namespace Carry

structure Sample (I : Type) [Fintype I] where
  w : Law I
  x : I → ℝ
  nn : ∀ i, 0 ≤ x i

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def mean (U : Sample I) := value U.w U.x
def curve (V : Sample J) (x : ℝ) := value V.w (fun j => min x (V.x j))
def cross (U : Sample I) (V : Sample J) := value U.w (fun i => curve V (U.x i))
def change (U : Sample I) (V : Sample J) (W : Sample K) :=
  value U.w (fun i => pp (curve V (U.x i) - curve W (U.x i)))

theorem curve_low (V : Sample J) {x : ℝ} (nx : 0 ≤ x) : 0 ≤ curve V x :=
  val_nonneg V.w fun j => le_min nx (V.nn j)

theorem curve_high (V : Sample J) (x : ℝ) : curve V x ≤ x :=
  val_le V.w fun _ => min_le_left _ _

theorem curve_mean (V : Sample J) (x : ℝ) : curve V x ≤ mean V :=
  val_mono V.w fun _ => min_le_right _ _

theorem scale_min {x y z : ℝ} (nx : 0 ≤ x) (nz : 0 ≤ z) (le : x ≤ y) :
    x * min y z ≤ y * min x z := by
  rcases le_total x z with g | g
  · rw [min_eq_left g,mul_comm y]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) nx
  · rw [min_eq_right g,min_eq_right (g.trans le)]
    exact mul_le_mul_of_nonneg_right le nz

theorem curve_ratio (V : Sample J) {x y : ℝ} (nx : 0 ≤ x) (le : x ≤ y) :
    x * curve V y ≤ y * curve V x := by
  unfold curve
  rw [← val_mul,← val_mul]
  exact val_mono V.w fun j => scale_min nx (V.nn j) le

theorem curve_mono (V : Sample J) {x y : ℝ} (h : x ≤ y) :
    curve V x ≤ curve V y :=
  val_mono V.w fun _ => min_le_min h le_rfl

theorem mean_low (U : Sample I) : 0 ≤ mean U := val_nonneg _ U.nn

theorem cross_swap (U : Sample I) (V : Sample J) : cross U V = cross V U := by
  unfold cross curve
  rw [val_comm]
  simp [min_comm]

theorem cross_low (U : Sample I) (V : Sample J) : 0 ≤ cross U V :=
  val_nonneg U.w fun i => curve_low V (U.nn i)

theorem cross_cap (U : Sample I) (V : Sample J) : cross U V ≤ mean U :=
  val_mono U.w fun _ => curve_high _ _

theorem change_low (U : Sample I) (V : Sample J) (W : Sample K) :
    0 ≤ change U V W := val_nonneg U.w fun _ => pp_nonneg _

theorem change_split (U : Sample I) (V : Sample J) (W : Sample K) :
    change U V W = cross U V -
      value U.w (fun i => min (curve V (U.x i)) (curve W (U.x i))) := by
  simp only [change,pp_minus,val_sub,cross]

theorem change_diff (U : Sample I) (V : Sample J) (W : Sample K) :
    change U V W - change U W V = cross U V - cross U W := by
  rw [change_split, change_split U W V]
  simp only [min_comm (curve W _)]
  ring

theorem change_cap (U : Sample I) (V : Sample J) (W : Sample K) :
    change U V W ≤ cross U V := by
  rw [change_split]
  exact sub_le_self _ (val_nonneg _ fun i =>
    le_min (curve_low V (U.nn i)) (curve_low W (U.nn i)))

/-- Two concave truncated moments can be compared without dividing by an
observation. This also covers the atoms at zero. -/
theorem paired_min (V : Sample J) (W : Sample K) {x y : ℝ}
    (nx : 0 ≤ x) (ny : 0 ≤ y) (ord : x ≤ y) :
    curve V x * curve W y + curve V y * curve W x ≤
      y * min (curve V x) (curve W x) + x * min (curve V y) (curve W y) := by
  have vx := curve_low V nx
  have wx := curve_low W nx
  have vy := curve_low V ny
  have wy := curve_low W ny
  have v := curve_ratio V nx ord
  have w := curve_ratio W nx ord
  rcases le_total (curve V x) (curve W x) with a | a <;>
    rcases le_total (curve V y) (curve W y) with b | b
  · rw [min_eq_left a, min_eq_left b]
    exact add_le_add (by rw [mul_comm y]; exact mul_le_mul_of_nonneg_left (curve_high W _) vx)
      (by rw [mul_comm x]; exact mul_le_mul_of_nonneg_left (curve_high W _) vy)
  · rw [min_eq_left a,min_eq_right b,add_comm]
    exact add_le_add (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_right (curve_high W x) vy).trans v) (mul_le_mul_of_nonneg_right (curve_high V x) wy)
  · rw [min_eq_right a,min_eq_left b]
    exact add_le_add ((mul_le_mul_of_nonneg_right (curve_high V _) wy).trans w)
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (curve_high W _) vy)
  · rw [min_eq_right a,min_eq_right b,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right (curve_high V _) wx)
      (mul_le_mul_of_nonneg_right (curve_high V _) wy)

theorem moment_pair (U : Sample I) (V : Sample J) (W : Sample K) :
    cross U V * cross U W ≤ mean U *
      value U.w (fun i => min (curve V (U.x i)) (curve W (U.x i))) := by
  let f := fun i => curve V (U.x i)
  let g := fun i => curve W (U.x i)
  let z := fun i => min (f i) (g i)
  have row (i j : I) :
      f i*g j + g i*f j ≤ z i*U.x j + U.x i*z j := by
    rcases le_total (U.x i) (U.x j) with h | h
    · simpa only [f,g,z,mul_comm (g i),mul_comm (min _ _) (U.x j)]
        using paired_min V W (U.nn i) (U.nn j) h
    · have r := paired_min V W (U.nn j) (U.nn i) h
      unfold z f g
      linarith only [r]
  have point (i : I) := val_mono U.w (row i)
  simp only [val_add,val_mul] at point
  have both := val_mono U.w point
  have right_mul (a : ℝ) (b : I → ℝ) :
      value U.w (fun i => b i*a) = a*value U.w b := by
    simp only [mul_comm _ a,val_mul]
  simp only [val_add,right_mul] at both
  change value U.w f * value U.w g ≤ value U.w U.x * value U.w z
  linarith only [both]

/-- The gain and the reverse gain on one sign satisfy one weighted inequality. -/
theorem side_bound (U : Sample I) (V : Sample J) (W : Sample K) :
    (mean U - cross U V) * change U V W + cross U V * change U W V ≤
      cross U V * (mean U - cross U V) := by
  have h := moment_pair U V W
  have e := change_diff U V W
  rw [show value U.w (fun i => min (curve V (U.x i)) (curve W (U.x i))) =
        cross U V - change U V W from by rw [change_split];ring] at h
  linarith only [h,congrArg (fun t => cross U V * t) e]

end Carry

#print axioms Carry.curve_low
#print axioms Carry.curve_high
#print axioms Carry.curve_mean
#print axioms Carry.scale_min
#print axioms Carry.curve_ratio
#print axioms Carry.curve_mono
#print axioms Carry.mean_low
#print axioms Carry.cross_swap
#print axioms Carry.cross_low
#print axioms Carry.cross_cap
#print axioms Carry.change_low
#print axioms Carry.change_split
#print axioms Carry.change_diff
#print axioms Carry.change_cap
#print axioms Carry.paired_min
#print axioms Carry.moment_pair
#print axioms Carry.side_bound
