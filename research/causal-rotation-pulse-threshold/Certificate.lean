import Probe
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace LagROC

/-- The two lists consist of scalar offsets. Each list is fixed before the
    machine selects its sensor. The index here can be positive or negative. -/
def ea (a b dx dy i : ℝ) := i*((b-dy)-(a-dx)) - (a-dx)/2
def eb (a b dx dy i : ℝ) := i*((b-dy)-(a-dx)) + (a-dx)/2

theorem align (a b dx dy i : ℝ) :
    a+ea a b dx dy i = dx+eb a b dx dy i ∧
    b+ea a b dx dy i = dy+eb a b dx dy (i+1) := by
  unfold ea eb
  constructor <;> ring

theorem admissible {a b dx dy i u n σ : ℝ}
    (c : |a-dx| ≤ 2*u) (h : |(b-dy)-(a-dx)| ≤ 3*u)
    (hi : |i| ≤ n) (hs : n*(3*u)+u ≤ σ) :
    |ea a b dx dy i| ≤ σ ∧ |eb a b dx dy i| ≤ σ := by
  let z := i*((b-dy)-(a-dx))
  have t : |z| ≤ n*(3*u) := by
    unfold z
    rw [abs_mul]
    exact mul_le_mul hi h (abs_nonneg _) ((abs_nonneg i).trans hi)
  have d := abs_le.mp c
  have q := abs_le.mp t
  change |z-(a-dx)/2| ≤ σ ∧ |z+(a-dx)/2| ≤ σ
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem clearance {w R δ : ℝ}
    (low : 21/100 ≤ w) (_hi : w ≤ 22/100)
    (r : R ≤ 13/1000) (e : 0 ≤ δ) (c : (1+w)/100+δ < R) :
    (1+w)/100 < (1-δ)*min R (w/16) := by
  rw [min_eq_left (by linarith : R ≤ w/16)]
  nlinarith [mul_nonneg e (show 0 ≤ 1-R by linarith)]

theorem close_ratio {w N v δ : ℝ}
    (low : 21/100 ≤ w) (hi : w ≤ 22/100) (hn : 458 ≤ N)
    (slope : w*v*N = 99/100) (e : 0 ≤ δ) (c : δ < w*(v-1/100)) :
    (1+w)/100 < (1-δ)*min (1-99/100+w*v) (w/16) := by
  apply clearance low hi _ e (by linarith)
  have p : 0 ≤ w*v := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h.le (show 0 ≤ N by linarith)]
  nlinarith [mul_nonneg p (sub_nonneg.mpr hn)]

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
theorem coarse :
    let t : ℝ := 988/1000
    let w := 1/(360*t^359)
    21/100 ≤ w ∧ w ≤ 22/100 ∧
    (1+w)/100 < (1-3/(5*4^2-2))*min (1-t+t/360) (w/16) := by
  dsimp only
  norm_num [min_def]

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
theorem fine :
    let t : ℝ := 99/100
    let w := 1/(458*t^457)
    21/100 ≤ w ∧ w ≤ 22/100 ∧
    (1+w)/100 < (1-3/(5*4^6-2))*min (1-t+t/458) (w/16) := by
  dsimp only
  norm_num [min_def]

theorem tiny {z : ℝ} (p : prob z) {k a : ℕ} (hk : 1 ≤ k) (h : a+k ≤ 48) :
    1/20 ≤ 1-z^k+1*z^(a+k) := by
  have hz : z^k ≤ z := by simpa using pow_le_pow_of_le_one p.1 p.2 hk
  rcases le_total z (19/20) with l|l
  · linarith [pow_nonneg p.1 (a+k)]
  · have g : (19/20:ℝ)^48 ≤ z^(a+k) :=
      (pow_le_pow_left₀ (by norm_num) l _).trans (pow_le_pow_of_le_one p.1 p.2 h)
    linarith [show (1/20:ℝ) ≤ (19/20:ℝ)^48 by norm_num,p.2]

/-- Combined algebraic certificate. The inputs m and the matched hypotheses
    encode the two finite lists of legal scalar tests, including either
    sensor and mixtures selected from the current state. -/
theorem certificate (f g H : Map) {a k s : ℕ} {x w c m c₁ c₀ : ℝ}
    (px : prob x) (ha : Even a) (hk : 1 ≤ k) (hw : prob w) (h4 : w ≤ 1/4)
    (hc : 0 < c) (hm : 0 ≤ m) (hs : a+k ≤ s)
    (slope : w*s*c^s = k*c^k)
    (hy : 1-c^k+w*c^s ≤ w/2)
    (margin : (1+w)/100 < m*min (1-c^k+w*c^s) (w/16))
    (pe : prob (early f g H a k x)) (pl : prob (late f g H a k x))
    (r₁ : matched m (w*early f g H a k x) (late f g H a k x) c₁)
    (r₀ : matched m (w*(1-early f g H a k x)) (1-late f g H a k x) c₀) :
    (1+w)/100 < c₁+c₀ := by
  apply margin.trans_le
  exact row_and_probe f g H px ha hk hw h4 hy hm
    (fun _ p => tangent p hc hk (by omega) hs hw.1 slope) pe pl r₁ r₀

#print axioms align
#print axioms admissible
#print axioms clearance
#print axioms close_ratio
#print axioms coarse
#print axioms fine
#print axioms tiny
#print axioms certificate

end LagROC
