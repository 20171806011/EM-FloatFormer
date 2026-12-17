import Std

/- Core interval and cost certificates on an unrestricted exact common scale.
   All integer quantities may be multiplied by an arbitrary common denominator.
   This file does not postulate an optimal-protocol oracle or candidate-chain lemma. -/
namespace TwoShot

def excess (a e : Int) := max (a-e) 0

/-- One common report for the ENTIRE selected chain on a flipping axis, not
just separately compatible reports for consecutive worlds. The bias before
the flip is in [lo,p]; afterward it is in [q,hi]. -/
theorem chainFlipReport (a e lo p q hi : Int)
    (ha : 0 ≤ a) (hlp : lo ≤ p) (hpq : p ≤ q) (hqh : q ≤ hi)
    (hspan : hi-lo ≤ 2*e) (hjump : 2*excess a e ≤ q-p) :
    ∃ y : Int,
      (∀ z : Int, lo ≤ z → z ≤ p → -e ≤ y-(a+z) ∧ y-(a+z) ≤ e) ∧
      (∀ z : Int, q ≤ z → z ≤ hi → -e ≤ y-(-a+z) ∧ y-(-a+z) ≤ e) := by
  refine ⟨max (a+p) (-a+hi)-e, ?_, ?_⟩ <;> intro z hz hz'
  all_goals
    simp only [excess, Int.max_def] at *
    split at hjump <;> split <;> omega

theorem chainUnchangedReport (v e lo hi : Int) (hspan : hi-lo ≤ 2*e) :
    ∃ y : Int, ∀ z : Int, lo ≤ z → z ≤ hi → -e ≤ y-(v+z) ∧ y-(v+z) ≤ e := by
  exact ⟨v+hi-e, by intro z h h'; omega⟩

/-- First-shot lower bound: sum the excesses of the smallest j strong axes.
The remaining m-j terms each exceed their average; the denominator is cleared. -/
theorem sortedBudget (m j b sum total hi : Int)
    (hjm : j ≤ m) (hj : 0 < j) (hc : b < sum)
    (hmax : sum ≤ j*hi) (hrest : sum + (m-j)*hi ≤ total) :
    m*b < j*total := by
  have h1 := Int.mul_le_mul_of_nonneg_left hrest (Int.le_of_lt hj)
  have h2 := Int.mul_le_mul_of_nonneg_left hmax (show 0 ≤ m-j by omega)
  have h3 := Int.mul_lt_mul_of_pos_left hc (show 0 < m by omega)
  rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm j (m-j), Int.mul_assoc] at h1
  rw [Int.sub_mul] at h2
  omega

/-- The weak-axis discount never improves the overall lower bound after
those axes must all be settled in the common second shot. j=k+1. -/
theorem weakAdjustment (e b w j : Int)
    (hw : 0 ≤ w) (hb : 0 ≤ b) (hj : 1 ≤ j) :
    j*(w*e)+w*b ≤ j*(w*(e+b)) := by
  rw [Int.mul_add w, Int.mul_add]
  have h := Int.mul_le_mul_of_nonneg_right hj (Int.mul_nonneg hw hb)
  rw [Int.one_mul] at h
  omega

/-- Strict corrections are required on EVERY member of a singleton chain.
Below threshold even the other coordinates of a shot do not reveal the
difference. e1 is the flipped-axis radius, e2 the least other one. -/
theorem singleEdgeOverlap (a e1 e2 b : Int)
    (ha : 0 ≤ a) (he1 : 0 ≤ e1) (hm : a ≤ e1+min b e2)
    (hb : 0 ≤ b) (he2 : 0 ≤ e2) :
    ∃ d : Int, 0 ≤ d ∧ d ≤ b ∧ d ≤ e2 ∧ -e1 ≤ a-d ∧ a-d ≤ e1 := by
  refine ⟨max (a-e1) 0, ?_⟩
  simp only [Int.max_def, Int.min_def] at *
  split at hm <;> split <;> omega

/-- Conversely, subtracting shared reports for a flipped sign and an
unchanged axis bounds the bias difference and proves necessity. -/
theorem singleEdgeOnlyIf (a e1 e2 b y z p q v : Int)
    (hp : -b ≤ p) (hq : q ≤ b)
    (hy1 : -e1 ≤ y-(a+p)) (hy2 : y-(-a+q) ≤ e1)
    (hz1 : z-(v+p) ≤ e2) (hz2 : -e2 ≤ z-(v+q)) :
    a ≤ e1 + min b e2 := by
  simp only [Int.min_def]; split <;> omega

/-- Unequal channels: subject to the three individual/pair caps, choose
a single legal common bias that places both outputs at zero. u,v are signed. -/
theorem zeroCommon (u v e1 e2 b : Int) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (hb : 0 ≤ b)
    (h1 : -(e1+b) ≤ u ∧ u ≤ e1+b) (h2 : -(e2+b) ≤ v ∧ v ≤ e2+b)
    (h12 : -(e1+e2) ≤ u-v ∧ u-v ≤ e1+e2) :
    ∃ z : Int, -b ≤ z ∧ z ≤ b ∧ -e1 ≤ u+z ∧ u+z ≤ e1 ∧
      -e2 ≤ v+z ∧ v+z ≤ e2 := by
  refine ⟨max (-b) (max (-u-e1) (-v-e2)), ?_⟩
  simp only [Int.max_def]; repeat' split <;> omega

/-- Unequal gain preliminary cap: no more than the cheaper price has been
spent in this shot; physical half gaps U,V come from the respective gains. -/
theorem cheapSum (p q k l c cap : Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hs : p+q ≤ c)
    (hc1 : k*c ≤ cap) (hc2 : l*c ≤ cap) :
    k*p + l*q ≤ cap := by
  by_cases h : k ≤ l
  · have hh := Int.mul_le_mul_of_nonneg_right h hp
    have hh' := Int.mul_le_mul_of_nonneg_left hs hl
    rw [Int.mul_add] at hh'; omega
  · have hh := Int.mul_le_mul_of_nonneg_right (show l ≤ k by omega) hq
    have hh' := Int.mul_le_mul_of_nonneg_left hs hk
    rw [Int.mul_add] at hh'; omega

/-- Uniform-pilot transition to a new compatible sign word consumes at
least 2(a-e) of the admissible increasing bias span. -/
theorem switchGap (a e y p q : Int)
    (h1 : -e ≤ y-(a+p)) (h2 : y-(-a+q) ≤ e) : 2*(a-e) ≤ q-p := by omega

/-- A correctly ordered list of bias witnesses for distinct words can have
at most k transitions if (k+1)d>b, where d=a-e>0. -/
theorem chainCard (l k d b : Int) (hd : 0 < d)
    (ht : (k+1)*d > b) (hc : l*d ≤ b) : l ≤ k := by
  by_cases h : l ≤ k
  · exact h
  · have hh := Int.mul_le_mul_of_nonneg_right (show k+1 ≤ l by omega) (Int.le_of_lt hd)
    omega

/-- Finite or infinite index types: under the chain's explicit per-coordinate
before/after time bands, ONE complete vector fits ALL worlds, including
axes outside the flip set. This is not merely edgewise overlap. -/
theorem chainFullReport {I W : Type} (a : I → Int) (z : W → Int)
    (flipped : I → W → Bool) (lo hi e : Int) (hspan : hi-lo ≤ 2*e)
    (ha : ∀ i, 0 ≤ a i) (hz : ∀ w, lo ≤ z w ∧ z w ≤ hi)
    (bands : ∀ i, (∀ w, flipped i w = false) ∨ ∃ p q : Int,
      lo ≤ p ∧ p ≤ q ∧ q ≤ hi ∧ 2*excess (a i) e ≤ q-p ∧
      (∀ w, flipped i w = false → z w ≤ p) ∧
      (∀ w, flipped i w = true → q ≤ z w)) :
    ∃ y : I → Int, ∀ i w, let u := if flipped i w then -(a i) else a i;
      -e ≤ y i-(u+z w) ∧ y i-(u+z w) ≤ e := by
  have per : ∀ i, ∃ v : Int, ∀ w, let u := if flipped i w then -(a i) else a i;
      -e ≤ v-(u+z w) ∧ v-(u+z w) ≤ e := by
    intro i
    cases bands i with
    | inl h =>
      obtain ⟨v,hv⟩ := chainUnchangedReport (a i) e lo hi hspan
      refine ⟨v, ?_⟩
      intro w
      simpa only [h w, Bool.false_eq_true, if_false] using hv (z w) (hz w).1 (hz w).2
    | inr h =>
      obtain ⟨p,q,hlp,hpq,hqh,hjump,hbefore,hafter⟩ := h
      obtain ⟨v,pre,post⟩ := chainFlipReport (a i) e lo p q hi (ha i) hlp hpq hqh hspan hjump
      refine ⟨v, fun w => ?_⟩
      cases hw : flipped i w with
      | false => simpa only [hw, Bool.false_eq_true, if_false]
          using pre (z w) (hz w).1 (hbefore w hw)
      | true => simpa only [hw, if_true] using post (z w) (hafter w hw) (hz w).2
  exact ⟨fun i => Classical.choose (per i), fun i w => Classical.choose_spec (per i) w⟩

/-- Once a common zero path encounters a shot dearer than the cheaper
axis, one edge remains viable in this shot and no later shot can afford
that edge's price. x and y are this shot's two costs. -/
theorem expensiveForcesPair (x y remaining c1 c2 : Int)
    (hx : 0 ≤ x) (hr : 0 ≤ remaining)
    (hcost : x+y+remaining ≤ c1+c2) (hfirst : c1 < x+y) :
    (y ≤ c2 ∧ remaining < c2) ∨ (x ≤ c1 ∧ remaining < c1) := by
  omega

end TwoShot

#print axioms TwoShot.chainFlipReport
#print axioms TwoShot.chainUnchangedReport
#print axioms TwoShot.sortedBudget
#print axioms TwoShot.weakAdjustment
#print axioms TwoShot.singleEdgeOverlap
#print axioms TwoShot.singleEdgeOnlyIf
#print axioms TwoShot.zeroCommon
#print axioms TwoShot.cheapSum
#print axioms TwoShot.switchGap
#print axioms TwoShot.chainCard

#print axioms TwoShot.chainFullReport
#print axioms TwoShot.expensiveForcesPair
