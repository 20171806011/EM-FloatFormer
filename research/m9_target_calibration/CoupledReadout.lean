module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single U5 prior-averaged target, with possibly correlated observation
rows. S is its modeled observation covariance, g its target cross-covariance.
Weights are real and constrained to [0,1]. -/
namespace M9.Coupled
open scoped BigOperators
public noncomputable section
variable {J : Type*} [Fintype J]

def dot (u v : J → ℝ) := ∑ i, u i * v i
def mv (S : J → J → ℝ) (v : J → ℝ) := fun i => dot (S i) v
def bil (S : J → J → ℝ) (u v : J → ℝ) := dot u (mv S v)
def PSD (S : J → J → ℝ) := ∀ w, 0 ≤ bil S w w
def Box (w : J → ℝ) := ∀ i, 0 ≤ w i ∧ w i ≤ 1
def corner (r : J → ℝ) := fun i => (r i : ℂ)
def readout (w : J → ℝ) (z : J → ℂ) := ∑ i, (w i : ℂ) * z i

theorem product_support (w r : J → ℝ) (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) :
    (∀ z, (∀ i, ‖z i‖ ≤ r i) → ‖readout w z‖ ≤ dot w r) ∧
    (∀ i, ‖corner r i‖ ≤ r i) ∧ readout w (corner r) = (dot w r : ℂ) := by
  constructor
  · intro z hz
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (hz i) (hw i)
  · constructor
    · intro i
      simp [corner, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr i)]
    · simp [readout, corner, dot]

def effect (S : J → J → ℝ) (g r w : J → ℝ) (T : ℝ) :=
  bil S w w + (dot w r)^2 - 2 * dot w g + 2*T*dot w r

/-- The zero-feedback predictor faces precisely the same target bias t. -/
def sameBias (S : J → J → ℝ) (g w : J → ℝ) (z : J → ℂ) (t : ℂ) :=
  bil S w w - 2 * dot w g + ‖readout w z - t‖^2 - ‖t‖^2

/-- The target cap may depend on the full calibration disturbance. Only its
upper bound and its value at the product corner are required for exactness. -/
theorem worst_same_bias (S : J → J → ℝ) (g r w : J → ℝ) (T : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (hT : 0 ≤ T)
    (cap : (J → ℂ) → ℝ) (bound : ∀ z, (∀ i, ‖z i‖ ≤ r i) → cap z ≤ T)
    (full : cap (corner r) = T) :
    (∀ z t, (∀ i, ‖z i‖ ≤ r i) → ‖t‖ ≤ cap z → sameBias S g w z t ≤ effect S g r w T) ∧
    ((∀ i, ‖corner r i‖ ≤ r i) ∧ ‖(-(T : ℂ))‖ ≤ cap (corner r) ∧
      sameBias S g w (corner r) (-(T : ℂ)) = effect S g r w T) := by
  obtain ⟨hs, hcorner, he⟩ := product_support w r hw hr
  have hpos : 0 ≤ dot w r := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hr i))
  constructor
  · intro z t hz ht
    have hb := ht.trans (bound z hz)
    have h := (norm_sub_le (readout w z) t).trans (add_le_add (hs z hz) (le_refl ‖t‖))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    unfold sameBias effect
    nlinarith only [hsq, mul_le_mul_of_nonneg_left hb hpos]
  · refine ⟨hcorner, ?_, ?_⟩
    · simp [full, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT]
    · unfold sameBias effect
      rw [he, sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg hpos hT), norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hT]
      ring

theorem signed_worst_same_bias (S : J → J → ℝ) (g r w : J → ℝ) (T : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (hT : 0 ≤ T) :
    (∀ (z : J → ℝ) (t : ℝ), (∀ i, |z i| ≤ r i) → |t| ≤ T →
      sameBias S g w (corner z) (t : ℂ) ≤ effect S g r w T) ∧
    sameBias S g w (corner r) (-(T : ℂ)) = effect S g r w T := by
  obtain ⟨hb, _, _, he⟩ := worst_same_bias S g r w T hw hr hT (fun _ => T)
    (fun _ _ => le_rfl) rfl
  refine ⟨fun z t hz ht => hb _ _ ?_ ?_, he⟩
  · simpa only [corner, Complex.norm_real, Real.norm_eq_abs] using hz
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using ht

def normCap (L : ℝ) (z : J → ℂ) := L*Real.sqrt (∑ i, ‖z i‖^2)

/-- The original U5 coupling applied to the calibrated residual. The aligned
product corner also maximizes its Euclidean norm and hence the target cap. -/
theorem coupled_cap (r : J → ℝ) (L : ℝ) (hr : ∀ i, 0 ≤ r i) (hL : 0 ≤ L) :
    (∀ z, (∀ i, ‖z i‖ ≤ r i) → normCap L z ≤ L*Real.sqrt (∑ i, (r i)^2)) ∧
    normCap L (corner r) = L*Real.sqrt (∑ i, (r i)^2) := by
  constructor
  · intro z hz
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.sum_le_sum
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hz i) 2))) hL
  · simp [normCap, corner, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr _)]

def axis [DecidableEq J] (j : J) (a : ℝ) := fun i => if i = j then a else 0

theorem axis_effect [DecidableEq J] (S : J → J → ℝ) (g r : J → ℝ) (T a : ℝ) (j : J) :
    effect S g r (axis j a) T =
    (S j j + (r j)^2)*a^2 - 2*(g j - T*r j)*a := by
  simp [effect, axis, dot, bil, mv, ite_mul, mul_ite]
  ring

theorem strict_gate (S : J → J → ℝ) (g r : J → ℝ) (T : ℝ) (hs : PSD S) :
    (∃ w, Box w ∧ effect S g r w T < 0) ↔ ∃ j, T*r j < g j := by
  classical
  constructor
  · rintro ⟨w, hw, hneg⟩
    by_contra! h
    have hsum : dot w g ≤ T*dot w r := by
      unfold dot
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => by
        simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (h i) (hw i).1)
    unfold effect at hneg
    nlinarith only [hs w, sq_nonneg (dot w r), hsum, hneg]
  · rintro ⟨j, hj⟩
    let A := S j j + (r j)^2
    let d := g j - T*r j
    have hd : 0 < d := sub_pos.mpr hj
    let den := |A| + d + 1
    have hden : 0 < den := by dsimp [den]; linarith [abs_nonneg A]
    let a := d/den
    have ha : 0 < a := div_pos hd hden
    have ha1 : a ≤ 1 := (div_le_one hden).mpr (by dsimp [den]; linarith [abs_nonneg A])
    refine ⟨axis j a, fun i => ?_, ?_⟩
    · by_cases h : i = j <;> simp [axis, h, ha.le, ha1]
    · rw [axis_effect]
      change A*a^2 - 2*d*a < 0
      have hA : A < den := by dsimp [den]; linarith [le_abs_self A]
      have hx : a * den = d := div_mul_cancel₀ d (ne_of_gt hden)
      have hy : A * a < d := by nlinarith only [mul_lt_mul_of_pos_left hA ha, hx]
      nlinarith only [mul_lt_mul_of_pos_right hy ha, mul_pos hd ha]

private theorem bil_symm (S : J → J → ℝ) (hs : ∀ i j, S i j = S j i) (u v : J → ℝ) :
    bil S u v = bil S v u := by
  simp only [bil, mv, dot, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i]
  ring

private theorem dot_add_left (a b v : J → ℝ) :
    dot (fun i => a i + b i) v = dot a v + dot b v := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private theorem bil_add_left (S : J → J → ℝ) (a b v : J → ℝ) :
    bil S (fun i => a i + b i) v = bil S a v + bil S b v :=
  dot_add_left _ _ _

/-- Half the gradient of the exact worst-case excess, in the positive orthant. -/
def grad (S : J → J → ℝ) (g r w : J → ℝ) (T : ℝ) :=
  fun i => mv S w i + r i*(dot w r + T) - g i

private theorem dot_grad (S : J → J → ℝ) (g r w d : J → ℝ) (T : ℝ) :
    dot d (grad S g r w T) = bil S d w + dot d r * (dot w r + T) - dot d g := by
  change (∑ i, d i*(mv S w i + r i*(dot w r+T) - g i)) =
    (∑ i, d i*mv S w i) + (∑ i, d i*r i)*(dot w r + T) - ∑ i, d i*g i
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem excess_expansion (S : J → J → ℝ) (sym : ∀ i j, S i j = S j i)
    (g r w d : J → ℝ) (T : ℝ) :
    effect S g r (fun i => w i+d i) T - effect S g r w T =
      bil S d d + (dot d r)^2 + 2*dot d (grad S g r w T) := by
  let v := fun i => w i + d i
  have h₁ : bil S w v = bil S w w + bil S d w := by
    rw [bil_symm S sym w v, show bil S v w = _ from bil_add_left S w d w]
  have h₂ : bil S d v = bil S d w + bil S d d := by
    rw [bil_symm S sym d v, show bil S v d = _ from bil_add_left S w d d, bil_symm S sym w d]
  unfold effect
  rw [bil_add_left, h₁, h₂, dot_add_left, dot_add_left, dot_grad]
  ring

/-- Per-coordinate optimality certificate for a box-constrained quadratic:
the lower-face gradient points up, the upper-face gradient points down,
and each free coordinate solves the coupled normal equation. -/
def Active (w h : J → ℝ) := ∀ i,
  (w i = 0 ∧ 0 ≤ h i) ∨ h i = 0 ∨ (w i = 1 ∧ h i ≤ 0)

private theorem small_step (A d room : ℝ) (hd : 0 < d) (hr : 0 < room) :
    ∃ t, 0 < t ∧ t ≤ room ∧ A*t^2 - 2*d*t < 0 := by
  have den : 0 < |A| + 1 := by linarith [abs_nonneg A]
  let t := min room (d / (|A| + 1))
  have ht : 0 < t := lt_min hr (div_pos hd den)
  have hb : t*(|A|+1) ≤ d := (le_div_iff₀ den).mp (min_le_right _ _)
  have hA : A*t < d := by
    nlinarith only [ht, hb, mul_le_mul_of_nonneg_right (le_abs_self A) ht.le]
  exact ⟨t, ht, min_le_left _ _, by
    nlinarith only [mul_lt_mul_of_pos_right hA ht, mul_pos hd ht]⟩

private theorem axis_variation [DecidableEq J] (S : J → J → ℝ)
    (sym : ∀ i j, S i j = S j i) (g r w : J → ℝ) (T t : ℝ) (j : J) :
    effect S g r (fun i => w i + axis j t i) T - effect S g r w T =
      (S j j + (r j)^2)*t^2 + 2*t*grad S g r w T j := by
  rw [excess_expansion S sym]
  simp [dot, bil, mv, axis, ite_mul, mul_ite]
  ring

theorem active_necessary (S : J → J → ℝ) (sym : ∀ i j, S i j = S j i)
    (g r w : J → ℝ) (T : ℝ) (hw : Box w)
    (hm : ∀ v, Box v → effect S g r w T ≤ effect S g r v T) :
    Active w (grad S g r w T) := by
  classical
  intro j
  have up (hroom : w j < 1) : 0 ≤ grad S g r w T j := by
    by_contra! h
    obtain ⟨t, ht, hl, hb⟩ := small_step (S j j+(r j)^2) _ _ (neg_pos.mpr h) (sub_pos.mpr hroom)
    have hv : Box (fun i => w i + axis j t i) := by
      intro i
      by_cases h : i = j
      · subst i
        simp [axis]
        exact ⟨add_nonneg (hw j).1 ht.le, by linarith⟩
      · simpa [axis, h] using hw i
    have he := axis_variation S sym g r w T t j
    nlinarith only [hb, he, hm _ hv]
  have down (hroom : 0 < w j) : grad S g r w T j ≤ 0 := by
    by_contra! h
    obtain ⟨t, ht, hl, hb⟩ := small_step (S j j+(r j)^2) _ _ h hroom
    have hv : Box (fun i => w i + axis j (-t) i) := by
      intro i
      by_cases h : i = j
      · subst i
        simp [axis]
        exact ⟨by linarith, by linarith [(hw j).2]⟩
      · simpa [axis, h] using hw i
    have he := axis_variation S sym g r w T (-t) j
    nlinarith only [hb, he, hm _ hv]
  by_cases lower : w j = 0
  · exact Or.inl ⟨lower, up (by rw [lower]; exact zero_lt_one)⟩
  by_cases upper : w j = 1
  · exact Or.inr (Or.inr ⟨upper, down ((hw j).1.lt_of_ne (Ne.symm lower))⟩)
  exact Or.inr (Or.inl (le_antisymm (down ((hw j).1.lt_of_ne (Ne.symm lower)))
    (up ((hw j).2.lt_of_ne upper))))

theorem active_minimax (S : J → J → ℝ) (sym : ∀ i j, S i j = S j i) (psd : PSD S)
    (g r w : J → ℝ) (T : ℝ) (hw : Box w) (cert : Active w (grad S g r w T)) :
    (Box w ∧ ∀ v, Box v → effect S g r w T ≤ effect S g r v T) ∧
    effect S g r w T = -(bil S w w + (dot w r)^2) + 2*dot w (grad S g r w T) := by
  refine ⟨⟨hw, ?_⟩, ?_⟩
  · intro v hv
    let d := fun i => v i - w i
    have hdot : 0 ≤ dot d (grad S g r w T) := by
      apply Finset.sum_nonneg
      intro i _
      change 0 ≤ (v i - w i)*_
      rcases cert i with ⟨h, h'⟩ | h | ⟨h, h'⟩
      · rw [h, sub_zero]
        exact mul_nonneg (hv i).1 h'
      · rw [h, mul_zero]
      · rw [h]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hv i).2) h'
    have he := excess_expansion S sym g r w d T
    have eqv : (fun i => w i + d i) = v := funext (fun i => by dsimp [d]; ring)
    rw [eqv] at he
    linarith only [he, hdot, psd d, sq_nonneg (dot d r)]
  · rw [dot_grad]
    unfold effect
    ring

theorem minimizer_iff_active (S : J → J → ℝ) (sym : ∀ i j, S i j = S j i)
    (psd : PSD S) (g r w : J → ℝ) (T : ℝ) (hw : Box w) :
    (∀ v, Box v → effect S g r w T ≤ effect S g r v T) ↔ Active w (grad S g r w T) :=
  ⟨active_necessary S sym g r w T hw, fun cert => (active_minimax S sym psd g r w T hw cert).1.2⟩

theorem normal_equations_value (S : J → J → ℝ) (sym : ∀ i j, S i j = S j i)
    (psd : PSD S) (g r w : J → ℝ) (T : ℝ) (hw : Box w)
    (stationary : ∀ i, grad S g r w T i = 0) :
    (∀ v, Box v → effect S g r w T ≤ effect S g r v T) ∧
    effect S g r w T = -(bil S w w + (dot w r)^2) := by
  obtain ⟨⟨_, h⟩, hv⟩ := active_minimax S sym psd g r w T hw
    (fun i => Or.inr (Or.inl (stationary i)))
  exact ⟨h, by simpa [dot, stationary] using hv⟩

theorem minimizer_exists (S : J → J → ℝ) (g r : J → ℝ) (T : ℝ) :
    ∃ w, Box w ∧ ∀ v, Box v → effect S g r w T ≤ effect S g r v T := by
  let K := Set.Icc (fun _ : J => (0 : ℝ)) (fun _ => 1)
  have hn : K.Nonempty := ⟨fun _ => 0, (fun _ => le_rfl), (fun _ => zero_le_one)⟩
  have hc : Continuous (fun w => effect S g r w T) := by
    unfold effect bil mv dot
    fun_prop
  obtain ⟨w, hw, hm⟩ := isCompact_Icc.exists_isMinOn hn hc.continuousOn
  exact ⟨w, (fun i => ⟨hw.1 i, hw.2 i⟩),
    fun v hv => hm ⟨(fun i => (hv i).1), (fun i => (hv i).2)⟩⟩

#print axioms product_support
#print axioms worst_same_bias
#print axioms signed_worst_same_bias
#print axioms coupled_cap
#print axioms axis_effect
#print axioms strict_gate
#print axioms excess_expansion
#print axioms active_necessary
#print axioms active_minimax
#print axioms minimizer_iff_active
#print axioms normal_equations_value
#print axioms minimizer_exists
end
end M9.Coupled
