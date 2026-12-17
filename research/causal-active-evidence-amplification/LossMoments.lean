import DecisionDual
import Mathlib.LinearAlgebra.Dual.Lemmas
open Finset

noncomputable section
namespace Active
open scoped Classical
section Moments
variable {Y D U : Type} [Fintype Y] [Fintype D] [Fintype U]

def moment (g : Y → ℝ) : (Y → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ y, x y * g y
  map_add' x z := by simp [add_mul,sum_add_distrib]
  map_smul' c x := by simp [mul_sum,mul_assoc]

def contrast (L : Y → D → ℝ) (d₀ d : D) (y : Y) := L y d - L y d₀

def base (L : Y → D → ℝ) (d₀ : D) (y : Y) := L y d₀

def Neutral (L : Y → D → ℝ) (d₀ : D) :=
  ∃ (c : ℝ) (b : D → ℝ), ∀ y,
    L y d₀ = c + ∑ d, b d * contrast L d₀ d y

/-- Rank test for neutralizing the answer-independent part of a loss table. -/
theorem neutral_iff (L : Y → D → ℝ) (d₀ : D) :
    Neutral L d₀ ↔
    ∀ x : Y → ℝ, (∑ y, x y) = 0 →
      (∀ d, moment (contrast L d₀ d) x = 0) → moment (base L d₀) x = 0 := by
  constructor
  · rintro ⟨c,b,h⟩ x hx hc
    change (∑ y, x y * L y d₀) = 0
    simp only [h,mul_add,sum_add_distrib,← sum_mul,hx,zero_mul,zero_add,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro d _
    calc
      _ = b d * moment (contrast L d₀ d) x := by
        change _ = b d * ∑ y, x y * contrast L d₀ d y
        rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by rw [hc,mul_zero]
  · intro h
    let T : Option D → (Y → ℝ) →ₗ[ℝ] ℝ
      | none => moment (fun _ => 1)
      | some d => moment (contrast L d₀ d)
    have hk : (⨅ i, (T i).ker) ≤ (moment (base L d₀)).ker := by
      intro x hx
      rw [Submodule.mem_iInf] at hx
      apply LinearMap.mem_ker.mpr
      apply h
      · simpa [T,moment] using (LinearMap.mem_ker.mp (hx none))
      · exact fun d => LinearMap.mem_ker.mp (hx (some d))
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (mem_span_of_iInf_ker_le_ker hk)
    refine ⟨a none, fun d => a (some d), ?_⟩
    intro y
    have he := LinearMap.congr_fun ha (Pi.single y 1)
    rw [LinearMap.sum_apply,Fintype.sum_option] at he
    simpa [T,moment,base,Pi.single_apply] using he.symm

omit [Fintype D] in
theorem isolate_report (g : U → D → ℝ) (d₀ : D)
    (h : ∀ f : U → D, (∑ u, g u (f u)) = 0) (u : U) (d : D) :
    g u d = g u d₀ := by
  have hz := h (fun v => if v = u then d else d₀)
  have eq (v : U) : g v (if v = u then d else d₀) =
      g v d₀ + (if v = u then g v d - g v d₀ else 0) := by
    by_cases hv : v = u <;> simp [hv]
  simp only [eq,sum_add_distrib,h (fun _ => d₀),sum_ite_eq',mem_univ,
    ite_true,zero_add,sub_eq_zero] at hz
  exact hz

omit [Fintype D] in
theorem isolate_moment (L : U → Y → D → ℝ) (d₀ : D)
    (x : U → Y → ℝ)
    (h : ∀ f : U → D, (∑ u, moment (base (L u) (f u)) (x u)) = 0)
    (u : U) (d : D) : moment (contrast (L u) d₀ d) (x u) = 0 := by
  have hh := isolate_report (fun v a => moment (base (L v) a) (x v)) d₀ h u d
  simpa [moment,contrast,mul_sub,sum_sub_distrib,base,sub_eq_zero] using
    (sub_eq_zero.mpr hh)

theorem all_adaptive_losses (L : U → Y → D → ℝ) (d₀ : D)
    (hn : ∀ u, Neutral (L u) d₀)
    {W : Type} (x : W → U → Y → ℝ) (hm : ∀ w u, (∑ y, x w u y) = 0)
    (h : ∀ w (f : U → D), (∑ u, moment (base (L u) (f u)) (x w u)) = 0)
    (route : U → W) (d : U → D) :
    (∑ u, moment (base (L u) (d u)) (x (route u) u)) = 0 := by
  refine sum_eq_zero (fun u _ => ?_)
  have hh := isolate_report (fun v a => moment (base (L v) a) (x (route u) v))
    d₀ (h (route u)) u (d u)
  exact hh.trans ((neutral_iff (L u) d₀).mp (hn u) _ (hm _ _)
    (isolate_moment L d₀ _ (h _) u))

end Moments


section ZeroMass
variable {Y D : Type} [Fintype Y] [Fintype D]

def variation (x : Y → ℝ) := ∑ y, max (x y) 0

theorem jordan_parts (x : Y → ℝ) (hx : (∑ y, x y) = 0) (hneq : x ≠ 0) :
    0 < variation x ∧ ∃ p ∈ simplex Y, ∃ q ∈ simplex Y,
      x = variation x • (p - q) := by
  let u := fun y => max (x y) 0
  let v := fun y => max (-x y) 0
  have hu (y) : 0 ≤ u y := le_max_right _ _
  have hv (y) : 0 ≤ v y := le_max_right _ _
  have h (y) : u y - v y = x y := by
    unfold u v
    rcases le_total 0 (x y) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  have hs : (∑ y, v y) = variation x := by
    have hh := sum_congr (s₁ := univ) rfl (fun y _ => h y)
    rw [sum_sub_distrib,hx] at hh
    exact (sub_eq_zero.mp hh).symm
  have ht : 0 < variation x := by
    apply lt_of_le_of_ne (sum_nonneg (fun y _ => hu y))
    intro he
    have h₁ := (sum_eq_zero_iff_of_nonneg (s := univ) (fun y _ => hu y)).mp he.symm
    have h₂ := (sum_eq_zero_iff_of_nonneg (s := univ) (fun y _ => hv y)).mp (hs.trans he.symm)
    apply hneq
    funext y
    rw [← h,h₁ y (mem_univ y),h₂ y (mem_univ y),sub_zero]
    rfl
  have good (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hm : (∑ y, w y) = variation x) :
      (fun y => w y / variation x) ∈ simplex Y := by
    refine ⟨fun y => div_nonneg (hw y) ht.le,?_⟩
    simp only [div_eq_mul_inv,← sum_mul,hm,mul_inv_cancel₀ ht.ne']
  refine ⟨ht,_,good u hu rfl,_,good v hv hs,?_⟩
  funext y
  change x y = variation x * (u y / variation x - v y / variation x)
  rw [mul_sub,mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne',h]

/-- Omega is supplied as a finite LP upper certificate on pairs of laws. -/
def PosteriorBound (L : Y → D → ℝ) (d₀ : D) (omega : ℝ) :=
  ∀ p ∈ simplex Y, ∀ q ∈ simplex Y,
    (∀ d, moment (contrast L d₀ d) (p-q) = 0) →
    |moment (base L d₀) (p-q)| ≤ omega

omit [Fintype D] in
theorem charge (L : Y → D → ℝ) (d₀ : D) (omega : ℝ)
    (cert : PosteriorBound L d₀ omega)
    (x : Y → ℝ) (hx : (∑ y, x y) = 0)
    (h : ∀ d, moment (contrast L d₀ d) x = 0) :
    |moment (base L d₀) x| ≤ omega * variation x := by
  by_cases he : x = 0
  · simp [he,variation]
  obtain ⟨ht,p,hp,q,hq,hx'⟩ := jordan_parts x hx he
  have hc (d : D) : moment (contrast L d₀ d) (p-q) = 0 := by
    have hh := h d
    rw [hx',map_smul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left ht.ne'
  conv_lhs => rw [hx',map_smul,smul_eq_mul,abs_mul,abs_of_pos ht,mul_comm]
  exact mul_le_mul_of_nonneg_right (cert p hp q hq hc) ht.le

theorem zero_defect_iff (L : Y → D → ℝ) (d₀ : D) :
    PosteriorBound L d₀ 0 ↔ Neutral L d₀ := by
  rw [neutral_iff]
  constructor
  · intro h x hx hc
    have hl := charge L d₀ 0 h x hx hc
    rw [zero_mul] at hl
    exact abs_nonpos_iff.mp hl
  · intro h p hp q hq hc
    have hm : (∑ y, (p-q) y) = 0 := by
      simp only [Pi.sub_apply,sum_sub_distrib,hp.2,hq.2,sub_self]
    rw [h _ hm hc,abs_zero]

end ZeroMass


section Pair

/-- e is HALF of the open-loop TV budget. -/
def phi (e a : ℝ) := min e (min a (1-a))

def Allowed (e a b x y z : ℝ) :=
  x+y+z=0 ∧ |x| ≤ a ∧ |y| ≤ b ∧ |z| ≤ 1-a-b ∧ |x|+|y|+|z| ≤ 2*e

theorem coordinate_bound {e a b x y z : ℝ}
    (h : Allowed e a b x y z) : |x| ≤ phi e a := by
  obtain ⟨h0,hx,hy,hz,ht⟩ := h
  have he : |x| ≤ |y|+|z| := by
    have eq : x = -(y+z) := by linarith
    rw [eq,abs_neg]
    exact abs_add_le _ _
  exact le_min (by linarith) (le_min hx (by linarith))

theorem alloc_upper {e a b x y z : ℝ}
    (h : Allowed e a b x y z) : x-y ≤ phi e a + phi e b := by
  have h1 := coordinate_bound h
  have h2 : |y| ≤ phi e b := by
    apply coordinate_bound (b := a) (y := x) (z := z)
    obtain ⟨h0,hx,hy,hz,ht⟩ := h
    exact ⟨by linarith,hy,hx,by linarith,by linarith⟩
  linarith [le_abs_self x, neg_le_abs y]

theorem phi_balance {e a b : ℝ} (h : a+b ≤ 1) :
    phi e a - phi e b ≤ 1-a-b := by
  have heu : phi e a ≤ e := min_le_left _ _
  have hau : phi e a ≤ a := le_trans (min_le_right _ _) (min_le_left _ _)
  have hac : phi e a ≤ 1-a := le_trans (min_le_right _ _) (min_le_right _ _)
  unfold phi at *
  rcases le_total e (min b (1-b)) with h₁|h₁
  · rw [min_eq_left h₁]; linarith
  · rw [min_eq_right h₁]
    rcases le_total b (1-b) with h₂|h₂
    · rw [min_eq_left h₂]; linarith
    · rw [min_eq_right h₂]; linarith

theorem alloc_lower {e a b : ℝ} (he : 0 ≤ e) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b ≤ 1) :
    Allowed e a b (phi e a) (-phi e b) (phi e b - phi e a) := by
  have h₁ : 0 ≤ phi e a := le_min he (le_min ha (by linarith))
  have h₂ : 0 ≤ phi e b := le_min he (le_min hb (by linarith))
  have h₃ : phi e a ≤ e := min_le_left _ _
  have h₄ : phi e b ≤ e := min_le_left _ _
  have h₅ : phi e a ≤ a := le_trans (min_le_right _ _) (min_le_left _ _)
  have h₆ : phi e b ≤ b := le_trans (min_le_right _ _) (min_le_left _ _)
  unfold Allowed
  rw [abs_neg,abs_of_nonneg h₁,abs_of_nonneg h₂]
  refine ⟨by ring,h₅,h₆,?_,?_⟩
  · exact abs_sub_le_iff.mpr ⟨by linarith [phi_balance (e := e) (show b+a ≤ 1 by linarith)],phi_balance h⟩
  · rcases le_total (phi e a) (phi e b) with ht|ht
    · rw [abs_of_nonneg (sub_nonneg.mpr ht)]; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr ht)]; linarith

theorem alloc_exact {e a b : ℝ} (he : 0 ≤ e) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b ≤ 1) :
    (∀ x y z, Allowed e a b x y z → x-y ≤ phi e a + phi e b) ∧
      ∃ x y z, Allowed e a b x y z ∧ x-y = phi e a + phi e b :=
  ⟨fun _ _ _ hh => alloc_upper hh, _, _, _, alloc_lower he ha hb h, by ring⟩

/-- Mix the two informed optima with probabilities proportional to
    the loss from selecting the other optimum. -/
theorem two_specialists {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ c) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*x ≤ c/4 ∧ t*y ≤ c/4 := by
  by_cases h0 : x+y = 0
  · exact ⟨0,le_rfl,zero_le_one,by linarith,by linarith⟩
  have hp : 0 < x+y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm h0)
  have le : x/(x+y)*y ≤ c/4 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hp).mpr
    linarith [sq_nonneg (x-y),mul_le_mul_of_nonneg_right h hp.le]
  refine ⟨x/(x+y),div_nonneg hx hp.le,(div_le_iff₀ hp).mpr (by linarith),?_,le⟩
  have eq : (1 - x/(x+y))*x = x/(x+y)*y := by field_simp; ring
  rw [eq]; exact le

theorem midpoint_converse {l u omega m s r₀ r₁ : ℝ}
    (h0 : m + omega*s/2 ≤ r₀) (h1 : m - omega*s/2 ≤ r₁) :
    omega*(u-l)/4 ≤ max (r₀ - (m + omega*l/2)) (r₁ - (m - omega*u/2)) := by
  linarith [le_max_left (r₀ - (m+omega*l/2)) (r₁ - (m-omega*u/2)),
            le_max_right (r₀ - (m+omega*l/2)) (r₁ - (m-omega*u/2))]

end Pair

end Active

#print axioms Active.neutral_iff
#print axioms Active.isolate_report
#print axioms Active.isolate_moment
#print axioms Active.all_adaptive_losses
#print axioms Active.jordan_parts
#print axioms Active.charge
#print axioms Active.zero_defect_iff
#print axioms Active.coordinate_bound
#print axioms Active.alloc_upper
#print axioms Active.phi_balance
#print axioms Active.alloc_lower
#print axioms Active.alloc_exact
#print axioms Active.two_specialists
#print axioms Active.midpoint_converse
