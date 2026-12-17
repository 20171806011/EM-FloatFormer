import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Analysis shared by every parametric cut box, after diagonal scaling. -/
noncomputable section
open Filter Metric
namespace ShortBox

theorem banach {α : Type} [MetricSpace α] [CompleteSpace α] (F : α → α)
    (h : ∀ x y : α, dist (F x) (F y) ≤ (9/10 : ℝ)*dist x y) (w : α) :
    ∃ x, F x=x := by
  let u : ℕ → α := fun i => F^[i] w
  have step (i : ℕ) : u (i+1)=F (u i) := Function.iterate_succ_apply' F i w
  have series (i : ℕ) : dist (u i) (u (i+1)) ≤ dist (u 0) (u 1)*(9/10 : ℝ)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [step (i+1), step i, pow_succ]
      calc
        _ ≤ (9/10:ℝ) * dist (u i) (F (u i)) := h _ _
        _ = (9/10:ℝ) * dist (u i) (u (i+1)) := by rw [step i]
        _ ≤ (9/10:ℝ) * (dist (u 0) (u 1)*(9/10 : ℝ)^i) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by ring
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num : (9/10:ℝ)<1) series)
  have hL : LipschitzWith ⟨9/10,by norm_num⟩ F := lipschitzWith_iff_dist_le_mul.mpr h
  have hh := (tendsto_add_atTop_iff_nat 1).mpr hx
  simp only [step] at hh
  exact ⟨x,tendsto_nhds_unique (hL.continuous.continuousAt.tendsto.comp hx) hh⟩

theorem powers (n : ℕ) {x y : ℝ} (hx : |x|≤1) (hy : |y|≤1) :
    |x^n-y^n| ≤ (n:ℝ)*|x-y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have he : x^n*x-y^n*y=(x^n-y^n)*x+y^n*(x-y) := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_pow]
    have h₁ := mul_le_mul ih hx (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hy (n:=n)) (abs_nonneg (x-y))
    linarith only [h₁,h₂]

def atom (n : ℕ) (x : ℝ) := x^(n+1)/((n:ℝ)+1)
theorem atom_bound (n : ℕ) {x y : ℝ} (hx : |x|≤1) (hy : |y|≤1) :
    |atom n x - atom n y| ≤ |x-y| := by
  unfold atom
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ)<n+1), div_le_iff₀ (by positivity)]
  simpa only [Nat.cast_add,Nat.cast_one,mul_comm] using powers (n+1) hx hy

variable {ι κ : Type} [Fintype ι] [Fintype κ]
def box (ι : Type) [Fintype ι] := closedBall (0:ι → ℝ) 1
theorem box_iff (x : ι → ℝ) : x∈box ι ↔ ∀ i, |x i|≤1 := by
  unfold box
  rw [mem_closedBall, dist_pi_le_iff (by norm_num)]
  simp

def rem (j : κ → ι) (n : κ → ℕ) (c : κ → ℝ) (x : ι → ℝ) :=
   ∑ k, c k * atom (n k) (x (j k))

theorem rem_lip (j : κ → ι) (n : κ → ℕ) (c : κ → ℝ) {x y : ι → ℝ}
    (hx : x∈box ι) (hy : y∈box ι) :
    |rem j n c x-rem j n c y| ≤ (∑ k,|c k|)*dist x y := by
  unfold rem
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (atom_bound _ ((box_iff _).mp hx _) ((box_iff _).mp hy _)).trans ?_
  rw [← Real.dist_eq]
  exact dist_le_pi_dist x y _

theorem rem_bound (j : κ → ι) (n : κ → ℕ) (c : κ → ℝ) {x : ι → ℝ} (hx : x∈box ι) :
    |rem j n c x| ≤ ∑ k,|c k| := by
  have h0 : (0:ι → ℝ) ∈ box ι := (box_iff _).mpr (by simp)
  have hz : rem j n c 0=0 := by simp [rem,atom]
  have h₁ := rem_lip j n c hx h0
  rw [hz,sub_zero] at h₁
  exact h₁.trans (mul_le_of_le_one_right (by positivity) (mem_closedBall.mp hx))

theorem exists_cut_vector (j : κ → ι) (n : κ → ℕ) (c : ι → κ → ℝ) (a : ι → ℝ)
    (h : ∀ i, |a i|+(∑ k,|c i k|)≤9/10) :
    ∃ x ∈ box ι, ∀ i, a i + x i + rem j n (c i) x = 0 := by
  have hc : IsClosed (box ι) := isClosed_closedBall
  let : CompleteSpace ↥(box ι) := hc.isComplete.completeSpace_coe
  let F : ↥(box ι) → ↥(box ι) := fun x =>
    ⟨fun i => -(a i + rem j n (c i) x.val), (box_iff _).mpr (by
      intro i
      rw [abs_neg]
      exact (abs_add_le _ _).trans (by linarith only [h i, rem_bound j n (c i) x.property]))⟩
  have hl (x y : ↥(box ι)) : dist (F x) (F y) ≤ 9/10 * dist x y := by
    change dist (F x).val (F y).val ≤ 9/10 * dist x.val y.val
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    rw [Real.dist_eq]
    change |-(a i + rem j n (c i) x.val)- -(a i + rem j n (c i) y.val)|≤_
    rw [neg_sub_neg, add_sub_add_left_eq_sub,abs_sub_comm]
    apply (rem_lip j n _ x.property y.property).trans
    exact mul_le_mul_of_nonneg_right (by linarith [h i,abs_nonneg (a i)]) dist_nonneg
  obtain ⟨x,hx⟩ := banach F hl ⟨0,(box_iff _).mpr (by simp)⟩
  refine ⟨x.val,x.property,?_⟩
  intro i
  have eq : -(a i + rem j n (c i) x.val) = x.val i :=
    congrFun (congrArg Subtype.val hx) i
  linarith

theorem residual (j : κ → ι) (n : κ → ℕ) (c : κ → ℝ) {a : ℝ}
    (h : (∑ k,|c k|)< |a|) {x : ι → ℝ} (hx : x∈box ι) : a+rem j n c x ≠ 0 := by
  intro he
  have hp : a= -rem j n c x := by linarith
  rw [hp,abs_neg] at h
  exact (not_lt_of_ge (rem_bound j n c hx)) h

theorem parametric {u v s r b : ℝ} (hr : |s|≤r) (h : |u|+r*|v|+b≤9/10) :
    |u+s*v|+b≤9/10 := by
  have h₀ := abs_add_le u (s*v)
  rw [abs_mul] at h₀
  linarith only [h, h₀, mul_le_mul_of_nonneg_right hr (abs_nonneg v)]

theorem gap {u v s r b : ℝ} (hr : |s|≤r) (h : r*|v|+b< |u|) :
    b< |u+s*v| := by
  have h₀ := abs_sub_abs_le_abs_sub u (u+s*v)
  rw [show u-(u+s*v)= -(s*v) by ring,abs_neg,abs_mul] at h₀
  linarith only [h, h₀, mul_le_mul_of_nonneg_right hr (abs_nonneg v)]

theorem coin_choice {a b : ℝ} (ha : a≤b) (hb : b≤1) (hs : a+b=10/7) :
    2/7≤a ∧ a≤5/7 ∧ 2/7≤1-a ∧ 1-a≤5/7 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- A single list of eight closed parameter cells works for both starting signs. -/
theorem cover {p : ℝ} (h₁ : 2/7≤p) (h₂ : p≤5/7) :
    ∃ j : ℕ, j<8 ∧ |112*p-(35+6*(j:ℝ))|≤3 := by
  by_cases h3 : 112*p≤38
  · refine ⟨0,by norm_num,?_⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith
  by_cases h4 : 112*p≤44
  · refine ⟨1,by norm_num,?_⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith
  by_cases h5 : 112*p≤50
  · refine ⟨2,by norm_num,?_⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith
  by_cases h6 : 112*p≤56
  · refine ⟨3,by norm_num,?_⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith
  by_cases h7 : 112*p≤62
  · refine ⟨4,by norm_num,?_⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith
  by_cases h8 : 112*p≤68
  · refine ⟨5,by norm_num,?_⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith
  by_cases h9 : 112*p≤74
  · refine ⟨6,by norm_num,?_⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith
  refine ⟨7,by norm_num,?_⟩
  rw [abs_le]
  norm_num
  constructor <;> linarith

/-- A locally certified root and a nonzero omitted moment exclude a global
    solution IF the first m test equations identify an oriented switch vector. -/
theorem exclude {α : Type} (good : α → Prop) (w : α → ℝ)
    (identify : ∀ x y, good x → good y → x=y)
    (u : (ι → ℝ) → α)
    (j : κ → ι) (n : κ → ℕ) (c : ι → κ → ℝ) (a : ι → ℝ)
    (h : ∀ i, |a i|+(∑ k,|c i k|)≤9/10)
    (missing : κ → ℝ) (z : ℝ) (hm : (∑ k,|missing k|)< |z|)
    (realize : ∀ x∈box ι, (∀ i, a i+x i+rem j n (c i) x = 0) → good (u x))
    (extra : ∀ x∈box ι, w (u x)=z+rem j n missing x) :
    ¬ ∃ y, good y ∧ w y=0 := by
  obtain ⟨x,hx,hs⟩ := exists_cut_vector j n c a h
  rintro ⟨y,hy,hw⟩
  rw [identify y (u x) hy (realize x hx hs), extra x hx] at hw
  exact residual j n missing hm hx hw

end ShortBox
end
#print axioms ShortBox.banach
#print axioms ShortBox.powers
#print axioms ShortBox.atom_bound
#print axioms ShortBox.box_iff
#print axioms ShortBox.rem_lip
#print axioms ShortBox.rem_bound
#print axioms ShortBox.exists_cut_vector
#print axioms ShortBox.residual
#print axioms ShortBox.parametric
#print axioms ShortBox.gap
#print axioms ShortBox.coin_choice
#print axioms ShortBox.cover
#print axioms ShortBox.exclude
