import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A support test for the downward image of a common row controller.
Only active commands must have positive probability. Unused mass is abort.
-/
open Real Finset
noncomputable section
namespace SoftAudit

variable {I R A : Type*} [Fintype I] [Fintype R] [Fintype A]

theorem positive_support (D : Set (I → ℝ)) (hc : Convex ℝ D)
    (hd : ∀ x ∈ D, ∀ y, y ≤ x → y ∈ D) (b : I → ℝ) (hb : ∀ y ∈ D, y ≤ b)
    (x : I → ℝ)
    (h : ∀ w : I → ℝ, (∀ i, 0 < w i) → ∃ y ∈ D, ∑ i, w i * x i ≤ ∑ i, w i * y i) :
    x ∈ closure D := by
  classical
  by_contra hn
  obtain ⟨f,t,hf,ht⟩ := geometric_hahn_banach_closed_point hc.closure isClosed_closure hn
  obtain ⟨z,hz,-⟩ := h (fun _ => 1) (fun _ => zero_lt_one)
  let e : I → I → ℝ := fun i j => if j = i then 1 else 0
  let c := fun i => f (e i)
  have hfn (y : I → ℝ) : (∑ i, c i * y i) = f y := by
    have he : ∑ i, y i • e i = y := by
      ext j
      simp [e,Finset.sum_apply, Pi.smul_apply, eq_comm]
    calc
      _ = f (∑ i, y i • e i) := by simp [map_sum, c, mul_comm]
      _ = _ := by rw [he]
  have hnn (i : I) : 0 ≤ c i := by
    by_contra! neg
    let k := (t-f z) / (-c i)
    have hpos : 0 < k := div_pos (sub_pos.mpr (hf _ (subset_closure hz))) (neg_pos.mpr neg)
    have hm : z - k • e i ∈ D := by
      apply hd z hz
      intro j
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact sub_le_self _ (mul_nonneg hpos.le (by unfold e; split <;> norm_num))
    have hh := hf _ (subset_closure hm)
    rw [map_sub,map_smul,smul_eq_mul] at hh
    have hz' : k * (- c i) = t - f z := div_mul_cancel₀ _ (neg_pos.mpr neg).ne'
    change f z - k * c i < t at hh
    linarith
  let M := |∑ i, b i - ∑ i, x i| + 1
  have hm : 0 < M := by unfold M; positivity
  let s := (f x - t) / M
  have hs : 0 < s := div_pos (sub_pos.mpr ht) hm
  obtain ⟨y,hy,hy'⟩ := h (fun i => c i + s) (fun i => add_pos_of_nonneg_of_pos (hnn i) hs)
  simp only [add_mul, sum_add_distrib, hfn, ← mul_sum] at hy'
  have hyy : ∑ i, y i ≤ ∑ i, b i := sum_le_sum fun i _ => hb _ hy i
  have hyb : ∑ i, y i - ∑ i, x i ≤ M := by
    unfold M
    linarith [le_abs_self (∑ i, b i - ∑ i, x i)]
  have h' := mul_le_mul_of_nonneg_left hyb hs.le
  have heq : s * M = f x - t := div_mul_cancel₀ _ hm.ne'
  linarith [hf _ (subset_closure hy)]

def Policy (p : R → A → ℝ) : Prop :=
  (∀ r a, 0 ≤ p r a) ∧ ∀ r, ∑ a, p r a ≤ 1

def fits (n : I → R → A → ℝ) (p : R → A → ℝ) : Prop :=
  Policy p ∧ ∀ i r a, 0 < n i r a → 0 < p r a

def score (n : I → R → A → ℝ) (d : I → ℝ) (p : R → A → ℝ) (i : I) :=
  d i + ∑ r, ∑ a, n i r a * log (p r a)

def attainable (n : I → R → A → ℝ) (d : I → ℝ) : Set (I → ℝ) :=
  { z | ∃ p, fits n p ∧ z ≤ score n d p }

omit [Fintype I] in
theorem score_upper {n : I → R → A → ℝ} (hn : ∀ i r a, 0 ≤ n i r a)
    (d : I → ℝ) {p : R → A → ℝ} (hp : fits n p) : score n d p ≤ d := by
  intro i
  unfold score
  apply add_le_of_nonpos_right
  refine sum_nonpos fun r _ => sum_nonpos fun a _ => ?_
  have he : p r a ≤ 1 := (single_le_sum (f := p r) (fun j _ => hp.1.1 r j)
    (mem_univ a)).trans (hp.1.2 r)
  exact mul_nonpos_of_nonneg_of_nonpos (hn i r a) (Real.log_nonpos (hp.1.1 r a) he)

theorem mixed_pos {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (he : a + b = 1) : 0 < a*p+b*q := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_add]
    exact mul_pos (by linarith) hq
  exact add_pos_of_pos_of_nonneg (mul_pos h hp) (mul_nonneg hb hq.le)

omit [Fintype I] in
theorem convex_scores {n : I → R → A → ℝ} (hn : ∀ i r a, 0 ≤ n i r a)
    (d : I → ℝ) : Convex ℝ (attainable n d) := by
  rintro x ⟨p,hp,hx⟩ y ⟨q,hq,hy⟩ s t hs ht he
  let v := fun r a => s * p r a + t * q r a
  have hv : fits n v := by
    refine ⟨⟨fun r a => add_nonneg (mul_nonneg hs (hp.1.1 _ _)) (mul_nonneg ht (hq.1.1 _ _)),
      fun r => ?_⟩, fun i r a h => mixed_pos (hp.2 i r a h) (hq.2 i r a h) hs ht he⟩
    unfold v
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    nlinarith [hp.1.2 r,hq.1.2 r]
  refine ⟨v, hv, fun i => ?_⟩
  change s * x i + t * y i ≤ _
  refine (add_le_add (mul_le_mul_of_nonneg_left (hx i) hs)
    (mul_le_mul_of_nonneg_left (hy i) ht)).trans ?_
  unfold score
  have hcomb : s * d i + t * d i = d i := by rw [← add_mul, he, one_mul]
  rw [mul_add, mul_add, add_add_add_comm, hcomb]
  apply add_le_add_right
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rcases (hn i r a).eq_or_lt with h|h
  · rw [← h]; simp
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (show p r a ∈ Set.Ioi 0 from hp.2 i r a h)
    (show q r a ∈ Set.Ioi 0 from hq.2 i r a h) hs ht he
  simp only [smul_eq_mul] at hlog
  unfold v
  linarith [mul_le_mul_of_nonneg_left hlog h.le]

def mix (n : I → R → A → ℝ) (w : I → ℝ) (r : R) (a : A) :=
  ∑ i, w i * n i r a

def propLaw (n : I → R → A → ℝ) (w : I → ℝ) (r : R) (a : A) :=
  mix n w r a / ∑ j, mix n w r j

omit [Fintype R] in
theorem prop_fits {n : I → R → A → ℝ} (hn : ∀ i r a, 0 ≤ n i r a)
    {w : I → ℝ} (hw : ∀ i, 0 < w i) : fits n (propLaw n w) := by
  have hm (r : R) (a : A) : 0 ≤ mix n w r a :=
    sum_nonneg fun i _ => mul_nonneg (hw i).le (hn i r a)
  have hr (r : R) : 0 ≤ ∑ a, mix n w r a := sum_nonneg fun a _ => hm r a
  refine ⟨⟨fun r a => div_nonneg (hm r a) (hr r), fun r => ?_⟩, fun i r a h => ?_⟩
  · unfold propLaw
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    by_cases h : ∑ a, mix n w r a = 0
    · simp [h]
    rw [div_self h]
  · have ha : 0 < mix n w r a :=
      (mul_pos (hw i) h).trans_le (single_le_sum (f := fun j => w j * n j r a)
        (fun j _ => mul_nonneg (hw j).le (hn j _ _)) (mem_univ i))
    exact div_pos ha (ha.trans_le (single_le_sum (f := mix n w r) (fun j _ => hm r j) (mem_univ a)))

theorem weighted_sum (n : I → R → A → ℝ) (d w : I → ℝ) (p : R → A → ℝ) :
    ∑ i, w i * score n d p i =
    (∑ i, w i * d i) + ∑ r, ∑ a, mix n w r a * log (p r a) := by
  unfold score
  simp only [mul_add,mul_sum, sum_add_distrib, mix, sum_mul, mul_assoc]
  apply congrArg (_ + ·)
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem cross_term {x m y : ℝ} (hx : 0 ≤ x) (hm : x ≤ m)
    (hy : 0 ≤ y) (h : 0 < x → 0 < y) :
    x * log y - x * log (x/m) ≤ m*y - x := by
  rcases hx.eq_or_lt with h'|h'
  · rw [← h']
    simpa using mul_nonneg (h'.trans_le hm) hy
  have hm' := h'.trans_le hm
  have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hm' (h h')) h')
  rw [Real.log_div (mul_pos hm' (h h')).ne' h'.ne', Real.log_mul hm'.ne' (h h').ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 h'.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h'.ne', mul_one] at h2
  rw [Real.log_div h'.ne' hm'.ne']
  linarith

theorem row_opt {n : I → R → A → ℝ} (hn : ∀ i r a, 0 ≤ n i r a)
    {w : I → ℝ} (hw : ∀ i, 0 < w i) {p : R → A → ℝ} (hp : fits n p) (d : I → ℝ) :
    ∑ i, w i * score n d p i ≤ ∑ i, w i * score n d (propLaw n w) i := by
  rw [weighted_sum, weighted_sum]
  apply add_le_add_right
  refine sum_le_sum fun r _ => ?_
  let m := ∑ a, mix n w r a
  have ha (a : A) : 0 ≤ mix n w r a :=
    sum_nonneg fun i _ => mul_nonneg (hw i).le (hn i r a)
  have hm : 0 ≤ m := sum_nonneg fun a _ => ha a
  have hpos (a : A) (h : 0 < mix n w r a) : 0 < p r a := by
    by_contra! hz
    apply h.not_ge
    refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i).le ?_
    exact le_of_not_gt fun hg => (hp.2 _ _ _ hg).not_ge hz
  rw [← sub_nonpos, ← sum_sub_distrib]
  refine (sum_le_sum (s:=univ) fun a _ => cross_term (ha a)
    (show mix n w r a ≤ m from single_le_sum (f := mix n w r) (fun b _ => ha b) (mem_univ a))
    (hp.1.1 _ _) (hpos a)).trans ?_
  rw [sum_sub_distrib, ← mul_sum]
  exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (hp.1.2 r) hm).trans_eq (mul_one m))

theorem dual_upper {n : I → R → A → ℝ} (hn : ∀ i r a, 0 ≤ n i r a)
    {d x : I → ℝ} (hx : x ∈ attainable n d) (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    ∑ i, w i * x i ≤ ∑ i, w i * score n d (propLaw n w) i := by
  obtain ⟨p,hp,hx⟩ := hx
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw i).le).trans
    (row_opt hn hw hp d)

theorem dual_lower {n : I → R → A → ℝ} (hn : ∀ i r a, 0 ≤ n i r a)
    {d x : I → ℝ}
    (hy : ∀ w : I → ℝ, (∀ i, 0 < w i) →
      ∑ i, w i * x i ≤ ∑ i, w i * score n d (propLaw n w) i) :
    x ∈ closure (attainable n d) := by
  refine positive_support _ (convex_scores hn d) ?_ d ?_ x ?_
  · rintro _ ⟨p,hp,h⟩ _ h'
    exact ⟨p,hp,h'.trans h⟩
  · rintro _ ⟨p,hp,h⟩
    exact h.trans (score_upper hn d hp)
  · intro w hw
    exact ⟨_, ⟨propLaw n w, prop_fits hn hw, le_rfl⟩, hy w hw⟩

omit [Fintype R] in
theorem policy_compact : IsCompact {p : R → A → ℝ | Policy p} := by
  have heq : {p : R → A → ℝ | Policy p} =
      Set.Icc (0 : R → A → ℝ) 1 ∩ ⋂ r : R, {p : R → A → ℝ | ∑ a, p r a ≤ 1} := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_Icc,Set.mem_iInter]
    constructor
    · rintro ⟨hp,hr⟩
      exact ⟨⟨hp, fun r a => (single_le_sum (f := p r) (fun b _ => hp r b)
        (mem_univ a)).trans (hr r)⟩,hr⟩
    · rintro ⟨⟨hp,-⟩,hr⟩
      exact ⟨hp,hr⟩
  rw [heq]
  exact isCompact_Icc.inter_right (isClosed_iInter fun r =>
    isClosed_le (continuous_finsetSum _ fun a _ => (continuous_apply a).comp
      (continuous_apply r)) continuous_const)

#print axioms positive_support
#print axioms score_upper
#print axioms mixed_pos
#print axioms convex_scores
#print axioms prop_fits
#print axioms weighted_sum
#print axioms cross_term
#print axioms row_opt
#print axioms dual_upper
#print axioms dual_lower
#print axioms policy_compact
end SoftAudit
