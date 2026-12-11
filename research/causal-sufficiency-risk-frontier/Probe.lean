import SuffixFrontier

/-!
One noisy probe and one anonymous receipt. A previously taken action is not
itself an available signal at report time. The unknown model is fixed before
any independent common seed. The reference knows the model.
-/

noncomputable section
open Finset
namespace SharedSuffix

structure Assay where
  z : ℝ
  x : ℝ
  y : ℝ
  hz : 0 ≤ z ∧ z ≤ 1
  hx : 0 ≤ x ∧ x ≤ 1
  hy : 0 ≤ y ∧ y ≤ 1

def r0 (p : ℝ) (u : Assay) := u.x + p*(1-u.z)*(u.y-u.x)
def r1 (p : ℝ) (u : Assay) := 1-u.x-p*u.z*(u.y-u.x)

def privateRisk (p : ℝ) : Set ℝ :=
  {r | ∃ u, r0 p u ≤ r ∧ r1 p u ≤ r}

def mixedRisk (p : ℝ) : Set ℝ :=
  {r | ∃ (Z : Type) (f : Fintype Z), letI := f
       ∃ (seed : Law Z) (plan : Z → Assay),
          mean seed (fun z => r0 p (plan z)) ≤ r ∧ mean seed (fun z => r1 p (plan z)) ≤ r}

theorem assay_private (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    IsLeast (privateRisk p) ((1-p)/(2-p)) := by
  have hden : 0 < 2-p := by linarith
  constructor
  · let q := (1-p)/(2-p)
    have hq : 0 ≤ q := div_nonneg (by linarith) hden.le
    have ht : q ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
    refine ⟨⟨1,q,1,by norm_num,⟨hq,ht⟩,by norm_num⟩,?_,?_⟩
    · simp [r0,q]
    have h : q * (2-p) = 1-p := div_mul_cancel₀ _ hden.ne'
    change 1-q-p*1*(1-q) ≤ q
    linarith
  rintro r ⟨u,h0,h1⟩
  rw [div_le_iff₀ hden]
  unfold r0 at h0
  unfold r1 at h1
  rcases le_total u.x u.y with h|h
  · have hA := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr u.hz.2)) (sub_nonneg.mpr h)
    have hB := mul_nonneg hp (sub_nonneg.mpr u.hy.2)
    have hC := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ r-u.x by linarith)
    linarith
  have hA := mul_nonneg (mul_nonneg hp u.hz.1) (sub_nonneg.mpr h)
  have hB := mul_nonneg hp u.hy.1
  have hC := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ r-(1-u.x) by linarith)
  linarith

theorem assay_sum (p : ℝ) (hp : 0 ≤ p) (u : Assay) : 1-p ≤ r0 p u + r1 p u := by
  have hA := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr u.hz.2))
    (show 0 ≤ 1+u.y-u.x by linarith [u.hx.2,u.hy.1])
  have hB := mul_nonneg (mul_nonneg hp u.hz.1)
    (show 0 ≤ 1-u.y+u.x by linarith [u.hx.1,u.hy.2])
  unfold r0 r1
  linarith

def toss : Law Bool where
  weight _ := 1/2
  nn _ := by norm_num
  unit := by norm_num

def switchProbe : Bool → Assay
  | true => ⟨1,0,1,by norm_num,by norm_num,by norm_num⟩
  | false => ⟨0,1,0,by norm_num,by norm_num,by norm_num⟩

theorem assay_mixed (p : ℝ) (hp : 0 ≤ p) :
    IsLeast (mixedRisk p) ((1-p)/2) := by
  constructor
  · refine ⟨Bool,inferInstance,toss,switchProbe,?_,?_⟩ <;>
      norm_num [mean,Fintype.sum_bool,toss,r0,r1,switchProbe] <;> linarith
  rintro r ⟨Z,f,seed,plan,h0,h1⟩
  let := f
  have hsum : 1-p ≤ mean seed (fun z => r0 p (plan z) + r1 p (plan z)) := by
    calc
      _ = mean seed (fun _ => 1-p) := by
        unfold mean
        rw [← sum_mul,seed.unit,one_mul]
      _ ≤ _ := mean_mono _ _ _ fun z _ => assay_sum p hp (plan z)
  unfold mean at hsum h0 h1
  simp_rw [mul_add,sum_add_distrib] at hsum
  linarith

theorem assay_half : IsLeast (privateRisk (1/2)) (1/3) ∧ IsLeast (mixedRisk (1/2)) (1/4) := by
  have h := assay_private (1/2) (by norm_num) (by norm_num)
  have k := assay_mixed (1/2) (by norm_num)
  norm_num at h k
  exact ⟨h,k⟩

end SharedSuffix
#print axioms SharedSuffix.assay_private
#print axioms SharedSuffix.assay_sum
#print axioms SharedSuffix.assay_mixed
#print axioms SharedSuffix.assay_half
