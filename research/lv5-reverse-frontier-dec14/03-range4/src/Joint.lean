import Machine
import Gaps
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Final theorem on actual finite read/write machines, including independent
    finite mixtures of policies and budgets for a single feedback opportunity. -/
noncomputable section

namespace RF4
open Width

def risk (p : ℝ) {K L : Width} (R : Machine K L) := bayes p (normal R)

theorem machineResource {p : ℝ} (hp : 0 ≤ p) (hq : 2*p ≤ 1) (keep active : Bool)
    (K L : Width) (target : ℝ) :
    (∃ R : Machine K L, legal keep active R ∧ risk p R ≤ target) ↔
    optimum p keep K L active ≤ target := by
  rw [←exactResource hp hq]
  constructor
  · rintro ⟨R,hl,he⟩
    obtain ⟨B,hb⟩ := toTree R hl
    exact ⟨B,_,hb,he⟩
  · rintro ⟨B,T,ht,he⟩
    obtain ⟨R,hl,hn⟩ := fromTree ht
    exact ⟨R,hl,by rwa [risk,hn]⟩

theorem finiteRandomization {p : ℝ} (hp : 0 ≤ p) (hq : 2*p ≤ 1)
   {keep active : Bool} {K L : Width}
   {ι : Type} (support : Finset ι) (prob : ι → ℝ) (process : ι → Machine K L)
   (hprob : ∀ i ∈ support, 0 ≤ prob i)
   (hnorm : (∑ i ∈ support, prob i) = 1)
   (hl : ∀ i ∈ support, legal keep active (process i)) :
   optimum p keep K L active ≤ ∑ i ∈ support, prob i * risk p (process i) := by
   calc
    optimum p keep K L active = (∑ i ∈ support, prob i) * optimum p keep K L active :=
      by rw [hnorm,one_mul]
    _ = ∑ i ∈ support, prob i * optimum p keep K L active := Finset.sum_mul _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        ((machineResource hp hq keep active K L _).mp ⟨process i,hl i hi,le_rfl⟩) (hprob i hi)

def adaptiveSecond {K : Width} (R : Machine K w4) : Prop := ∀ i j, R.read3 i=R.read3 j
def adaptiveThird {K : Width} (R : Machine K w4) : Prop := R.read2 false=R.read2 true

def exactAt (p : ℝ) (K : Width) (m : Machine K w4 → Prop) (v : ℝ) : Prop :=
  (∀ R, m R → v ≤ risk p R) ∧ (∃ R, m R ∧ risk p R = v)

theorem transferFirst {p v : ℝ} {K : Width} (h : optimalUnder p K early v) :
   exactAt p K adaptiveSecond v := by
  constructor
  · intro R hm
    obtain ⟨B,hb⟩ := toTree (keep:=true) (active:=true) R (by simp [legal])
    exact h.1 B _ hb ⟨hm _ _,hm _ _,hm _ _⟩
  · obtain ⟨B,T,ht,he,hv⟩ := h.2
    obtain ⟨R,_,hn,_,h3⟩ := fromTreeStrong ht
    exact ⟨R,h3 he,by rwa [risk,hn]⟩

theorem transferLast {p v : ℝ} {K : Width} (h : optimalUnder p K late v) :
   exactAt p K adaptiveThird v := by
  constructor
  · intro R hm
    obtain ⟨B,hb⟩ := toTree (keep:=true) (active:=true) R (by simp [legal])
    have ha : ∀ i j, R.read2 i=R.read2 j := by
      intro i j; cases i <;> cases j <;> simp [show R.read2 false=R.read2 true from hm]
    exact h.1 B _ hb (ha _ _)
  · obtain ⟨B,T,ht,he,hv⟩ := h.2
    obtain ⟨R,_,hn,h2,_⟩ := fromTreeStrong ht
    exact ⟨R,h2 he,by rwa [risk,hn]⟩

theorem timingWindow {p : ℝ} (hp : 0 < p) (hq : 2*p < 1) :
   (∀ K, K=w2 ∨ K=w4 →
      exactAt p K adaptiveSecond (optimum p true K w4 true) ∧
      exactAt p K adaptiveThird (optimum p true K w4 true)) ∧
   exactAt p w3 adaptiveSecond (firstOnlyCost p) ∧
   exactAt p w3 adaptiveThird (optimum p true w3 w4 true) ∧
   firstOnlyCost p - optimum p true w3 w4 true = min (asym p) (disc p) ∧
   0 < firstOnlyCost p - optimum p true w3 w4 true := by
   refine ⟨?_,transferFirst (firstOnlyMinimum hp.le hq.le),?_,firstOnlyGap p,?_⟩
   · intro K hk
     have h := timingEquality hp.le hq.le hk
     exact ⟨transferFirst h.1,transferLast h.2⟩
   · exact transferLast ⟨fun _ _ h _ => allPolicies hp.le hq.le h,(timingSeparation hp hq).2⟩
   · have h1 : 0 < 1-p := by linarith
     have h2 : 0 < 1-2*p := by linarith
     rw [firstOnlyGap]
     unfold asym disc
     exact lt_min (by positivity) (by positivity)

end RF4
