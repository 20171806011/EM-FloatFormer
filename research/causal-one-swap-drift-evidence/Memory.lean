import Risk
import Mathlib.Data.Fintype.Pi
open Finset
noncomputable section
namespace Drift
open scoped Classical
abbrev Setting := Site → Bool

def current (x : Setting) (i : Class) : Setting :=
  fun j => if i = some j then !(x j) else x j

theorem distinct_settings (x : Setting) : Function.Injective (current x) := by
  intro i j he
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      have hh := congrFun he j
      simp [current] at hh
  | some i =>
    by_contra ne
    have hh := congrFun he i
    simp [current,Ne.symm ne] at hh

def contains (d : Leaf → Setting) (x : Setting) :=
  ∀ i, ∃ z, d z = current x i

theorem covers_four (d : Leaf → Setting) (x : Setting) (h : contains d x) :
    (univ : Finset Leaf).image d = (univ : Finset Class).image (current x) := by
  symm
  apply eq_of_subset_of_card_le
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz⟩ := h i
    exact mem_image.mpr ⟨z,mem_univ _,hz⟩
  · rw [card_image_of_injective _ (distinct_settings x)]
    exact card_image_le.trans (by simp [Class,Site,Leaf])

theorem unique_center (d : Leaf → Setting) (x y : Setting)
    (hx : contains d x) (hy : contains d y) : x = y := by
  have eq := (covers_four d x hx).symm.trans (covers_four d y hy)
  funext i
  by_contra ne
  have hit (j : Class) (hj : j ≠ some i) : current x j = current y (some i) := by
    have hm := mem_image_of_mem (current x) (mem_univ j)
    rw [eq] at hm
    obtain ⟨k,_,hk⟩ := mem_image.mp hm
    have hn : k = some i := by
      by_contra hn
      have he := congrFun hk i
      exact ne (by simpa [current,hn,hj] using he.symm)
    exact hn ▸ hk.symm
  obtain ⟨k,_,hne⟩ := exists_mem_ne (s := (univ : Finset Site)) (by simp [Site]) i
  have he := (hit none (by simp)).trans ((hit (some k) (by simp [hne])).symm)
  have hfalse := distinct_settings x he
  contradiction

/-- Correctness averaged over the four internal drift states. -/
def average (x : Setting) (p : Law) (d : Leaf → Setting) :=
  (∑ i : Class, ∑ z, if d z = current x i then p i z else 0)/4

theorem incomplete_loss (x : Setting) (p : Law) (hp : Valid p)
    (d : Leaf → Setting) (h : ¬contains d x) : average x p d ≤ 3/4 := by
  let correct := fun i => ∑ z, if d z = current x i then p i z else (0 : ℝ)
  obtain ⟨j,hj⟩ := not_forall.mp h
  have zero : correct j = 0 := by
    apply sum_eq_zero
    intro z _
    exact ite_eq_right (fun e => hj ⟨z,e⟩)
  have hi (i : Class) : correct i ≤ 1 := by
    rw [← hp.norm i]
    apply sum_le_sum
    intro z _
    split
    · exact le_rfl
    · exact hp.nn i z
  have hsum : ∑ i, correct i ≤ 3 := by
    rw [← sum_erase_add _ _ (mem_univ j),zero,add_zero]
    apply (sum_le_sum (s := univ.erase j) (fun i _ => hi i)).trans
    simp [Class,Site,card_erase_of_mem]
  change (∑ i, correct i)/4 ≤ 3/4
  linarith

theorem internal_bound (x : Setting) (p : Law) (hp : Valid p)
    (d : Leaf → Setting) (b : ℝ) (hb : 3/4 < b)
    (hs : Split p 1 1 ∨ Split p b 0) : average x p d ≤ b := by
  by_cases h : contains d x
  · have existsClass (z : Leaf) : ∃ i, d z = current x i := by
      have hm := mem_image_of_mem d (mem_univ z)
      rw [covers_four d x h] at hm
      obtain ⟨i,_,hi⟩ := mem_image.mp hm
      exact ⟨i,hi.symm⟩
    choose D hD using existsClass
    have eq : average x p d = total p D 1 / 4 := by
      unfold average total score
      simp_rw [hD,(distinct_settings x).eq_iff]
      rw [Fintype.sum_option,one_mul]
    rw [eq]
    rcases hs with hs|hs
    · linarith [local_bound p hp D 1 (by norm_num) le_rfl hs]
    · have hmax := split_bound p hp D 1 b 0 (by norm_num) le_rfl (by norm_num)
        (by linarith) hs
      have h1 : total p D 1 ≤ 4*b := by apply hmax.trans; apply max_le <;> linarith
      linarith
  · exact (incomplete_loss x p hp d h).trans hb.le

theorem tape_saturates {R : Type} [Fintype R] (w : R → ℝ) (nn : ∀ r, 0 ≤ w r)
    (norm : ∑ r, w r = 1) (f : R → ℝ) (b : ℝ) (cap : ∀ r, f r ≤ b)
    (win : b ≤ ∑ r, w r * f r) (r : R) (hr : 0 < w r) : b ≤ f r := by
  have hh : w r * (b - f r) ≤ ∑ i, w i * (b - f i) := by
    apply single_le_sum (f := fun i => w i * (b - f i)) _ (mem_univ r)
    exact fun i _ => mul_nonneg (nn i) (sub_nonneg.mpr (cap i))
  simp only [mul_sub,sum_sub_distrib,← sum_mul,norm,one_mul] at hh
  have hn : w r * (b-f r) ≤ 0 := by linarith
  by_contra! he
  exact (not_lt_of_ge hn) (mul_pos hr (sub_pos.mpr he))

theorem cache_injective {I T M R : Type} [Fintype R]
    (task : T → Site → I) (cover : ∀ i, ∃ t j, task t j = i)
    (w : R → ℝ) (nn : ∀ r, 0 ≤ w r) (norm : ∑ r, w r = 1)
    (E : R → (I → Bool) → M) (D : R → M → T → Leaf → Setting)
    (p : R → (I → Bool) → T → Law)
    (valid : ∀ r x t, Valid (p r x t)) (b : ℝ) (hb : 3/4 < b)
    (first : ∀ r x t, Split (p r x t) 1 1 ∨ Split (p r x t) b 0)
    (win : ∀ x t, b ≤ ∑ r, w r * average (x ∘ task t) (p r x t) (D r (E r x) t))
    (r : R) (hr : 0 < w r) : Function.Injective (E r) := by
  have full (x : I → Bool) (t : T) : contains (D r (E r x) t) (x ∘ task t) := by
    have hs := tape_saturates w nn norm
      (fun u => average (x ∘ task t) (p u x t) (D u (E u x) t))
      b (fun u => internal_bound _ _ (valid u x t) _ b hb (first u x t)) (win x t) r hr
    by_contra he
    exact (not_lt_of_ge (hs.trans (incomplete_loss _ _ (valid r x t) _ he))) hb
  intro x y eq
  funext i
  obtain ⟨t,j,rfl⟩ := cover i
  have hx := full x t
  rw [eq] at hx
  exact congrFun (unique_center _ _ _ hx (full y t)) j

end Drift
#print axioms Drift.distinct_settings
#print axioms Drift.covers_four
#print axioms Drift.unique_center
#print axioms Drift.incomplete_loss
#print axioms Drift.internal_bound
#print axioms Drift.tape_saturates
#print axioms Drift.cache_injective
