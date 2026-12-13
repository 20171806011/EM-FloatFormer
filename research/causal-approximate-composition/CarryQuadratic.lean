import CarryPanels
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I : Type} [Fintype I] [LinearOrder I]
variable {q p : Law I} {u : I → ℝ}

def beneath (p : Law I) (u : I → ℝ) := ∀ i, cdf p i ≤ u i

def energy (q : Law I) (p : I → ℝ) := ∑ i, p i ^2 / q.p i

def Minimal (q p : Law I) (u : I → ℝ) :=
  beneath p u ∧ ∀ r : Law I, beneath r u → energy q p.p ≤ energy q r.p

theorem energy_min (q : Law I) (a : ∃ p : Law I, beneath p u) :
    ∃ p : Law I, Minimal q p u := by
  let H := {p : I → ℝ | ∀ i, p i ∈ Set.Icc (0:ℝ) 1}
  let S := {p : I → ℝ | ∑ i, p i = 1}
  let C (i : I) := {p : I → ℝ | ∑ x ∈ univ.filter (· ≤ i), p x ≤ u i}
  let K := (H ∩ S) ∩ ⋂ i, C i
  have ch : IsCompact H := isCompact_pi_infinite fun _ => isCompact_Icc
  have cs : IsClosed S := isClosed_eq
    (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
  have cc : ∀ i, IsClosed (C i) := fun _ => isClosed_le
    (continuous_finsetSum _ (fun j _ => continuous_apply j)) continuous_const
  have ck : IsCompact K := (ch.inter_right cs).inter_right (isClosed_iInter cc)
  have eq (p : Law I) (g : beneath p u) : p.p ∈ K := by
    refine ⟨⟨fun i => ⟨p.nn _,?_⟩,p.total⟩,Set.mem_iInter.mpr g⟩
    exact (single_le_sum (f := p.p) (fun _ _ => p.nn _) (mem_univ i)).trans_eq p.total
  obtain ⟨r,h⟩ := a
  have c : Continuous (energy q) := continuous_finsetSum _
    (fun i _ => (show Continuous fun x : I → ℝ => x i ^2 from (continuous_apply i).pow 2).div_const (q.p i))
  obtain ⟨x,g,w⟩ := ck.exists_isMinOn ⟨r.p,eq r h⟩ c.continuousOn
  let p : Law I := ⟨x,fun i => (g.1.1 i).1,g.1.2⟩
  exact ⟨p,Set.mem_iInter.mp g.2,fun t b => w (eq t b)⟩

variable {i j : I} {a : ℝ}

def move (p : Law I) (i j : I) (a : ℝ) (n : 0 ≤ a) (h : a ≤ p.p i) : Law I where
  p k := p.p k - (if k = i then a else 0) + (if k = j then a else 0)
  nn k := by
    by_cases e : k = i
    · subst k; simp only [ite_true]; split <;> linarith
    · have w := p.nn k
      simp only [e,ite_false]; split <;> linarith
  total := by simp [sum_add_distrib,sum_sub_distrib,p.total]

theorem move_cdf (n : 0 ≤ a) (h : a ≤ p.p i) (k : I) :
    cdf (move p i j a n h) k =
      cdf p k - (if i ≤ k then a else 0) + (if j ≤ k then a else 0) := by
  simp [move,cdf,sum_add_distrib,sum_sub_distrib]

theorem move_effect (q : Law I) (n : 0 ≤ a) (h : a ≤ p.p i) (d : i ≠ j) :
    energy q (move p i j a n h).p =
      energy q p.p - 2*a*(p.p i/q.p i - p.p j/q.p j) +
      a^2*(1/q.p i + 1/q.p j) := by
  have w (k : I) : (move p i j a n h).p k ^ 2 / q.p k =
      p.p k ^ 2 / q.p k + (if k = i then (a^2-2*a*p.p i)/q.p i else 0) +
        (if k = j then (a^2+2*a*p.p j)/q.p j else 0) := by
    by_cases e : k = i
    · subst k; simp [move,d]; ring
    by_cases l : k = j
    · subst k; simp [move,e]; ring
    simp [move,e,l]
  unfold energy
  simp only [w,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  ring

/-- If the i-th likelihood is larger than the j-th, there is a strictly
profitable transfer of arbitrarily small positive size from i to j. -/
theorem profitable (full : ∀ i, 0 < q.p i)
    (ord : p.p j/q.p j < p.p i/q.p i) {b : ℝ} (pos : 0 < b) :
    ∃ (a : ℝ) (n : 0 ≤ a) (h : a ≤ p.p i),
      a ≤ b ∧ energy q (move p i j a n h).p < energy q p.p := by
  have neq : i ≠ j := fun d => ord.ne (by rw [d])
  have p₀ : 0 < p.p i := by
    have t := (lt_div_iff₀ (full i)).mp ((div_nonneg (p.nn j) (full j).le).trans_lt ord)
    simpa using t
  let d := p.p i/q.p i - p.p j/q.p j
  let t := 1/q.p i + 1/q.p j
  have h : 0 < t := add_pos (one_div_pos.mpr (full _)) (one_div_pos.mpr (full _))
  let a := min b (min (p.p i) (d/t))
  have n : 0 < a := lt_min pos (lt_min p₀ (div_pos (sub_pos.mpr ord) h))
  have k : a ≤ p.p i := (min_le_right _ _).trans (min_le_left _ _)
  have u : a*t ≤ d := (le_div_iff₀ h).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a,n.le,k,min_le_left _ _,?_⟩
  rw [move_effect q n.le k neq]
  change energy q p.p - 2*a*d + a^2*t < _
  linarith [mul_le_mul_of_nonneg_left u n.le,mul_pos n (show 0 < d from sub_pos.mpr ord)]

theorem ratio_order (g : Minimal q p u) (full : ∀ i, 0 < q.p i) :
    Monotone (fun i => p.p i/q.p i) := by
  intro i j h
  by_contra! bad
  obtain ⟨a,n,w,_,l⟩ := profitable full bad zero_lt_one
  apply l.not_ge
  apply g.2
  intro k
  rw [move_cdf]
  apply le_trans _ (g.1 k)
  by_cases d : j ≤ k
  · simp only [h.trans d,d,ite_true]
    linarith
  · simp only [d,ite_false]
    split <;> linarith

theorem kink_contact (g : Minimal q p u) (full : ∀ i, 0 < q.p i)
    (ord : p.p i/q.p i < p.p j/q.p j)
    (near : ∀ k, i < k → j ≤ k) : cdf p i = u i := by
  apply le_antisymm (g.1 i)
  by_contra! bad
  obtain ⟨a,n,w,r,l⟩ := profitable full ord (sub_pos.mpr bad)
  apply l.not_ge
  apply g.2
  intro k
  rw [move_cdf]
  have v := g.1 k
  rcases lt_trichotomy k i with d | d | d
  · simp only [not_le.mpr d,ite_false]
    split <;> linarith
  · subst k
    split <;> split <;> linarith
  · simp [near k d,d.le,v]

end Carry

#print axioms Carry.energy_min
#print axioms Carry.move_cdf
#print axioms Carry.move_effect
#print axioms Carry.profitable
#print axioms Carry.ratio_order
#print axioms Carry.kink_contact
