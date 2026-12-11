import Load
import Mathlib.Tactic.FieldSimp

/-! Same-noise transfer of a finite-alphabet witness, preserving the slot
schedule, write legality and the terminal sensor menu. -/

noncomputable section
namespace Transfer
open Receipt Joint

variable {I X Y M U V K Q A : Type}

def lin [Fintype I] (w x : I → ℝ) := ∑ i, w i * x i

theorem aggregate [Fintype I] {w x y : I → ℝ} {c L h : ℝ}
    (hn : ∑ i, |w i| ≤ L) (hh : 0 ≤ h) (he : ∀ i, |y i - c * x i| ≤ h) :
    |lin w y - c * lin w x| ≤ L * h := by
  have hsum : lin w y - c * lin w x = ∑ i, w i * (y i - c * x i) := by
    unfold lin
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hn hh)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)

theorem read_ok {r a a' c h σ : ℝ} (hc : 0 < c) (hs : c * σ + h ≤ σ)
    (hd : |a' - c * a| ≤ h) (hr : |r - a| ≤ σ) : |c * r - a'| ≤ σ := by
  apply (abs_sub_le _ (c * a) _).trans
  rw [← mul_sub, abs_mul, abs_of_pos hc, abs_sub_comm (c * a)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hr hc.le) hd).trans hs

theorem answer_ok {r q q' c h e : ℝ} (hc : 0 < c)
    (hd : |q' - c * q| ≤ h) (hr : |r - q'| ≤ e) :
    |r / c - q| ≤ (e + h) / c := by
  rw [div_sub' hc.ne', abs_div, abs_of_pos hc]
  exact div_le_div_of_nonneg_right
    ((abs_sub_le _ q' _).trans (add_le_add hr hd)) hc.le

/-- G is the target game, H the finite or approximate model. R is solely
an analyst's relation. It is never read by the machine. -/
theorem simulate (G : Game X M U K Q A) (H : Game Y M V K Q A)
    (rnd : U → V) (R : ℕ → X → Y → Prop)
    (hm : H.m₀ = G.m₀) (ht : H.T = G.T) (hk : H.slot = G.slot)
    (hw : ∀ t m u n, H.legal t m (rnd u) n → G.legal t m u n)
    (hp : ∀ p, H.P p → G.P p)
    (h0 : R 0 G.x₀ H.x₀)
    (hstep : ∀ t, t < G.T → ∀ x y, R t x y → ∀ u,
      R (t+1) (G.step t u x) (H.step t (rnd u) y))
    {c δ d σ e : ℝ} (hc : 0 < c) (hs : c * σ + δ ≤ σ)
    (ha : ∀ x y, R G.T x y → ∀ a, |H.probe a y - c * G.probe a x| ≤ δ)
    (hq : ∀ x y, R G.T x y → ∀ q, |H.ask q y - c * G.ask q x| ≤ d) :
    wins H σ e → wins G σ ((e + d) / c) := by
  rintro ⟨f,p,g,pmenu,written,hg⟩
  let F : K → M → U → M := fun k m u => f k m (rnd u)
  have rel : ∀ t m x, x ∈ reached G F t m → t ≤ G.T →
      ∃ y ∈ reached H f t m, R t x y := by
    intro t m x h
    change Path G.x₀ G.m₀ G.step G.slot F t m x at h
    induction h with
    | start =>
      intro _
      refine ⟨H.x₀, ?_, h0⟩
      rw [← hm]
      exact Path.start
    | @next t m x h u ih =>
      intro hT
      obtain ⟨y,hy,hr⟩ := ih (Nat.le_of_succ_le hT)
      refine ⟨H.step t (rnd u) y, ?_, hstep t hT x y hr u⟩
      change H.step t (rnd u) y ∈ reached H f (t+1) (f (G.slot t) m (rnd u))
      rw [← hk]
      exact Path.next hy (rnd u)
  refine ⟨F,p,fun m q r => g m q (c * r) / c,hp _ pmenu,?_,?_⟩
  · intro t hT m x hx u
    obtain ⟨y,hy,_⟩ := rel t m x hx (Nat.le_of_lt hT)
    have hw' := written t (by rwa [ht]) m y hy (rnd u)
    rw [hk] at hw'
    exact hw _ _ _ _ hw'
  · intro m q x hx r hr
    obtain ⟨y,hy,hxy⟩ := rel G.T m x hx le_rfl
    rw [← ht] at hy
    exact answer_ok hc (hq x y hxy q) (hg m q y hy (c * r)
      (read_ok hc hs (ha x y hxy _) hr))

theorem shrink {d σ : ℝ} (hd : 0 ≤ d) (hlt : d < σ) :
    0 < 1 - d / σ ∧ 1 - d / σ ≤ 1 ∧ (1 - d / σ) * σ + d = σ := by
  have hp : 0 < σ := lt_of_le_of_lt hd hlt
  refine ⟨sub_pos.mpr ((div_lt_one hp).mpr hlt), ?_, ?_⟩
  · linarith [div_nonneg hd hp.le]
  · rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    ring

/-- Rearrangement gives a linear, nonasymptotic convergence modulus. -/
theorem error_gap {d σ E e : ℝ} (hd : 0 ≤ d) (hlt : d < σ)
    (hu : E ≤ (e + d) / (1 - d / σ)) : E - e ≤ d * (1 + E / σ) := by
  have h := (le_div_iff₀ (shrink hd hlt).1).mp hu
  have hh : E * (d / σ) = d * (E / σ) := by ring
  rw [mul_sub, mul_one, hh] at h
  linarith

/-- Arbitrarily fine same-noise brackets certify feasibility at the boundary
when E is attained; applied with grid feasibility e ≤ target. -/
theorem all_fine {σ E target : ℝ} (hs : 0 < σ) (hE : 0 ≤ E)
    (h : ∀ δ > (0 : ℝ), ∃ d e : ℝ, 0 ≤ d ∧ d < δ ∧ d < σ ∧
      E ≤ (e + d) / (1 - d / σ) ∧ e ≤ target) : E ≤ target := by
  apply le_of_forall_pos_le_add
  intro η hη
  have hpos : 0 < 1 + E / σ := by linarith [div_nonneg hE hs.le]
  obtain ⟨d,e,hd,hδ,hlt,hu,he⟩ := h (η / (1 + E / σ)) (div_pos hη hpos)
  linarith [error_gap hd hlt hu, (lt_div_iff₀ hpos).mp hδ]

end Transfer

#print axioms Transfer.aggregate
#print axioms Transfer.read_ok
#print axioms Transfer.answer_ok
#print axioms Transfer.simulate
#print axioms Transfer.shrink
#print axioms Transfer.error_gap
#print axioms Transfer.all_fine

