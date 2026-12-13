import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Card

noncomputable section
namespace Spectral

variable {X U Y M A : Type} [PseudoMetricSpace Y]

/-- Time flows from head to tail. -/
def advance (F : X → U → X) (x : X) (w : List U) : X := w.foldl F x

theorem advance_nil (F : X → U → X) (x : X) : advance F x [] = x := rfl

theorem advance_cons (F : X → U → X) (x : X) (u : U) (w : List U) :
    advance F x (u :: w) = advance F (F x u) w := rfl

theorem advance_append (F : X → U → X) (x : X) (v w : List U) :
    advance F x (v ++ w) = advance F (advance F x v) w :=
  List.foldl_append

/-- The same time-independent name transition must serve every extension. -/
structure Machine (U M A : Type) where
  start : M
  step : M → U → M
  plan : M → A

def state (P : Machine U M A) (w : List U) : M := advance P.step P.start w

theorem equal_future (P : Machine U M A) {v w : List U} (h : state P v = state P w)
    (s : List U) : state P (v ++ s) = state P (w ++ s) := by
  unfold state at *
  rw [advance_append, advance_append, h]

/-- Quantitative identification of the optimal decision, up to a pseudometric. -/
structure Experiment (X Y A : Type) [PseudoMetricSpace Y] where
  target : X → Y
  image : A → Y
  regret : X → A → ℝ
  lo : ℝ
  hi : ℝ
  positive : 0 < lo
  upper_nonneg : 0 ≤ hi
  lower : ∀ x a, lo * dist (target x) (image a) ^ 2 ≤ regret x a
  select : X → A
  attain : ∀ x y, regret x (select y) ≤ hi * dist (target x) (target y) ^ 2

def Succeeds (F : X → U → X) (x₀ : X) (L : X → A → ℝ) (P : Machine U M A)
    (e : ℝ) : Prop := ∀ w, L (advance F x₀ w) (P.plan (state P w)) ≤ e

def Close (F : X → U → X) (g : X → Y) (x y : X) (r : ℝ) : Prop :=
  ∀ w, dist (g (advance F x w)) (g (advance F y w)) ≤ r

def Short (F : X → U → X) (g : X → Y) (N : ℕ) (x y : X) (r : ℝ) : Prop :=
  ∀ w, w.length ≤ N → dist (g (advance F x w)) (g (advance F y w)) ≤ r

theorem of_quad {a d r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (h : a*d^2 ≤ a*r^2) :
    d ≤ r := by
  have hq := (mul_le_mul_iff_right₀ ha).mp h
  nlinarith

theorem common_plan (E : Experiment X Y A) (x y : X) (a : A)
    {r : ℝ} (hr : 0 ≤ r) (hx : E.regret x a ≤ E.lo*r^2)
    (hy : E.regret y a ≤ E.lo*r^2) :
    dist (E.target x) (E.target y) ≤ 2*r := by
  have h₁ := of_quad E.positive hr ((E.lower x a).trans hx)
  have h₂ := of_quad E.positive hr ((E.lower y a).trans hy)
  have h₃ := dist_triangle_right (E.target x) (E.target y) (E.image a)
  linarith

theorem collision (E : Experiment X Y A) (F : X → U → X) (x₀ : X)
    (P : Machine U M A) {r : ℝ} (hr : 0 ≤ r)
    (hs : Succeeds F x₀ E.regret P (E.lo*r^2))
    {v w : List U} (h : state P v = state P w) :
    Close F E.target (advance F x₀ v) (advance F x₀ w) (2*r) := by
  intro s
  have h₁ := hs (v ++ s)
  have h₂ := hs (w ++ s)
  rw [advance_append, equal_future P h] at h₁
  rw [advance_append] at h₂
  exact common_plan E _ _ _ hr h₁ h₂

theorem packing (E : Experiment X Y A) (F : X → U → X) (x₀ : X)
    (P : Machine U M A) {r : ℝ} (hr : 0 ≤ r)
    (hs : Succeeds F x₀ E.regret P (E.lo*r^2))
    {I : Type} [Fintype I] [Fintype M] (v : I → List U)
    (hsep : ∀ i j, i ≠ j → ¬Close F E.target
      (advance F x₀ (v i)) (advance F x₀ (v j)) (2*r)) :
    Fintype.card I ≤ Fintype.card M := by
  apply Fintype.card_le_of_injective (fun i => state P (v i))
  intro i j hij
  by_contra hn
  exact (hsep i j hn) (collision E F x₀ P hr hs hij)

/-- Even for non-injective state descriptions, every actual machine induces a cover. -/
theorem from_machine (E : Experiment X Y A) (F : X → U → X) (x₀ : X)
    (P : Machine U M A) {r : ℝ} (hr : 0 ≤ r)
    (hs : Succeeds F x₀ E.regret P (E.lo*r^2)) :
    ∃ c : M → X, ∀ w, Close F E.target (advance F x₀ w) (c (state P w)) (2*r) := by
  classical
  have hex (m : M) : ∃ v : List U, (∃ w, state P w = m) → state P v = m := by
    by_cases h : ∃ w, state P w = m
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨[], fun h' => (h h').elim⟩
  choose v hv using hex
  refine ⟨fun m => advance F x₀ (v m), ?_⟩
  intro w
  exact collision E F x₀ P hr hs (hv (state P w) ⟨w, rfl⟩).symm

end Spectral

#print axioms Spectral.advance_nil
#print axioms Spectral.advance_cons
#print axioms Spectral.advance_append
#print axioms Spectral.equal_future
#print axioms Spectral.of_quad
#print axioms Spectral.common_plan
#print axioms Spectral.collision
#print axioms Spectral.packing
#print axioms Spectral.from_machine
