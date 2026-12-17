import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A signed uniform midpoint DAC and an additive, per-tick adversarial S&H error.
The uncertainty guarantee is uniform over the specified slope range and source amplitude. -/
namespace M6.RomAndSlope
noncomputable section

/-- w-bit midpoint code, with full scale [-A,A]. The formula includes w=0. -/
def slope (w : ℕ) (A : ℝ) (i : Fin (2^w)) : ℝ :=
  -A + (2*(i.val : ℝ)+1)*(A/(2:ℝ)^w)

theorem slope_bounded (w : ℕ) {A : ℝ} (hA : 0 ≤ A) (i : Fin (2^w)) :
    |slope w A i| ≤ A := by
  let h := A/(2:ℝ)^w
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hi : (i.val:ℝ)+1 ≤ (2:ℝ)^w := by exact_mod_cast i.isLt
  have hm := mul_le_mul_of_nonneg_right hi hh
  have span : (2:ℝ)^w*h = A := by dsimp [h]; field_simp
  change abs (-A + (2*(i.val:ℝ)+1)*h) ≤ A
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg (Nat.cast_nonneg i.val : 0 ≤ (i.val:ℝ)) hh],
    by nlinarith⟩

private theorem mesh (n : ℕ) (d x : ℝ) (hn : 0 < n)
    (hx : 0 ≤ x) (hb : x ≤ (n:ℝ)*d) :
    ∃ i : Fin n, (i.val:ℝ)*d ≤ x ∧ x ≤ ((i.val:ℝ)+1)*d := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : (n:ℝ)*d ≤ x
    · exact ⟨⟨n, Nat.lt_succ_self _⟩, h, by simpa using hb⟩
    · have hp : 0 < n := by
        by_contra! hz
        simp_all; linarith
      obtain ⟨i,hl,hr⟩ := ih hp (le_of_not_ge h)
      exact ⟨i.castSucc,hl,hr⟩

theorem slope_cover (w : ℕ) {A a : ℝ} (ha : |a| ≤ A) :
    ∃ i : Fin (2^w), |slope w A i - a| ≤ A/(2:ℝ)^w := by
  let h := A/(2:ℝ)^w
  have span : (((2^w : ℕ):ℝ))*(2*h) = 2*A := by
    dsimp [h]; push_cast; field_simp
  obtain ⟨i,hl,hr⟩ := mesh (2^w) (2*h) (a+A) (by positivity)
    (by have := (abs_le.mp ha).1; linarith)
    (by rw [span]; have := (abs_le.mp ha).2; linarith)
  refine ⟨i, abs_le.mpr ⟨?_,?_⟩⟩ <;>
    unfold slope <;> dsimp [h] at hl hr <;> linarith

/-- At the negative rail every reproduction value is at least one half-step away. -/
theorem slope_radius_sharp (w : ℕ) {A : ℝ} (hA : 0 ≤ A) (i : Fin (2^w)) :
    A/(2:ℝ)^w ≤ |slope w A i - (-A)| := by
  have hh : 0 ≤ A/(2:ℝ)^w := by positivity
  have hp : 0 ≤ (i.val:ℝ)*(A/(2:ℝ)^w) := by positivity
  apply le_trans _ (le_abs_self _)
  unfold slope
  linarith

def radius (w : ℕ) (A U δ : ℝ) := (A/(2:ℝ)^w)*U + δ

/-- Error relative to the same ideal (possibly Gaussian-noisy) held sample. -/
theorem held_error {a aq u v e U η δ : ℝ} (ha : |aq-a| ≤ η) (hu : |u| ≤ U)
    (he : |e| ≤ δ) : |(v-aq*u+e)-(v-a*u)| ≤ η*U+δ := by
  rw [show (v-aq*u+e)-(v-a*u) = -(aq-a)*u+e by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_neg]
  exact add_le_add (mul_le_mul ha hu (abs_nonneg _) ((abs_nonneg _).trans ha)) he

theorem quantized_held_error (w : ℕ) {A a U δ : ℝ} (ha : |a| ≤ A) :
    ∃ i : Fin (2^w), ∀ u v e : ℝ, |u| ≤ U → |e| ≤ δ →
      |(v-slope w A i*u+e)-(v-a*u)| ≤ radius w A U δ := by
  obtain ⟨i,hi⟩ := slope_cover w ha
  exact ⟨i,fun _ _ _ hu he => held_error hi hu he⟩

theorem rail_attains (w : ℕ) {A U δ v : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U)
    (hδ : 0 ≤ δ) :
    |(v-slope w A 0*U-δ)-(v-(-A)*U)| = radius w A U δ := by
  have hp : 0 ≤ (A/(2:ℝ)^w)*U+δ := by positivity
  simp only [slope, Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, one_mul, radius]
  rw [show v-(-A+A/(2:ℝ)^w)*U-δ-(v- -A*U) = -((A/(2:ℝ)^w)*U+δ) by ring,
      abs_neg, abs_of_nonneg hp]

/-- A legal cut distinguishes *all* perturbations of two ordered values exactly
when it lies in the left-open, right-closed safe window (ties go high). -/
theorem robust_cut_iff {x y c E : ℝ} (hE : 0 ≤ E) :
    ((∀ e : ℝ, |e| ≤ E → x+e < c) ∧ (∀ e : ℝ, |e| ≤ E → c ≤ y+e)) ↔
      x+E < c ∧ c ≤ y-E := by
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨hl E (le_of_eq (abs_of_nonneg hE)),
      by simpa [sub_eq_add_neg] using hr (-E) (by simp [abs_of_nonneg hE])⟩
  · rintro ⟨hl,hr⟩
    constructor <;> intro e he <;> obtain ⟨h1,h2⟩ := abs_le.mp he <;> linarith

/-- Even an arbitrary noiseless digital postprocessor cannot split touching
closed uncertainty intervals. A midpoint comparison suffices for disjoint ones. -/
theorem robust_binary_iff {x y E : ℝ} (hxy : x ≤ y) (hE : 0 ≤ E) :
    (∃ f : ℝ → Bool, ∀ e : ℝ, |e| ≤ E → f (x+e) = false ∧ f (y+e) = true) ↔
    2*E < y-x := by
  constructor
  · rintro ⟨f,h⟩
    by_contra! hb
    have he : |(y-x)/2| ≤ E := abs_le.mpr ⟨by linarith,by linarith⟩
    have hl := (h _ he).1
    have hr := (h _ (by simpa only [abs_neg] using he : |(-((y-x)/2))| ≤ E)).2
    rw [show x+(y-x)/2 = y+(-((y-x)/2)) by ring] at hl
    simp_all
  · intro hg
    refine ⟨fun z => decide ((x+y)/2 ≤ z),?_⟩
    intro e he
    obtain ⟨h1,h2⟩ := abs_le.mp he
    simp [show ¬ (x+y)/2 ≤ x+e by linarith, show (x+y)/2 ≤ y+e by linarith]

/-- Exact packing criterion for n+1 robust levels in a range of length L.
Physical thresholds are free in this statement. A finite port must hit each safe window. -/
theorem robust_packing {n : ℕ} (hn : 0 < n) {L E : ℝ} :
    (∃ x : ℕ → ℝ, 0 ≤ x 0 ∧ x n ≤ L ∧ ∀ j < n, 2*E < x (j+1)-x j) ↔
    (n:ℝ)*(2*E) < L := by
  constructor
  · rintro ⟨x,h0,hL,hx⟩
    have chain (m : ℕ) (hm : m ≤ n) : x 0+(m:ℝ)*(2*E) ≤ x m := by
      induction m with
      | zero => simp
      | succ j ih =>
        have h := hx j (by omega)
        have h' := ih (by omega)
        push_cast
        linarith
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have h := chain j (by omega)
    have h' := hx j (by omega)
    push_cast
    linarith
  · intro h
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have gap : 2*E < L/n := (lt_div_iff₀ hp).mpr (by nlinarith)
    refine ⟨fun j => (j:ℝ)*(L/n), by simp, ?_, ?_⟩
    · exact le_of_eq (by field_simp)
    · intro j _
      push_cast
      linarith

#print axioms slope_cover
#print axioms slope_bounded
#print axioms slope_radius_sharp
#print axioms quantized_held_error
#print axioms rail_attains
#print axioms robust_cut_iff
#print axioms robust_binary_iff
#print axioms robust_packing
end
end M6.RomAndSlope

