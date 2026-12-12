import Regret
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Pi

noncomputable section
namespace Spectral

variable {M A : Type} [Fintype M]

def shade (w : List Bool) : ℕ :=
  if (w.reverse[1]?).getD false then 2
  else if (w.reverse[2]?).getD false then 1 else 0

def threeBits (j : ℕ) : List Bool := [decide (j%8 ≥ 4), decide (j%4 ≥ 2), decide (j%2 = 1)]

def sig (j : Fin 6) : ℕ × ℕ :=
  (shade (threeBits j), shade (threeBits j ++ [false]))

theorem six_signatures : ∀ i j : Fin 6, sig i = sig j → i = j := by decide

theorem six_lower (P : Machine Bool M A)
    (h : ∀ v w, state P v = state P w → shade v = shade w) :
    6 ≤ Fintype.card M := by
  rw [← Fintype.card_fin 6]
  refine Fintype.card_le_of_injective (fun j : Fin 6 => state P (threeBits j)) ?_
  intro i j he
  exact six_signatures i j (Prod.ext (h _ _ he) (h _ _ (equal_future P he [false])))

theorem four_objects {a b c d : M}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : 4 ≤ Fintype.card M := by
  classical
  let S : Finset M := {a,b,c,d}
  have he : S.card = 4 := by
    simp [S, Finset.card_insert_of_notMem, ab,ac,ad,bc,bd,cd]
  exact he ▸ Finset.card_le_univ S

/-- Only current and one-step conflicts are used, but closure forces a fourth name. -/
theorem four_lower (P : Machine Bool M A)
    (h : ∀ v w, shade v = 0 → shade w = 2 → state P v ≠ state P w) :
    4 ≤ Fintype.card M := by
  let a := threeBits 0
  let b := threeBits 1
  let c := threeBits 2
  let d := threeBits 3
  have ab : state P a ≠ state P b := fun he =>
    h (a++[false]) (b++[false]) rfl rfl (equal_future P he [false])
  by_cases hd : state P c = state P d
  · let f := d++[false]
    have df : state P d ≠ state P f := by
      intro he
      have hfc : state P (c++[false]) = state P d := (equal_future P hd [false]).trans he.symm
      exact h (c++[false,false]) f rfl rfl (equal_future P hfc [false])
    exact four_objects ab (h a d rfl rfl) (h a f rfl rfl)
      (h b d rfl rfl) (h b f rfl rfl) df
  · exact four_objects ab (h a c rfl rfl) (h a d rfl rfl)
      (h b c rfl rfl) (h b d rfl rfl) hd

theorem three_lower (code : List Bool → M)
    (h : ∀ v w s, shade (v++s) = 0 → shade (w++s) = 2 → code v ≠ code w) :
    3 ≤ Fintype.card M := by
  classical
  let a := threeBits 0
  let b := threeBits 1
  let c := threeBits 2
  have ab := h a b [false] rfl rfl
  have ac := h a c [] rfl rfl
  have bc := h b c [] rfl rfl
  let S : Finset M := {code a,code b,code c}
  have he : S.card = 3 := by simp [S,Finset.card_insert_of_notMem,ab,ac,bc]
  exact he ▸ Finset.card_le_univ S

variable {U E Z X : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

omit [InnerProductSpace ℝ Z] in
theorem two_centers (a x y : Z) : dist x y ^ 2 ≤ 2*(dist x a ^ 2 + dist y a ^ 2) := by
  have ht := dist_triangle_right x y a
  have hp := dist_nonneg (x := x) (y := y)
  nlinarith [sq_nonneg (dist x a - dist y a)]

theorem exact_radius (H : Channel X U E) (T : Outer U E Z) (hg : H.gapRatio = 0)
    (x y : X) (p : Policy U E) :
    dist (feature H T x) (feature H T y) ^ 2 ≤ 2*(cost H x p + cost H y p) := by
  have hh (u : X) (b : E) :
      dist (feature H T u) (T.make (probeVec p.command) b)^2 ≤ lossPart H u p.command b := by
    simpa [hg] using (sandwich H T u p.command b).1
  have ht (b : E) := (two_centers (T.make (probeVec p.command) b)
    (feature H T x) (feature H T y)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hh x b) (hh y b)) (by norm_num))
  rw [cost,cost]
  linarith [ht p.plus,ht (-p.minus)]

theorem radius_four (F : X → Bool → X) (x₀ : X)
    (H : Channel X U E) (T : Outer U E Z) (hg : H.gapRatio = 0) (e : ℝ)
    (far : ∀ v w, shade v = 0 → shade w = 2 →
      4*e < dist (feature H T (advance F x₀ v)) (feature H T (advance F x₀ w))^2)
    (P : Machine Bool M (Policy U E)) (hs : Succeeds F x₀ (cost H) P e) :
    4 ≤ Fintype.card M := by
  apply four_lower P
  intro v w hv hw he
  have h₁ := hs v
  rw [he] at h₁
  linarith [hs w,far v w hv hw,exact_radius H T hg
    (advance F x₀ v) (advance F x₀ w) (P.plan (state P w))]

theorem adjacent_radius :
    ((1-(3:ℝ)/5)^2 + (4/5:ℝ)^2)/4 = 1/5 ∧
      ((4/5+4/5:ℝ)^2)/4 = 16/25 ∧
      ((4/5:ℝ)^2 + (2/5:ℝ)^2) = 4/5 := by norm_num

theorem radius_six (F : X → Bool → X) (x₀ : X)
    (H : Channel X U E) (T : Outer U E Z) (hg : H.gapRatio = 0) (e : ℝ)
    (far : ∀ v w, shade v ≠ shade w →
      4*e < dist (feature H T (advance F x₀ v)) (feature H T (advance F x₀ w))^2)
    (P : Machine Bool M (Policy U E)) (hs : Succeeds F x₀ (cost H) P e) :
    6 ≤ Fintype.card M := by
  apply six_lower P
  intro v w he
  by_contra hn
  have h₁ := hs v
  rw [he] at h₁
  linarith [hs w, far v w hn,exact_radius H T hg
    (advance F x₀ v) (advance F x₀ w) (P.plan (state P w))]

theorem no_receipt (H : Channel X U E) (x : X) (a : Probe U) (b : E) :
    cost H x ⟨a,b,b⟩ = ‖b‖^2 + ‖slope H x‖^2 := by
  simp only [cost,lossPart,norm_neg,inner_neg_left]
  ring

end Spectral

#print axioms Spectral.six_signatures
#print axioms Spectral.six_lower
#print axioms Spectral.four_objects
#print axioms Spectral.four_lower
#print axioms Spectral.three_lower
#print axioms Spectral.two_centers
#print axioms Spectral.exact_radius
#print axioms Spectral.radius_four
#print axioms Spectral.adjacent_radius
#print axioms Spectral.radius_six
#print axioms Spectral.no_receipt
