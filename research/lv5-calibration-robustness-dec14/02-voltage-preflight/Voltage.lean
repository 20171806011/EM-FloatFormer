import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Voltage
/- Upper-case M denotes the *second* likelihood weight; B and C are the
   intercept and slope of the score as functions of wrong-arm agreement.
   Bounds on the actual logs are checked separately by rational series. -/
def P : ℝ := 2/9
def Q : ℝ := 8/39
def d : ℝ := 1/100
def outer : ℝ := 9/14

theorem score_ledger (K B C L M N z f₁ f₂ f₃ w₁ w₂ w₃ : ℝ) :
    (K - L*f₁ - M*f₂ - N*f₃) -
    (K - L*w₁ - M*w₂ - N*w₃ - (B + C*z)) =
      B + C*z + L*(w₁-f₁) + M*(w₂-f₂) + N*(w₃-f₃) := by ring

/- half=true denotes the lower half. For the wrong control, after y1=true
   the larger interval is used. If t=false, X lies in the central strip. -/
theorem wrong_truth (half t e₁ : Bool) :
    let y := xor half e₁
    let inWindow := if y then (half || !t) else (half && t)
    (inWindow != y) = (t && e₁) := by decide +revert

theorem nominal : 1 - Q - (1-2*Q)*outer*P = 194/273 := by
  norm_num [P,Q,outer]

/- p = first error; u/v = errors for the second command used by W
   when the first response is right/wrong, at the SAME truth position. -/
def g (C M t p u v : ℝ) :=
  C*((1-p)*(1-u)+p*((1-t)*(1-v)+t*v)) + M*(1-2*p)*(u-v)

theorem g_step (C M t p u v U V : ℝ) :
    g C M t p u v - g C M t p U V =
    (M*(1-2*p) - C*(1-p))*(u-U) +
    (M*(1-2*p) - C*p*(2*t-1))*(V-v) := by
  unfold g
  ring

theorem command_min {C M t p u v : ℝ} (c₀ : 0 ≤ C) (c₁ : C ≤ 1297/1000)
    (m₀ : 1954/1000 ≤ M) (hp : P-d ≤ p) (hp' : p ≤ P+d) (ht : t ≤ 1)
    (hu : Q-d ≤ u) (hv : v ≤ Q+d) : g C M t p (Q-d) (Q+d) ≤ g C M t p u v := by
  have pl : 0 ≤ p := by unfold P d at hp; linarith
  have ph : p ≤ 1/2 := by unfold P d at hp'; linarith
  have hc : C*(1-p) ≤ M*(1-2*p) := by
    have H := mul_le_mul_of_nonneg_right c₁ (show 0 ≤ 1-p by linarith)
    have J := mul_le_mul_of_nonneg_right m₀ (show 0 ≤ 1-2*p by linarith)
    unfold P d at hp'
    linarith only [H,J,hp']
  have he : C*p*(2*t-1) ≤ C*(1-p) := by
    calc
      _ ≤ C*p*1 := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg c₀ pl)
      _ ≤ C*(1-p) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) c₀
  apply sub_nonneg.mp
  rw [g_step]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hu))
    (mul_nonneg (sub_nonneg.mpr (he.trans hc)) (sub_nonneg.mpr hv))

theorem outer_min {C M p : ℝ} (hc : 1296/1000 ≤ C) (hm : M ≤ 1955/1000)
    (hp : p ≤ P+d) : g C M 1 (P+d) (Q-d) (Q+d) ≤ g C M 1 p (Q-d) (Q+d) := by
  have h : 0 ≤ (1-2*Q)*C - 4*d*M := by unfold Q d; linarith
  have z := mul_nonneg h (sub_nonneg.mpr hp)
  unfold g
  linarith only [z]

theorem inner_min {C M p : ℝ} (hc : C ≤ 1297/1000) (hm : 1954/1000 ≤ M)
    (hp : P-d ≤ p) : g C M 0 (P-d) (Q-d) (Q+d) ≤ g C M 0 p (Q-d) (Q+d) := by
  have h : 0 ≤ 2*d*(2*M-C) := by unfold d; linarith
  have z := mul_nonneg h (sub_nonneg.mpr hp)
  unfold g
  linarith only [z]

theorem weighted_floor {B C M N : ℝ} (hb : -788977/1000000 ≤ B)
    (hc : 1296132/1000000 ≤ C) (hm : M ≤ 1954197/1000000)
    (hn : N ≤ 1321929/1000000) :
    9023/100000 < B + outer*g C M 1 (P+d) (Q-d) (Q+d) +
      (1-outer)*g C M 0 (P-d) (Q-d) (Q+d) - N*2*d := by
  unfold g P Q d outer
  linarith

/- s is outer mass, a is first excess on the outer event, u,v are second
   excesses on t*e1=0,1 respectively, j is third excess. -/
def ideal (B C s : ℝ) := B+C*(1-Q-(1-2*Q)*P*s)

theorem dither_decomp (B C L M N s a u v j w f₁ f₂ f₃ : ℝ) :
    B+C*(1-Q-(1-2*Q)*(P*s+a)-u+v) + L*(w-f₁) + M*(u+v-f₂) + N*(j-f₃) =
    ideal B C s - L*f₁ - M*f₂ - N*f₃ +
    L*(w-a) + (L-C*(1-2*Q))*a + (M-C)*u + (M+C)*v + N*j := by
  unfold ideal
  ring

theorem dither_floor {B C L M N s a u v j w f₁ f₂ f₃ : ℝ} (hC : 0 ≤ C)
    (hL : C ≤ L) (hM : C ≤ M) (hN : 0 ≤ N)
    (ha : 0 ≤ a) (hw : a ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) (hj : 0 ≤ j)
    (hf₁ : f₁ ≤ d) (hf₂ : f₂ ≤ d) (hf₃ : f₃ ≤ d) :
    ideal B C s - (L+M+N)*d ≤
      B+C*(1-Q-(1-2*Q)*(P*s+a)-u+v) + L*(w-f₁) + M*(u+v-f₂) + N*(j-f₃) := by
  rw [dither_decomp]
  have hL0 := le_trans hC hL
  have hM0 := le_trans hC hM
  have hb : 0 ≤ L-C*(1-2*Q) := by unfold Q; linarith
  linarith only [mul_nonneg hL0 (sub_nonneg.mpr hw), mul_nonneg hb ha,
    mul_nonneg (sub_nonneg.mpr hM) hu, mul_nonneg (add_nonneg hM0 hC) hv,
    mul_nonneg hN hj, mul_le_mul_of_nonneg_left hf₁ hL0,
    mul_le_mul_of_nonneg_left hf₂ hM0, mul_le_mul_of_nonneg_left hf₃ hN]

theorem shared_first_floor {B C M N s a u v j f₂ f₃ : ℝ} (hC : 0 ≤ C)
    (hM : C ≤ M) (hN : 0 ≤ N) (ha : a ≤ d) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hj : 0 ≤ j) (hf₂ : f₂ ≤ d) (hf₃ : f₃ ≤ d) :
    ideal B C s - (C*(1-2*Q)+M+N)*d ≤
      B+C*(1-Q-(1-2*Q)*(P*s+a)-u+v) + M*(u+v-f₂) + N*(j-f₃) := by
  have h : 0 ≤ C*(1-2*Q) := by unfold Q; linarith
  unfold ideal
  linarith only [mul_le_mul_of_nonneg_left ha h, mul_nonneg (sub_nonneg.mpr hM) hu,
    mul_nonneg (add_nonneg (le_trans hC hM) hC) hv, mul_nonneg hN hj,
    mul_le_mul_of_nonneg_left hf₂ (le_trans hC hM), mul_le_mul_of_nonneg_left hf₃ hN]

def pBad : ℝ := P + 1/105
def offBad : ℝ := (1-2*pBad)/56

theorem branch_example :
    (1-outer)/20 = 1/56 ∧ 0 < offBad ∧ offBad < d ∧ (1:ℝ)/105 < d ∧
    Q+outer*(1-pBad)*(1-2*Q)+offBad = 116029/229320 ∧
    1-Q-outer*pBad*(1-2*Q)+offBad = 164329/229320 ∧
    (47:ℝ)/100 < 116029/229320 ∧ (116029:ℝ)/229320 < 53/100 ∧
    (67:ℝ)/100 < 164329/229320 ∧ (164329:ℝ)/229320 < 75/100 := by
  norm_num [P,Q,pBad,offBad,outer,d]

theorem branch_miss {B C M N : ℝ} (hb : B ≤ -788976/1000000)
    (hc : C ≤ 1296133/1000000) (hm : 1954196/1000000 ≤ M)
    (hn : 1321928/1000000 ≤ N) :
    B+C*(164329/229320) - M*2*offBad - N*2/105 < 7721/100000 := by
  unfold offBad pBad P
  linarith

end Voltage
