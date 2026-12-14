import Curvature
import Contrast

noncomputable section
namespace Near
open Real QueryFrontier

def scoreLB (u v : ℕ) : ℚ :=
  if 2*u ≤ v ∨ 2*v ≤ u then ((u+v : ℕ) : ℚ)/(160*36)
  else if 7*u=9*v ∨ 7*v=9*u then ((u+v : ℕ) : ℚ)/(160*128)
  else 0

def scoreRatio (u v : ℕ) : ℚ :=
  if 2*u ≤ v ∨ 2*v ≤ u then ((u+v : ℕ) : ℚ)*125/(160*36)
  else if 7*u=9*v ∨ 7*v=9*u then ((u+v : ℕ) : ℚ)/160
  else 0

theorem special_lb {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 7*a=9*b ∨ 7*b=9*a) : 1/128 ≤ J a b := by
  rcases h with h|h
  · have he : a/(a+b) = 9/16 := (div_eq_iff (by positivity)).mpr (by linarith)
    rw [J,he]
    exact J_fixed.1
  · have he : b/(b+a) = 9/16 := (div_eq_iff (by positivity)).mpr (by linarith)
    rw [J_symm a b (by positivity),J,he]
    exact J_fixed.1

theorem numeric_lb {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (scoreLB u v : ℝ) ≤ weight (u/160) (v/160) := by
  have ha : (0:ℝ) < u/160 := by positivity
  have hb : (0:ℝ) < v/160 := by positivity
  unfold scoreLB
  split
  · rename_i h
    have hh : (2:ℝ)*(u/160) ≤ v/160 ∨ (2:ℝ)*(v/160) ≤ u/160 := by
      rcases h with h|h
      · have H : (2:ℝ)*u ≤ v := by exact_mod_cast h
        left; linarith
      · have H : (2:ℝ)*v ≤ u := by exact_mod_cast h
        right; linarith
    push_cast
    linarith only [far_weight ha hb hh]
  · split
    · rename_i h
      have hh : (7:ℝ)*(u/160) = 9*(v/160) ∨ (7:ℝ)*(v/160) = 9*(u/160) := by
        rcases h with h|h
        · have H : (7:ℝ)*u = 9*v := by exact_mod_cast h
          left; linarith
        · have H : (7:ℝ)*v = 9*u := by exact_mod_cast h
          right; linarith
      push_cast
      unfold weight
      linarith only [mul_le_mul_of_nonneg_left (special_lb ha hb hh) (add_pos ha hb).le]
    · push_cast
      exact weight_nonneg ha hb

def P (a : Bool) : ℕ := if a then 3 else 1
def R (a : Bool) : ℕ := if a then 7 else 3

def rowA (a b c d : Bool) : Prop :=
  let U := 3*P a*R c
  let V := P b*R d
  let S : ℚ := ((U+V : ℕ) : ℚ)/160
  let B : ℚ := ((3*P a+P b : ℕ) : ℚ)/16
  let Z : ℚ := ((3*R c+R d : ℕ) : ℚ)/40
  let K := scoreLB U V
  0 < U ∧ 0 < V ∧ (4/5)*(B-3/8) ≤ scoreRatio U V ∧ (B-3/8)/160 ≤ K ∧
  (B-3/8)/160 + ((8/3)*S-(16/15)*(B-3/8)-Z)/1000 ≤ K ∧
  (if a=b then S/128 else (B-3/8)/120) ≤ K ∧
  (S/36 ≤ K ∨ S ≤ 9/80 ∨ (S ≤ 3/10 ∧
    a.toNat+c.toNat+1=2 ∧ b.toNat+d.toNat=2))

def rowB (a b c d : Bool) : Prop :=
  let U := 3*R a*P c
  let V := R b*P d
  let S : ℚ := ((U+V : ℕ) : ℚ)/160
  let B : ℚ := ((3*R a+R b : ℕ) : ℚ)/40
  let K := scoreLB U V
  0 < U ∧ 0 < V ∧ 2*(S-3/8*B) ≤ scoreRatio U V ∧ (S-3/8*B)/64 ≤ K

def rowLastTwo (pFirst a b : Bool) : Prop :=
  let U := if pFirst then 3*R a else 7*P a
  let V := if pFirst then R b else 3*P b
  let S : ℚ := ((U+V : ℕ) : ℚ)/40
  0 < U ∧ 0 < V ∧ (S ≤ 2/5 ∨ 2*U ≤ V ∨ 2*V ≤ U)

instance (a b c d : Bool) : Decidable (rowA a b c d) := by unfold rowA; infer_instance
instance (a b c d : Bool) : Decidable (rowB a b c d) := by unfold rowB; infer_instance
instance (a b c : Bool) : Decidable (rowLastTwo a b c) := by unfold rowLastTwo; infer_instance

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem all_rows_A : ∀ a b c d : Bool, rowA a b c d := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem all_rows_B : ∀ a b c d : Bool, rowB a b c d := by decide +kernel

theorem last_two : ∀ pFirst a b : Bool, rowLastTwo pFirst a b := by decide +kernel

theorem two_nonoverlap {s t k l : ℝ} {a b : Prop}
    (ha : s/36 ≤ k ∨ s ≤ 9/80 ∨ s ≤ 3/10 ∧ a)
    (hb : t/36 ≤ l ∨ t ≤ 9/80 ∨ t ≤ 3/10 ∧ b)
    (hc : ¬ (a ∧ b)) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    (s+t-33/80)/36 ≤ k+l := by
  rcases ha with h₁|h₁|⟨h₁,he⟩ <;> rcases hb with h₂|h₂|⟨h₂,hf⟩
  all_goals first | linarith | exact (hc ⟨he,hf⟩).elim

theorem witness_profile :
    let u : ℚ := 1/2
    let v : ℚ := 41/240
    let r : ℚ := 79/240
    u+v+r=1 ∧ (u+v)*(3/8)+r*(3/4)=319/640 ∧
    u*(21/80)+v*(9/80)+r*(3/10)=319/1280 ∧ r*(3/10)=79/800 := by
  norm_num

end Near

