import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The endpoint side fields: a residue of the rounded sensor mean, and a
signed geometric quantization of its target residual. All arguments below
use actual real numbers, integer floors and integer remainders. -/
namespace M2BinCode

noncomputable def nearest (x : ℝ) : ℤ := ⌊x + 1/2⌋

theorem nearest_error (x : ℝ) : |(nearest x : ℝ) - x| ≤ 1/2 := by
  have a := Int.floor_le (x+1/2)
  have b := Int.lt_floor_add_one (x+1/2)
  unfold nearest
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem nearest_eq (x : ℝ) (q : ℤ) (h : |x-(q:ℝ)| < 1/2) : nearest x = q := by
  obtain ⟨a,b⟩ := abs_lt.mp h
  apply Int.floor_eq_iff.mpr
  exact ⟨by linarith, by linarith⟩

/-- Input and sensor read are measured in units of sigma. -/
noncomputable def recover (B u : ℤ) (y : ℝ) : ℤ :=
  u + B * nearest ((y-(u:ℝ))/(B:ℝ))

theorem residue_alphabet (B : ℕ) (hB : 0 < B) (k : ℤ) :
    0 ≤ k % (B:ℤ) ∧ k % (B:ℤ) < B := by
  have hp : (0:ℤ)<B := by exact_mod_cast hB
  exact ⟨Int.emod_nonneg _ (ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩

theorem exact_recovery (B : ℕ) (hB : 0 < B) (x G : ℝ)
    (hG : |G| < ((B:ℝ)-1)/2) :
    recover (B:ℤ) (nearest x % (B:ℤ)) (x+G) = nearest x := by
  let k := nearest x
  let u := k % (B:ℤ)
  let q := k / (B:ℤ)
  have hd : u + (B:ℤ)*q = k := Int.emod_add_mul_ediv k _
  have hd' : (u:ℝ)+(B:ℝ)*(q:ℝ)=(k:ℝ) := by exact_mod_cast hd
  have hb : (0:ℝ)<B := by exact_mod_cast hB
  have hx := abs_le.mp (nearest_error x)
  change -(1/2:ℝ) ≤ (k:ℝ)-x ∧ (k:ℝ)-x ≤ 1/2 at hx
  obtain ⟨g₀,g₁⟩ := abs_lt.mp hG
  have hnear : nearest ((x+G-(u:ℝ))/(B:ℝ)) = q := by
    apply nearest_eq
    apply abs_lt.mpr
    constructor
    · have lo : (q:ℝ)-1/2 < (x+G-(u:ℝ))/(B:ℝ) := by
        apply (lt_div_iff₀ hb).mpr
        linarith
      linarith
    · apply sub_lt_iff_lt_add.mpr
      apply (div_lt_iff₀ hb).mpr
      linarith
  change u+(B:ℤ)*nearest ((x+G-(u:ℝ))/(B:ℝ)) = k
  simpa only [hnear] using hd

/-- Scan a finite increasing table of powers and choose the last crossed
threshold. The index is always an element of 0,...,J. -/
noncomputable def level (a u : ℝ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if a^(j+1) ≤ u then j+1 else level a u j

theorem level_le (a u : ℝ) (J : ℕ) : level a u J ≤ J := by
  induction J with
  | zero => rfl
  | succ j ih =>
    simp only [level]
    split <;> omega

theorem level_bracket (a u : ℝ) (J : ℕ) (hu : 1 ≤ u) (hcap : u < a^(J+1)) :
    a^(level a u J) ≤ u ∧ u < a^(level a u J+1) := by
  induction J with
  | zero => simpa [level] using And.intro hu hcap
  | succ j ih =>
    simp only [level]
    split
    · rename_i h
      exact ⟨h,hcap⟩
    · rename_i h
      exact ih (lt_of_not_ge h)

/-- The flattened sign-and-level word costs fewer than 2*(J+1) choices. -/
noncomputable def residualWord (r eta e : ℝ) (J : ℕ) : ℕ :=
  2 * level (1+eta) (1+|e|/r) J + (if e < 0 then 1 else 0)

theorem residual_word_bound (r eta e : ℝ) (J : ℕ) :
    residualWord r eta e J < 2*(J+1) := by
  have h := level_le (1+eta) (1+|e|/r) J
  unfold residualWord
  split <;> omega

def residualValue (r eta : ℝ) (word : ℕ) : ℝ :=
  if word%2=1 then -(r*((1+eta)^(word/2)-1)) else r*((1+eta)^(word/2)-1)

theorem residual_error (r eta e : ℝ) (J : ℕ) (hr : 0<r) (he : 0 < eta)
    (hcap : 1+|e|/r < (1+eta)^(J+1)) :
    |e-residualValue r eta (residualWord r eta e J)| ≤ eta*(r+|e|) := by
  let u := 1+|e|/r
  let j := level (1+eta) u J
  have hu : 1 ≤ u := by
    dsimp [u]
    linarith [div_nonneg (abs_nonneg e) hr.le]
  obtain ⟨hl,hh⟩ := level_bracket (1+eta) u J hu hcap
  change (1+eta)^j ≤ u at hl
  change u < (1+eta)^(j+1) at hh
  rw [pow_succ] at hh
  have hident : r*u = r+|e| := by
    dsimp [u]
    field_simp
  have hmag₀ := mul_le_mul_of_nonneg_left hl hr.le
  have hmag₁ := mul_lt_mul_of_pos_left hh hr
  have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl he.le) hr.le
  let v := r*((1+eta)^j-1)
  have hv₀ : 0 ≤ |e|-v := by dsimp [v]; linarith
  have hv₁ : |e|-v ≤ eta*(r+|e|) := by
    dsimp [v]
    rw [← hident]
    nlinarith only [hmag₁,ha,hident]
  have ha' : abs (|e|-v) ≤ eta*(r+|e|) := by simpa [abs_of_nonneg hv₀] using hv₁
  by_cases hn : e < 0
  · have hw : residualWord r eta e J=2*j+1 := by simp [residualWord,u,j,hn]
    have hdecode : residualValue r eta (2*j+1) = -v := by
      simp only [residualValue, show (2*j+1)%2=1 by omega, ite_true,
        show (2*j+1)/2=j by omega, v]
    rw [hw,hdecode]
    have hid : e- -v = -(|e|-v) := by rw [abs_of_neg hn]; ring
    rwa [hid,abs_neg]
  · have he0 : 0 ≤ e := le_of_not_gt hn
    have hw : residualWord r eta e J=2*j := by simp [residualWord,u,j,hn]
    have hdecode : residualValue r eta (2*j) = v := by
      simp only [residualValue, show 2*j%2=0 by omega, Nat.zero_ne_one, ite_false,
        show 2*j/2=j by omega, v]
    rw [hw,hdecode,abs_of_nonneg he0]
    simpa [abs_of_nonneg he0] using ha'

/-- A bound in dyadic octaves: for ceil(1/eta) sublevels per octave
and K octaves, the word table needs at most 2*(P*K+1) entries. -/
theorem octave_budget (eta u : ℝ) (P K : ℕ) (he : 0<eta) (hp : 1 ≤ (P:ℝ)*eta)
    (hu : u ≤ (2:ℝ)^K) : u < (1+eta)^(P*K+1) := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ eta by linarith) P
  have ha : (2:ℝ)≤(1+eta)^P := by linarith
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) ha K
  rw [← pow_mul] at hb
  have hpos : 0<(1+eta)^(P*K) := pow_pos (by linarith) _
  rw [pow_succ]
  nlinarith [mul_pos hpos he]

/-- The deterministic recovery event for Y = mu + sigma*G, in physical units. -/
theorem recover_sensor (B : ℕ) (hB : 0<B) (mu sigma G : ℝ) (hs : 0<sigma)
    (hG : |G| < ((B:ℝ)-1)/2) :
    recover (B:ℤ) (nearest (mu/sigma) % (B:ℤ)) ((mu+sigma*G)/sigma) =
      nearest (mu/sigma) := by
  have h : (mu+sigma*G)/sigma = mu/sigma + G := by field_simp
  rw [h]
  exact exact_recovery B hB (mu/sigma) G hG

/-- One mixed-radix index packs the recovered-mean residue and residual word. -/
theorem joint_size (B J digit word : ℕ) (hd : digit<B) (hw : word<2*(J+1)) :
    digit*(2*(J+1))+word < B*(2*(J+1)) := by
  calc
    _ < digit*(2*(J+1))+2*(J+1) := Nat.add_lt_add_left hw _
    _ = (digit+1)*(2*(J+1)) := by ring
    _ ≤ B*(2*(J+1)) := Nat.mul_le_mul_right _ hd

#print axioms recover_sensor
#print axioms joint_size
#print axioms nearest_error
#print axioms nearest_eq
#print axioms residue_alphabet
#print axioms exact_recovery
#print axioms level_le
#print axioms level_bracket
#print axioms residual_word_bound
#print axioms residual_error
#print axioms octave_budget
end M2BinCode
