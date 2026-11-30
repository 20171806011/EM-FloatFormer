import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Algebraic, differential, and finite-information kernels for prefix-gated routing. -/
namespace PrefixRouting

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def erase (β : ℝ) (k x : E) : E := x - (β * inner ℝ x k) • k

theorem erase_energy (β : ℝ) (k x : E) (hk : ‖k‖ = 1) :
    ‖erase β k x‖ ^ 2 = ‖x‖ ^ 2 - β * (2 - β) * (inner ℝ x k) ^ 2 := by
  rw [erase, norm_sub_sq_real, real_inner_smul_right, norm_smul, hk, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

theorem erase_nonexpansive (β : ℝ) (k x : E) (hk : ‖k‖ = 1)
    (h₀ : 0 ≤ β) (h₂ : β ≤ 2) : ‖erase β k x‖ ≤ ‖x‖ := by
  have h := erase_energy β k x hk
  have hp := mul_nonneg (mul_nonneg h₀ (sub_nonneg.mpr h₂)) (sq_nonneg (inner ℝ x k))
  nlinarith [norm_nonneg x, norm_nonneg (erase β k x)]

/-- Exact increment with the quadratic term in the key rotation. -/
theorem erase_key_increment (β : ℝ) (x k u : E) :
    erase β (k + u) x - erase β k x =
    -((β * inner ℝ x k) • u + (β * inner ℝ x u) • k + (β * inner ℝ x u) • u) := by
  simp only [erase, inner_add_right, mul_add, smul_add, add_smul]
  abel
end Hilbert

theorem update_difference {m n : Type*} [Fintype n]
    (s ds w dw : Matrix m n ℝ) (a da : Matrix n n ℝ) :
    ((s + ds) * (a + da) + (w + dw)) - (s * a + w) =
    ds * (a + da) + s * da + dw := by
  simp only [Matrix.add_mul, Matrix.mul_add]
  abel

abbrev Row := ℚ × ℚ

/-- Projection onto retained unit direction (a,b), in row coordinates. -/
def retain (a b : ℚ) (x : Row) : Row :=
  ((x.1*a + x.2*b)*a, (x.1*a + x.2*b)*b)

/-- In a rational unit frame the retained-ray projector is exactly the
Gated-DeltaNet erase with beta=1 and perpendicular key (-b,a). -/
theorem retain_is_erase (a b s t : ℚ) (h : a*a+b*b=1) :
    retain a b (s,t) =
    (s - (s*(-b)+t*a)*(-b), t - (s*(-b)+t*a)*a) := by
  apply Prod.ext
  · change (s*a+t*b)*a = s - (s*(-b)+t*a)*(-b)
    linear_combination s * h
  · change (s*a+t*b)*b = t - (s*(-b)+t*a)*a
    linear_combination t * h

def pair (a b : ℚ) (x : Row) : Row := retain 1 0 (retain a b x)

theorem pair_iterate (a b x : ℚ) (n : ℕ) :
    (pair a b)^[n] (x,0) = (x * (a*a)^n, 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    apply Prod.ext <;> simp [pair, retain]
    ring

theorem strict_erasure (n : ℕ) (hn : 0 < n) :
    ((pair (3/5) (4/5))^[n] (1,0)).1 <
    ((pair (4/5) (3/5))^[n] (1,0)).1 := by
  rw [pair_iterate, pair_iterate]
  simp only [one_mul]
  exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hn)

theorem strict_witness_noncommutes :
    retain 1 0 (retain (3/5) (4/5) (1,0)) ≠
    retain (3/5) (4/5) (retain 1 0 (1,0)) ∧
    retain 1 0 (retain (4/5) (3/5) (1,0)) ≠
    retain (4/5) (3/5) (retain 1 0 (1,0)) := by
  constructor <;> intro h <;> have hs := congrArg Prod.snd h <;> norm_num [retain] at hs

def axis (x : Row) : Row := (x.1, 0)
def diagonal (x : Row) : Row := ((x.1+x.2)/2, (x.1+x.2)/2)

theorem order_reads_a_bit :
    (diagonal (axis (1,-2))).1 = 1/2 ∧
    (axis (diagonal (1,-2))).1 = -(1/2) := by norm_num [axis, diagonal]

/-- A deterministic target factors through the joint terminal observations
exactly when it is constant on their fibers. -/
theorem replay_iff {D Z Y : Type*} [Inhabited Y] (obs : D → Z) (f : D → Y) :
    (∃ g : Z → Y, ∀ x, g (obs x) = f x) ↔
    (∀ x y, obs x = obs y → f x = f y) := by
  constructor
  · rintro ⟨g,hg⟩ x y h
    rw [← hg x, ← hg y, h]
  · intro h
    classical
    let g := fun z : Z => if p : ∃ x, obs x = z then f p.choose else default
    refine ⟨g, fun x => ?_⟩
    have p : ∃ y, obs y = obs x := ⟨x,rfl⟩
    change (if h : ∃ y, obs y = obs x then f h.choose else default) = f x
    rw [dite_eq_left p]
    exact h p.choose x p.choose_spec

/-- Even given the selected physical coordinate, a zero-error late query
summary must distinguish every Boolean calibration table. -/
theorem index_cardinality {n : ℕ} {M : Type*} [Fintype M]
    (enc : (Fin n → Bool) → M) (head : Fin n → M → Bool)
    (exactRead : ∀ w i, head i (enc w) = w i) :
    2 ^ n ≤ Fintype.card M := by
  have inj : Function.Injective enc := by
    intro a b h
    funext i
    rw [← exactRead a i, ← exactRead b i, h]
  simpa using Fintype.card_le_of_injective enc inj

/-- Sum of the squared-overlap changes over the two signs of each tangent
frame vector. Dividing by the frame cardinality gives the expected drift. -/
theorem signed_frame_drift {n : ℕ} (v : Fin n → ℝ) (a b c s : ℝ)
    (hv : ∑ i, v i ^ 2 = 1) (hab : a ^ 2 + b ^ 2 = 1) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∑ i, (((a * c + b * s * v i) ^ 2 - c ^ 2) +
          ((a * c - b * s * v i) ^ 2 - c ^ 2)) =
      2 * b ^ 2 * (1 - (n + 1 : ℝ) * c ^ 2) := by
  have hp (i : Fin n) : ((a * c + b * s * v i) ^ 2 - c ^ 2) +
      ((a * c - b * s * v i) ^ 2 - c ^ 2) =
      2 * (a ^ 2 - 1) * c ^ 2 + (2 * b ^ 2 * s ^ 2) * v i ^ 2 := by ring
  simp only [hp, Finset.sum_add_distrib, ← Finset.mul_sum, hv, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination 2 * n * c ^ 2 * hab + 2 * b ^ 2 * hcs

/-- The shifted fourth moment bound after cancellation of the odd moments. -/
theorem shifted_fourth_le_three (a b u v : ℝ) (hv : v ≤ 3 * u ^ 2) :
    a ^ 4 + 6 * a ^ 2 * b ^ 2 * u + b ^ 4 * v ≤ 3 * (a ^ 2 + b ^ 2 * u) ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ b ^ 4 by positivity),
    show 0 ≤ a ^ 4 by positivity]

/-- The transported dissipation telescopes for arbitrary ordered real matrices. -/
theorem quadratic_flux_telescope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A P : ℕ → Matrix ι ι ℝ) (h0 : P 0 = 1)
    (hstep : ∀ t, P (t + 1) = P t * A t) (N : ℕ) :
    ∑ t ∈ Finset.range N, P t * (1 - A t * (A t).transpose) * (P t).transpose =
      1 - P N * (P N).transpose := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, hstep, Matrix.transpose_mul]
    noncomm_ring

/-- Iteration on the read axis after the other coordinates have been erased. -/
theorem normalized_block_iterate (s x : ℝ) (m : ℕ) :
    (fun r : ℝ => r - r * s ^ 2 / (1 + s ^ 2))^[m] x = x / (1 + s ^ 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    have h : 1 + s ^ 2 ≠ 0 := by positivity
    field_simp
    ring

noncomputable def writeGain (z : ℝ) : ℝ := (1 + z / (1 + z ^ 2)) / 2

noncomputable def readGain (κ : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  writeGain z / (1 + (κ * z) ^ 2) ^ m

theorem hasDerivAt_writeGain :
    HasDerivAt writeGain (1 / 2) 0 := by
  have hz := hasDerivAt_id (0 : ℝ)
  have hd := (hasDerivAt_const (0 : ℝ) 1).add (hz.pow 2)
  have hh := hz.div hd (by norm_num : (1 : ℝ) + id 0 ^ 2 ≠ 0)
  convert ((hasDerivAt_const (0 : ℝ) 1).add hh).div_const 2 using 1
  all_goals first | rfl | norm_num

theorem hasDerivAt_readGain_zero (κ : ℝ) (m : ℕ) :
    HasDerivAt (readGain κ m) (1 / 2) 0 := by
  have hk := (hasDerivAt_id (0 : ℝ)).const_mul κ
  have hd := ((hasDerivAt_const (0 : ℝ) 1).add (hk.pow 2)).pow m
  have h := hasDerivAt_writeGain.div hd (by simp)
  convert h using 1
  all_goals first | rfl | simp

theorem full_mse_deriv_zero (κ variance : ℝ) (m : ℕ) :
    HasDerivAt (fun z => (1 - readGain κ m z) ^ 2 + variance) (-(1 / 2)) 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) 1).sub (hasDerivAt_readGain_zero κ m)).pow 2
  convert h.add_const variance using 1
  norm_num [readGain, writeGain]

theorem gated_mse_deriv_zero (variance : ℝ) :
    HasDerivAt (fun z => (1 - writeGain z) ^ 2 + variance) (-(1 / 2)) 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) 1).sub hasDerivAt_writeGain).pow 2
  convert h.add_const variance using 1
  norm_num [writeGain]

/-- A sufficient overshoot condition uniform over positive steps. -/
theorem readGain_overshoot (κ z : ℝ) (m : ℕ) (hz : 0 < z)
    (hm : z ≤ m * (κ * z) ^ 2) : readGain κ m z < 1 / 2 := by
  have hsmall : z / (1 + z ^ 2) < z := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [mul_pos hz (sq_pos_of_pos hz)]
  have hpow := one_add_mul_le_pow (show -2 ≤ (κ * z) ^ 2 by linarith [sq_nonneg (κ * z)]) m
  unfold readGain writeGain
  apply (div_lt_iff₀ (by positivity)).2
  linarith

theorem gated_write_gain (z : ℝ) (hz : 0 < z) : 1 / 2 < writeGain z ∧ writeGain z < 1 := by
  have hden : 0 < 1 + z ^ 2 := by positivity
  have hlo := div_pos hz hden
  have hhi : z / (1 + z ^ 2) < 1 := (div_lt_iff₀ hden).2 (by nlinarith [sq_nonneg (z - 1)])
  unfold writeGain
  constructor <;> linarith

/-- Exact rational arithmetic at the common learning rate: the cutoff is
between 49 and 50 blocks, and the 64-block witness is on the losing side. -/
theorem lr_0025_witness :
    let z : ℝ := (1 / 400) / 2
    1 / 2 < readGain 4 49 z ∧ readGain 4 50 z < 1 / 2 ∧
      readGain 4 64 z < 1 / 2 ∧ 1 / 2 < writeGain z ∧ writeGain z < 1 := by
  norm_num [readGain, writeGain]

#print axioms erase_energy
#print axioms erase_nonexpansive
#print axioms erase_key_increment
#print axioms update_difference
#print axioms retain_is_erase
#print axioms pair_iterate
#print axioms strict_erasure
#print axioms strict_witness_noncommutes
#print axioms order_reads_a_bit
#print axioms replay_iff
#print axioms index_cardinality
#print axioms signed_frame_drift
#print axioms shifted_fourth_le_three
#print axioms quadratic_flux_telescope
#print axioms normalized_block_iterate
#print axioms hasDerivAt_writeGain
#print axioms hasDerivAt_readGain_zero
#print axioms full_mse_deriv_zero
#print axioms gated_mse_deriv_zero
#print axioms readGain_overshoot
#print axioms gated_write_gain
#print axioms lr_0025_witness
end PrefixRouting
