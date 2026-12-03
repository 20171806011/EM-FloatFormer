module
public import ModuloExact

/-! Measurable one-bit protocols for transferring an unwrapped decoder to
either acquisition order in the original experiment. -/
@[expose] public section
noncomputable section
namespace M5.ModuloExact
open MeasureTheory Set

def unitClip (z : ℝ) : ℝ := max 0 (min 1 z)

theorem unit_clip_cost (z x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (unitClip z-x)^2 ≤ (z-x)^2 := by
  by_cases lo : z ≤ 0
  · rw [unitClip, min_eq_right (by linarith), max_eq_left lo]
    nlinarith [mul_nonneg (neg_nonneg.mpr lo) (show 0 ≤ 2*x-z by linarith [hx.1])]
  · by_cases hi : 1 ≤ z
    · rw [unitClip, min_eq_left hi, max_eq_right (by norm_num)]
      nlinarith [mul_nonneg (show 0 ≤ z-1 by linarith)
        (show 0 ≤ z+1-2*x by linarith [hx.2])]
    · rw [unitClip, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem unit_clip_range (z : ℝ) : unitClip z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

def clippedEstimate (p : BlockCode) (D s z : ℝ) (bit : Bool) : ℝ :=
  unitClip (z+s*clipCorrection D (p.correction bit (z/s)))

theorem measurable_clipped_estimate (p : BlockCode) (D s : ℝ) (bit : Bool) :
    Measurable (fun z ↦ clippedEstimate p D s z bit) := by
  unfold clippedEstimate unitClip clipCorrection
  have h := p.correction_measurable bit
  fun_prop

theorem measurable_half_inverse : Measurable halfInverse :=
  Measurable.ite measurableSet_Iio (measurable_id.add measurable_const)
    (measurable_id.sub measurable_const)

def smallLastCode (p : BlockCode) (D c s : ℝ) : BlockCode where
  encode := fun w ↦ p.encode (halfInverse w/s)
  encode_measurable := p.encode_measurable.comp (measurable_half_inverse.div_const _)
  correction := fun bit y ↦ clippedEstimate p D s (y-c) bit - y
  correction_measurable := fun bit ↦ ((measurable_clipped_estimate p D s bit).comp
    (measurable_id.sub measurable_const)).sub measurable_id

def halfLastEstimate (p : BlockCode) (D s h y : ℝ) (bit : Bool) : ℝ :=
  if |y-1/2| ≤ h then unitClip (y-1/2+(if bit then 1 else 0))
  else clippedEstimate p D s (halfInverse y) bit

def halfLastCode (p : BlockCode) (D c s h : ℝ) : BlockCode where
  encode := fun w ↦ guardedBit h (w-c) (fun z ↦ p.encode (z/s))
  encode_measurable := by
    unfold guardedBit
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
    apply Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
    exact p.encode_measurable.comp (by fun_prop)
  correction := fun bit y ↦ halfLastEstimate p D s h y bit-y
  correction_measurable := fun bit ↦ by
    apply Measurable.sub _ measurable_id
    unfold halfLastEstimate
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    · unfold unitClip
      fun_prop
    · exact (measurable_clipped_estimate p D s bit).comp measurable_half_inverse

def codeOutput (p : BlockCode) (w y : ℝ) : ℝ :=
  y + p.correction (p.encode w) y

/-- Every ordinary measurable decoder is represented by a correction code. -/
def codeOfDecoder (e : ℝ → Bool) (d : Bool → ℝ → ℝ)
    (he : Measurable e) (hd : ∀ b, Measurable (d b)) : BlockCode where
  encode := e
  encode_measurable := he
  correction := fun b y ↦ d b y-y
  correction_measurable := fun b ↦ (hd b).sub measurable_id

theorem ordinary_decoder_output (e : ℝ → Bool) (d : Bool → ℝ → ℝ)
    (he : Measurable e) (hd : ∀ b, Measurable (d b)) (w y : ℝ) :
    codeOutput (codeOfDecoder e d he hd) w y = d (e w) y := by
  simp [codeOutput, codeOfDecoder]

theorem small_last_output (p : BlockCode) (D c s w y : ℝ) :
    codeOutput (smallLastCode p D c s) w y =
      clippedEstimate p D s (y-c) (p.encode (halfInverse w/s)) := by
  simp [codeOutput, smallLastCode]

theorem half_last_output (p : BlockCode) (D c s h w y : ℝ) :
    codeOutput (halfLastCode p D c s h) w y =
      halfLastEstimate p D s h y (guardedBit h (w-c) (fun z ↦ p.encode (z/s))) := by
  simp [codeOutput, halfLastCode]

theorem small_last_interior (p : BlockCode) (D c s h x η₀ η₁ : ℝ)
    (hx : x ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c) (hcut : x < 1-c)
    (hl : h < x) (hr : x < 1-h) (hη : |η₀| ≤ h) :
    codeOutput (smallLastCode p D c s) (wrapped (1/2) x+η₀) (wrapped c x+η₁) =
      clippedEstimate p D s (x+η₁) (p.encode ((x+η₀)/s)) := by
  rw [small_last_output, first_half_inverse x η₀ h hx hl hr hη, wrapped_small c x hc hx.1 hcut]
  congr 1
  ring

theorem half_last_interior (p : BlockCode) (D c s h x η₀ η₁ : ℝ)
    (hx : x ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c) (hcut : x < 1-c)
    (hh : 0 < h) (hl : 5*h < x) (hr : x < 1-5*h) (h₀ : |η₀| ≤ h/8)
    (h₁ : |η₁| ≤ h/8) :
    codeOutput (halfLastCode p D c s h) (wrapped c x+η₀) (wrapped (1/2) x+η₁) =
      clippedEstimate p D s (x+η₁) (p.encode ((x+η₀)/s)) := by
  have e₁ := abs_le.mp h₁
  have clear : h < |wrapped (1/2) x+η₁-1/2| := by
    rw [wrapped_half x hx]
    by_cases half : x < 1/2
    · rw [ite_eq_left half]
      exact lt_abs.mpr (Or.inl (by linarith))
    · rw [ite_eq_right half]
      exact lt_abs.mpr (Or.inr (by linarith))
  have inv := (second_half_inverse x η₀ η₁ h (fun z ↦ p.encode (z/s)) hx hh
    (by linarith) h₀ h₁).2 clear
  rw [half_last_output, halfLastEstimate, ite_eq_right (not_le.mpr clear), inv,
    wrapped_small c x hc hx.1 hcut, show x+c+η₀-c = x+η₀ by ring,
    guarded_bit_bulk h x η₀ _ hl hr (by linarith)]

theorem correction_abs_bound (D d : ℝ) (hD : 0 ≤ D) : |clipCorrection D d| ≤ D := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clipped_noisy_cost (p : BlockCode) (D s x g : ℝ) (b : Bool)
    (hx : x ∈ Icc (0 : ℝ) 1) (hs : 0 < s) :
    ((clippedEstimate p D s (x+s*g) b-x)/s)^2 ≤
      (g+clipCorrection D (p.correction b ((x+s*g)/s)))^2 := by
  let d := clipCorrection D (p.correction b ((x+s*g)/s))
  have h := unit_clip_cost (x+s*g+s*d) x hx
  change ((unitClip (x+s*g+s*d)-x)/s)^2 ≤ (g+d)^2
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hs)]
  calc
    _ ≤ (x+s*g+s*d-x)^2 := h
    _ = _ := by ring

theorem clipped_noisy_bound (p : BlockCode) (D s x g : ℝ) (b : Bool)
    (hx : x ∈ Icc (0 : ℝ) 1) (hs : 0 < s) (hD : 0 ≤ D) :
    ((clippedEstimate p D s (x+s*g) b-x)/s)^2 ≤ (|g|+D)^2 := by
  refine (clipped_noisy_cost p D s x g b hx hs).trans ?_
  let d := clipCorrection D (p.correction b ((x+s*g)/s))
  have hd : |d| ≤ D := correction_abs_bound D _ hD
  have hab : |g+d| ≤ |g|+D := (abs_add_le _ _).trans (by linarith)
  change (g+d)^2 ≤ (|g|+D)^2
  rw [← sq_abs (g+d)]
  exact pow_le_pow_left₀ (abs_nonneg _) hab _

theorem hard_noisy_bound (x g s D : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hs : 0 < s) (hD : 0 ≤ D) :
    ((unitClip (x+s*g)-x)/s)^2 ≤ (|g|+D)^2 := by
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hs)]
  calc
    _ ≤ (x+s*g-x)^2 := unit_clip_cost _ _ hx
    _ = |g|^2*s^2 := by rw [sq_abs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith : |g| ≤ |g|+D) 2) (sq_nonneg s)

/-- Even in the endpoint region, the normalized loss stays integrably
bounded on the good-noise event in both observation orders. -/
theorem both_good_noise_bounds (p : BlockCode) (D c s h x g₀ g₁ : ℝ)
    (hx : x ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c) (hcut : x < 1-c)
    (hh : 0 < h) (hsmall : 10*h < 1) (hs : 0 < s) (hD : 0 ≤ D)
    (h₀ : |s*g₀| ≤ h/8) (h₁ : |s*g₁| ≤ h/8) :
    ((codeOutput (smallLastCode p D c s) (wrapped (1/2) x+s*g₀) (wrapped c x+s*g₁)-x)/s)^2 ≤
      (|g₁|+D)^2 ∧
    ((codeOutput (halfLastCode p D c s h) (wrapped c x+s*g₀) (wrapped (1/2) x+s*g₁)-x)/s)^2 ≤
      (|g₁|+D)^2 := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1,hx.2.le⟩
  constructor
  · rw [small_last_output, wrapped_small c x hc hx.1 hcut, show x+c+s*g₁-c = x+s*g₁ by ring]
    exact clipped_noisy_bound _ _ _ _ _ _ hx' hs hD
  · let e := fun z ↦ p.encode (z/s)
    have hinv := second_half_inverse x (s*g₀) (s*g₁) h e hx hh hsmall h₀ h₁
    rw [half_last_output, wrapped_small c x hc hx.1 hcut, show x+c+s*g₀-c = x+s*g₀ by ring,
      halfLastEstimate]
    by_cases strip : |wrapped (1/2) x+s*g₁-1/2| ≤ h
    · rw [ite_eq_left strip, hinv.1 strip]
      exact hard_noisy_bound _ _ _ _ hx' hs hD
    · rw [ite_eq_right strip, hinv.2 (lt_of_not_ge strip)]
      exact clipped_noisy_bound _ _ _ _ _ _ hx' hs hD

theorem both_output_in_unit (p : BlockCode) (D c s h w y : ℝ) :
    codeOutput (smallLastCode p D c s) w y ∈ Icc (0 : ℝ) 1 ∧
    codeOutput (halfLastCode p D c s h) w y ∈ Icc (0 : ℝ) 1 := by
  rw [small_last_output, half_last_output]
  constructor
  · exact unit_clip_range _
  · unfold halfLastEstimate
    split_ifs <;> exact unit_clip_range _

def unwrappedError (p : BlockCode) (s x g₀ g₁ : ℝ) : ℝ :=
  (g₁ + p.correction (p.encode ((x+s*g₀)/s)) ((x+s*g₁)/s))^2

/-- The reference loss and all four transfer penalties, before averaging. -/
def transferEnvelope (p : BlockCode) (D c s h x g₀ g₁ : ℝ) : ℝ :=
  unwrappedError p s x g₀ g₁ + (max 0 (|g₁|-D))^2 +
    (if 5*h < x ∧ x < 1-5*h then 0 else (|g₁|+D)^2) +
    (if x < 1-c then 0 else 1/s^2) +
    (if |s*g₀| ≤ h/8 ∧ |s*g₁| ≤ h/8 then 0 else 1/s^2)

theorem unit_normalized_cost (y x s : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : ((y-x)/s)^2 ≤ 1/s^2 := by
  have hab : |y-x| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1,hx.2], by linarith [hy.2,hx.1]⟩
  rw [div_pow, ← sq_abs (y-x)]
  exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) hab 2)
    (sq_nonneg _)

theorem nominal_clipped_cost (p : BlockCode) (D s x g₀ g₁ : ℝ)
    (hx : x ∈ Icc (0 : ℝ) 1) (hs : 0 < s) (hD : 0 ≤ D) :
    ((clippedEstimate p D s (x+s*g₁) (p.encode ((x+s*g₀)/s))-x)/s)^2 ≤
      unwrappedError p s x g₀ g₁ + (max 0 (|g₁|-D))^2 := by
  refine (clipped_noisy_cost _ _ _ _ _ _ hx hs).trans ?_
  let d := p.correction (p.encode ((x+s*g₀)/s)) ((x+s*g₁)/s)
  have h := clip_correction_cost D d (-g₁) hD
  simpa only [unwrappedError, sub_neg_eq_add, abs_neg, add_comm g₁] using h

/-- Constructive finite-noise comparison with *any* measurable unrestricted
unwrapped code. This estimate has a common integrable upper bound on the
good-noise event and bounded physical loss on both exceptional events. -/
theorem both_transfer_bound (p : BlockCode) (D c s h x g₀ g₁ : ℝ)
    (hx : x ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c) (hs : 0 < s) (hD : 0 ≤ D)
    (hh : 0 < h) (hsmall : 10*h < 1) :
    ((codeOutput (smallLastCode p D c s) (wrapped (1/2) x+s*g₀) (wrapped c x+s*g₁)-x)/s)^2 ≤
      transferEnvelope p D c s h x g₀ g₁ ∧
    ((codeOutput (halfLastCode p D c s h) (wrapped c x+s*g₀) (wrapped (1/2) x+s*g₁)-x)/s)^2 ≤
      transferEnvelope p D c s h x g₀ g₁ := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1,hx.2.le⟩
  let E := unwrappedError p s x g₀ g₁ + (max 0 (|g₁|-D))^2
  have hE : 0 ≤ E := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hC : 0 ≤ (if 5*h < x ∧ x < 1-5*h then 0 else (|g₁|+D)^2) := by
    split_ifs <;> positivity
  have hS : 0 ≤ (if x < 1-c then 0 else 1/s^2) := by split_ifs <;> positivity
  have hT : 0 ≤ (if |s*g₀| ≤ h/8 ∧ |s*g₁| ≤ h/8 then 0 else 1/s^2) := by
    split_ifs <;> positivity
  have wc₁ := unit_normalized_cost _ x s
    (both_output_in_unit p D c s h (wrapped (1/2) x+s*g₀) (wrapped c x+s*g₁)).1 hx'
  have wc₂ := unit_normalized_cost _ x s
    (both_output_in_unit p D c s h (wrapped c x+s*g₀) (wrapped (1/2) x+s*g₁)).2 hx'
  unfold transferEnvelope
  rw [show unwrappedError p s x g₀ g₁ + (max 0 (|g₁|-D))^2 = E from rfl]
  by_cases cut : x < 1-c
  · rw [ite_eq_left cut]
    by_cases noise : |s*g₀| ≤ h/8 ∧ |s*g₁| ≤ h/8
    · rw [ite_eq_left noise]
      by_cases bulk : 5*h < x ∧ x < 1-5*h
      · rw [ite_eq_left bulk]
        have eq₁ := small_last_interior p D c s h x (s*g₀) (s*g₁) hx hc cut
          (by linarith [bulk.1]) (by linarith [bulk.2]) (by linarith [noise.1])
        have eq₂ := half_last_interior p D c s h x (s*g₀) (s*g₁) hx hc cut hh
          bulk.1 bulk.2 noise.1 noise.2
        rw [eq₁,eq₂]
        simpa only [add_zero, and_self] using nominal_clipped_cost p D s x g₀ g₁ hx' hs hD
      · rw [ite_eq_right bulk]
        obtain ⟨ha,hb⟩ := both_good_noise_bounds p D c s h x g₀ g₁ hx hc cut hh hsmall
          hs hD noise.1 noise.2
        constructor <;> linarith
    · rw [ite_eq_right noise]
      constructor <;> linarith
  · rw [ite_eq_right cut]
    constructor <;> linarith

#print axioms unit_clip_cost
#print axioms unit_clip_range
#print axioms measurable_clipped_estimate
#print axioms measurable_half_inverse
#print axioms ordinary_decoder_output
#print axioms small_last_output
#print axioms half_last_output
#print axioms small_last_interior
#print axioms half_last_interior
#print axioms correction_abs_bound
#print axioms clipped_noisy_cost
#print axioms clipped_noisy_bound
#print axioms hard_noisy_bound
#print axioms both_good_noise_bounds
#print axioms both_output_in_unit
#print axioms unit_normalized_cost
#print axioms nominal_clipped_cost
#print axioms both_transfer_bound
end M5.ModuloExact
