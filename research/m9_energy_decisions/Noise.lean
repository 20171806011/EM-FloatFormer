import Std

/-!
Uniform exact classification with integer-valued target amplitudes and
coordinatewise adversarial read error. One full reading suffices to encode any
coordinate-by-coordinate transcript supplied by a fixed read oracle.
-/
namespace M9Noise

variable {X : Type}

/-- Both coordinates are nonnegative integer ticks. -/
def Within (e : Nat) (f g : X → Nat) : Prop :=
  ∀ x, f x ≤ g x + e ∧ g x ≤ f x + e

/-- The data may contain every location, each with a bounded error. -/
def Recoverable (A : (X → Nat) → Prop) (tag : (X → Nat) → Bool) (e : Nat) : Prop :=
  ∃ decode : (X → Nat) → Bool, ∀ f, A f → ∀ y, Within e f y → decode y = tag f

/-- Two full-reading boxes intersect exactly when all coordinate gaps are ≤ 2e. -/
theorem overlap_iff (e : Nat) (f g : X → Nat) :
    (∃ y, Within e f y ∧ Within e g y) ↔ Within (2 * e) f g := by
  constructor
  · rintro ⟨y, hyf, hyg⟩ x
    have hf := hyf x
    have hg := hyg x
    omega
  · intro h
    let y := fun x => max (f x - e) (g x - e)
    refine ⟨y, ?_, ?_⟩ <;> intro x <;> have hh := h x <;> dsimp only [y] <;> omega

/-- Applies also when a promise excludes profiles near a threshold. -/
theorem recoverable_iff_separated (A : (X → Nat) → Prop) (tag : (X → Nat) → Bool)
    (e : Nat) :
    Recoverable A tag e ↔
      ∀ f g, A f → A g → tag f ≠ tag g → ¬ Within (2 * e) f g := by
  classical
  constructor
  · rintro ⟨decode, hd⟩ f g hf hg htag hnear
    obtain ⟨y, hyf, hyg⟩ := (overlap_iff e f g).2 hnear
    exact htag ((hd f hf y hyf).symm.trans (hd g hg y hyg))
  · intro h
    let yes := fun y => ∃ f, A f ∧ Within e f y ∧ tag f = true
    refine ⟨fun y => decide (yes y), ?_⟩
    intro f hf y hfy
    cases htag : tag f with
    | true => exact decide_eq_true (show yes y from ⟨f, hf, hfy, htag⟩)
    | false =>
      apply decide_eq_false
      rintro ⟨g, hg, hgy, hgt⟩
      exact h f g hf hg (by simp [htag, hgt]) ((overlap_iff e f g).1 ⟨y, hfy, hgy⟩)

theorem zero_noise_recoverable (A : (X → Nat) → Prop) (tag : (X → Nat) → Bool) :
    Recoverable A tag 0 := by
  refine ⟨tag, fun f _ y h => ?_⟩
  have he : y = f := by
    funext x
    have hh := h x
    omega
  rw [he]

/-- Per-coordinate restrictions can encode a fixed anchor, an interval from an
old calibration, or just nonnegativity. Empty restrictions are allowed. -/
def IntervalSections (Q : X → Nat → Prop) : Prop :=
  ∀ x a b c, a ≤ b → b ≤ c → Q x a → Q x c → Q x b

/-- For a unit grid use dist(i,j) = |i-j|. -/
def Admissible (dist : X → X → Nat) (Q : X → Nat → Prop) (f : X → Nat) : Prop :=
  (∀ x z, f x ≤ f z + dist x z) ∧ ∀ x, Q x (f x)

/-- Clamp the final profile at distance n on either side of the initial
profile. Progress occurs in parallel at all still-changing coordinates. -/
def interpolate (f g : X → Nat) (n : Nat) (x : X) : Nat :=
  max (f x - n) (min (g x) (f x + n))

theorem interpolate_zero (f g : X → Nat) : interpolate f g 0 = f := by
  funext x
  dsimp only [interpolate]
  omega

theorem interpolate_done (f g : X → Nat) (n : Nat) (hf : ∀ x, f x ≤ n)
    (hg : ∀ x, g x ≤ n) : interpolate f g n = g := by
  funext x
  have h₁ := hf x
  have h₂ := hg x
  dsimp only [interpolate]
  omega

theorem interpolate_step (f g : X → Nat) (n : Nat) :
    Within 1 (interpolate f g n) (interpolate f g (n + 1)) := by
  intro x
  dsimp only [interpolate]
  omega

theorem interpolate_admissible (dist : X → X → Nat) (Q : X → Nat → Prop)
    (hQ : IntervalSections Q) {f g} (hf : Admissible dist Q f)
    (hg : Admissible dist Q g) (n : Nat) : Admissible dist Q (interpolate f g n) := by
  constructor
  · intro x z
    have a := hf.1 x z
    have b := hg.1 x z
    dsimp only [interpolate]
    omega
  · intro x
    by_cases h : f x ≤ g x
    · apply hQ x (f x) _ (g x) _ _ (hf.2 x) (hg.2 x) <;> dsimp only [interpolate] <;> omega
    · apply hQ x (g x) _ (f x) _ _ (hg.2 x) (hf.2 x) <;> dsimp only [interpolate] <;> omega

theorem finite_bound (sites : List X) (f : X → Nat) :
    ∀ x ∈ sites, f x ≤ (sites.map f).sum := by
  induction sites with
  | nil => simp
  | cons s rest ih =>
    intro x hx
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with h | h
    · subst x
      omega
    · have hh := ih x h
      omega

theorem different_step (t : Nat → Bool) (n : Nat) (h : t 0 ≠ t n) :
    ∃ k, k < n ∧ t k ≠ t (k+1) := by
  induction n with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    by_cases he : t 0 = t n
    · exact ⟨n, Nat.lt_succ_self _, fun hh => h (he.trans hh)⟩
    · obtain ⟨k, hk, hh⟩ := ih he
      exact ⟨k, by omega, hh⟩

/-- A change in any binary classification occurs across at least one pair of
unit-neighboring feasible profiles. No monotonicity of the tag is required. -/
theorem opposite_neighbors (sites : List X) (allSites : ∀ x, x ∈ sites)
    (dist : X → X → Nat) (Q : X → Nat → Prop) (hQ : IntervalSections Q)
    (tag : (X → Nat) → Bool) {f g} (hf : Admissible dist Q f) (hg : Admissible dist Q g)
    (hne : tag f ≠ tag g) :
    ∃ a b, Admissible dist Q a ∧ Admissible dist Q b ∧ tag a ≠ tag b ∧ Within 1 a b := by
  let n := (sites.map f).sum + (sites.map g).sum
  have hfb (x) : f x ≤ n := by
    have hh := finite_bound sites f x (allSites x)
    dsimp [n]
    omega
  have hgb (x) : g x ≤ n := by
    have hh := finite_bound sites g x (allSites x)
    dsimp [n]
    omega
  obtain ⟨k, _, hk⟩ := different_step (fun i => tag (interpolate f g i)) n (by
    simpa only [interpolate_zero, interpolate_done f g n hfb hgb] using hne)
  exact ⟨_, _, interpolate_admissible dist Q hQ hf hg k,
    interpolate_admissible dist Q hQ hf hg (k+1), hk, interpolate_step f g k⟩

/-- With at least one tick of adversarial uncertainty, full-grid exact recovery
on an interval-constrained Lipschitz model is possible iff its label is constant. -/
theorem noisy_recoverable_iff_constant (sites : List X) (allSites : ∀ x, x ∈ sites)
    (dist : X → X → Nat) (Q : X → Nat → Prop) (hQ : IntervalSections Q)
    (tag : (X → Nat) → Bool) {e : Nat} (he : 1 ≤ e) :
    Recoverable (Admissible dist Q) tag e ↔
    ∀ f g, Admissible dist Q f → Admissible dist Q g → tag f = tag g := by
  rw [recoverable_iff_separated]
  constructor
  · intro h f g hf hg
    apply Decidable.byContradiction
    intro hne
    obtain ⟨a, b, ha, hb, htag, hnear⟩ := opposite_neighbors sites allSites dist Q hQ tag hf hg hne
    apply h a b ha hb htag
    intro x
    have hn := hnear x
    omega
  · intro h f g hf hg htag
    exact False.elim (htag (h f g hf hg))

/-- Latent integer ticks are q report subunits apart. The adversarial error
radius is p subunits; the displayed amplitude in tick units is y/q. -/
def ScaledRecoverable (A : (X → Nat) → Prop) (tag : (X → Nat) → Bool) (p q : Nat) : Prop :=
  ∃ decode : (X → Nat) → Bool, ∀ f, A f → ∀ y,
    Within p (fun x => f x * q) y → decode y = tag f

/-- A single reading is losslessly decodable below half a latent tick. -/
theorem round_read (p q d y : Nat) (hhalf : 2 * p < q)
    (lo : d * q ≤ y + p) (hi : y ≤ d * q + p) : (y + p) / q = d := by
  apply Nat.div_eq_of_lt_le lo
  rw [Nat.succ_mul]
  omega

theorem scaled_small_recovery (A : (X → Nat) → Prop) (tag : (X → Nat) → Bool)
    (p q : Nat) (hhalf : 2 * p < q) : ScaledRecoverable A tag p q := by
  refine ⟨fun y => tag (fun x => (y x + p) / q), fun f _ y hy => ?_⟩
  change tag (fun x => (y x + p) / q) = tag f
  apply congrArg tag
  funext x
  exact round_read p q _ _ hhalf (hy x).1 (hy x).2

/-- With positive symbol spacing q, uniform full-grid recovery has the exact
half-tick boundary. Equality is on the impossible side for nonconstant tags. -/
theorem scaled_recovery_iff (sites : List X) (allSites : ∀ x, x ∈ sites)
    (dist : X → X → Nat) (Q : X → Nat → Prop) (hQ : IntervalSections Q)
    (tag : (X → Nat) → Bool) (p q : Nat) (_spacing : 0 < q) :
    ScaledRecoverable (Admissible dist Q) tag p q ↔
    2 * p < q ∨ ∀ f g, Admissible dist Q f → Admissible dist Q g → tag f = tag g := by
  classical
  constructor
  · rintro ⟨decode, hd⟩
    by_cases hsmall : 2 * p < q
    · exact Or.inl hsmall
    · right
      intro f g hf hg
      apply Decidable.byContradiction
      intro hne
      obtain ⟨a, b, ha, hb, htag, hnear⟩ := opposite_neighbors sites allSites dist Q hQ tag hf hg hne
      have hscaled : Within (2 * p) (fun x => a x * q) (fun x => b x * q) := by
        intro x
        have h₁ := Nat.mul_le_mul_right q (hnear x).1
        have h₂ := Nat.mul_le_mul_right q (hnear x).2
        simp only [Nat.succ_mul] at h₁ h₂
        dsimp only
        omega
      obtain ⟨y, hya, hyb⟩ := (overlap_iff p _ _).2 hscaled
      exact htag ((hd a ha y hya).symm.trans (hd b hb y hyb))
  · rintro (hsmall | hconst)
    · exact scaled_small_recovery _ tag p q hsmall
    · by_cases hex : ∃ f, Admissible dist Q f
      · obtain ⟨a, ha⟩ := hex
        exact ⟨fun _ => tag a, fun g hg _ _ => hconst a g ha hg⟩
      · exact ⟨fun _ => false, fun g hg _ _ => False.elim (hex ⟨g, hg⟩)⟩

#print axioms round_read
#print axioms scaled_small_recovery
#print axioms scaled_recovery_iff
#print axioms overlap_iff
#print axioms recoverable_iff_separated
#print axioms zero_noise_recoverable
#print axioms interpolate_zero
#print axioms interpolate_done
#print axioms interpolate_step
#print axioms interpolate_admissible
#print axioms finite_bound
#print axioms different_step
#print axioms opposite_neighbors
#print axioms noisy_recoverable_iff_constant

end M9Noise
