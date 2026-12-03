import Hall
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Fixed-source scalar strip. A history h names the sheet and its first read
does not contain the residual t. A follow-up with integer start j returns the
single scalar j+t at zero noise, or j+t±s with equiprobable signed noise.
No independence, distributional, or integral claim is hidden in the exact
pointwise statements below.
-/
namespace M5.Scalar

open M5.Hall

abbrev Residual := {t : ℝ // 0 ≤ t ∧ t < 1}

def pack (j : Nat) (t : Residual) : ℝ := (j : ℝ) + t.val

/-- Half-open endpoints are essential. Distinct unit strips do not intersect. -/
theorem pack_injective {j k : Nat} {t u : Residual} (eq : pack j t = pack k u) :
    j = k ∧ t = u := by
  change (j : ℝ) + t.val = (k : ℝ) + u.val at eq
  have ordered : ∀ (a b : Nat), a < b → (a : ℝ) + 1 ≤ (b : ℝ) := by
    intro a b h
    exact_mod_cast Nat.succ_le_of_lt h
  have same : j = k := by
    rcases Nat.lt_trichotomy j k with lt | same | gt
    · have h := ordered _ _ lt
      linarith [t.property.2, u.property.1]
    · exact same
    · have h := ordered _ _ gt
      linarith [u.property.2, t.property.1]
  subst k
  exact ⟨rfl, Subtype.ext (add_left_cancel eq)⟩

/-- Recover a compatible (start,residual). Only values actually in a strip
matter. This definition avoids an unnecessary floor-ring dependency. -/
noncomputable def unpack (y : ℝ) : Option (Nat × Residual) := by
  classical
  exact if h : ∃ p : Nat × Residual, pack p.1 p.2 = y then some h.choose else none

theorem unpack_pack (j : Nat) (t : Residual) : unpack (pack j t) = some (j,t) := by
  classical
  have has : ∃ p : Nat × Residual, pack p.1 p.2 = pack j t := ⟨(j,t),rfl⟩
  unfold unpack
  rw [dite_eq_left has]
  obtain ⟨h₁,h₂⟩ := pack_injective has.choose_spec
  exact congrArg some (Prod.ext h₁ h₂)

variable {H M : Type}

def ScalarExact (read : M → H → Nat) (hist : List H) (ms : List M) : Prop :=
  ∃ enc : {x // x ∈ hist} → M, ∃ dec : M → ℝ → Option (H × Residual),
    ∀ x, enc x ∈ ms ∧ ∀ t, dec (enc x) (pack (read (enc x) x.val) t) = some (x.val,t)

/-- The same finite message assignment serves every real t in [0,1).
The projection and reconstruction use only scalar values available to the decoder. -/
theorem scalar_iff_exact (read : M → H → Nat) (hist : List H) (ms : List M) :
    ScalarExact read hist ms ↔ ExactCode read hist ms := by
  rw [←folded_iff_exact (⟨0, le_rfl, zero_lt_one⟩ : Residual)]
  constructor
  · rintro ⟨enc, dec, ok⟩
    exact ⟨enc, fun m j t => dec m (pack j t), ok⟩
  · rintro ⟨enc, dec, ok⟩
    refine ⟨enc, fun m y => (unpack y).bind (fun p => dec m p.1 p.2), ?_⟩
    intro x
    refine ⟨(ok x).1, ?_⟩
    intro t
    simp [unpack_pack, (ok x).2]

/-- Full fixed-source scalar theorem for any number of candidate reads. -/
theorem scalar_iff_capacity {A : Type} [DecidableEq H] [DecidableEq A]
    (read : A → H → Nat) (hist : List H) (acts : List A) (alph : A → List Nat)
    (k : A → Nat) (hh : hist.Nodup) (ha : acts.Nodup)
    (hy : ∀ a ∈ acts, (alph a).Nodup) (cov : ∀ a ∈ acts, ∀ x ∈ hist, read a x ∈ alph a) :
    ScalarExact (fun (m : A × Nat) => read m.1) hist (copies acts k) ↔
      ∀ t : List H, t.Nodup → t ⊆ hist →
        t.length ≤ (acts.map (fun a => k a * returnCount read alph t a)).sum :=
  (scalar_iff_exact ..).trans (multiplicity_criterion read hist acts alph k hh ha hy cov)

/-- At touching starts j,j+1 every upper-tail plus-report is the very same
real number as one lower-tail minus-report at the next sheet; their residuals
differ by 1−2s. The parameter w ranges over the complete strip of width 2s. -/
theorem adjacent_coupling (j : Nat) (s w : ℝ) (small : 2*s ≤ 1) (hw : 0 ≤ w) (hw' : w < 2*s) :
    (0 ≤ 1-2*s+w ∧ 1-2*s+w < 1) ∧ (0 ≤ w ∧ w < 1) ∧
    (j : ℝ) + (1-2*s+w) + s = ((j+1 : Nat) : ℝ) + w - s := by
  simp only [Nat.cast_add, Nat.cast_one]
  exact ⟨⟨by linarith, by linarith⟩, ⟨hw, by linarith⟩, by linarith⟩

/-- Two residuals on one sheet collide on every noiseless interior w.
The sum of their squared losses at any real estimate d is at least 2s². -/
theorem interior_coupling (j : Nat) (s w d : ℝ) (hs : 0 ≤ s)
    (hw : 0 ≤ w) (hw' : w < 1 - 2*s) :
    (0 ≤ w ∧ w < 1) ∧ (0 ≤ w+2*s ∧ w+2*s < 1) ∧
    (j : ℝ) + w + s = (j : ℝ) + (w+2*s) - s ∧
    2*s^2 ≤ (d-w)^2 + (d-(w+2*s))^2 := by
  refine ⟨⟨hw, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
  nlinarith only [sq_nonneg (d-w-s)]

-- Shift both observed coordinates by the known s, and put the first start
-- at zero. All intervals below are half-open, including their left endpoint.
noncomputable def hit (l r y : ℝ) : Nat :=
  if l ≤ y ∧ y < r then 1 else 0

/-- Equal-density contributions of the four (sheet,noise sign) atoms.
Dividing this sum by four gives the branch error density under uniform
residual and equally likely sheets and signs. True means second sheet. -/
noncomputable def branchDensity (s y : ℝ) (guess : Bool) : Nat :=
  if guess then hit 0 1 y + hit (2*s) (1+2*s) y
  else hit 1 2 y + hit (1+2*s) (2+2*s) y

noncomputable def threshold (y : ℝ) : Bool := decide (1 ≤ y)

theorem threshold_density (s y : ℝ) (hs : 0 ≤ s) (small : 2*s ≤ 1) :
    branchDensity s y (threshold y) = hit 1 (1+2*s) y := by
  by_cases right : 1 ≤ y
  · have no : ¬y < 1 := not_lt.mpr right
    have start : 2*s ≤ y := le_trans small right
    simp [branchDensity, threshold, hit, right, no, start]
  · have later : ¬1+2*s ≤ y := by linarith
    simp [branchDensity, threshold, hit, right, later]

theorem branch_density_lower (s y : ℝ) (small : 2*s ≤ 1) (guess : Bool) :
    hit 1 (1+2*s) y ≤ branchDensity s y guess := by
  by_cases part : 1 ≤ y ∧ y < 1+2*s
  · have hi : y < 2 := by linarith [part.2]
    have lo : 2*s ≤ y := le_trans small part.1
    have no : ¬y < 1 := not_lt.mpr part.1
    have later : ¬1+2*s ≤ y := not_le.mpr part.2
    cases guess <;> simp [branchDensity, hit, part, part.1, part.2, hi, lo, no, later]
  · simp [hit, part]

noncomputable def coordinateDensity (s y d : ℝ) : ℝ :=
  (if 0 ≤ y ∧ y < 1 then (d-y)^2 else 0) +
  (if 2*s ≤ y ∧ y < 1+2*s then (d-(y-2*s))^2 else 0)

noncomputable def midpoint (s y : ℝ) : ℝ :=
  if y < 2*s then y else if y < 1 then y-s else y-2*s

/-- A common decoder attains the pointwise minimum on the entire real
line, including the tails. Divide the displayed density by two for the
two equiprobable signs and a unit-length uniform source. -/
theorem midpoint_density (s y : ℝ) (hs : 0 ≤ s) :
    coordinateDensity s y (midpoint s y) = (if 2*s ≤ y ∧ y < 1 then 2*s^2 else 0) := by
  by_cases l : y < 2*s
  · simp [coordinateDensity, midpoint, l, not_le.mpr l]
  · by_cases r : y < 1
    · have h₀ : 0 ≤ y := by linarith
      have h₁ : y < 1+2*s := by linarith
      simp [coordinateDensity, midpoint, l, r, le_of_not_gt l, h₀, h₁]
      ring
    · simp [coordinateDensity, midpoint, l, r]

theorem coordinate_density_lower (s y d : ℝ) (hs : 0 ≤ s) :
    (if 2*s ≤ y ∧ y < 1 then 2*s^2 else 0) ≤ coordinateDensity s y d := by
  by_cases mix : 2*s ≤ y ∧ y < 1
  · have h₀ : 0 ≤ y := by linarith [mix.1]
    have h₁ : y < 1+2*s := by linarith [mix.2]
    simp [coordinateDensity, mix, h₀, h₁, mix.1, mix.2]
    nlinarith only [sq_nonneg (d-y+s)]
  · simp only [ite_eq_right mix, coordinateDensity]
    apply add_nonneg <;> split <;> first | apply sq_nonneg | exact le_rfl

/-- A gap of two is a guard interval for radius at most one half, even
for arbitrary bounded noise. No distributional hypothesis is needed. -/
def Guarded (j : H → Nat) (enc : H → M) : Prop :=
  ∀ i k, i ≠ k → enc i = enc k → j i + 2 ≤ j k ∨ j k + 2 ≤ j i

def Feasible (j : H → Nat) (enc : H → M) (s : ℝ) (m : M) (y : ℝ) (i : H) : Prop :=
  enc i = m ∧ (j i : ℝ)-s ≤ y ∧ y < (j i : ℝ)+1+s

private theorem unique_feasible (j : H → Nat) (enc : H → M) (s y : ℝ) (small : 2*s ≤ 1)
    (safe : Guarded j enc) {m : M} {i k : H} (hi : Feasible j enc s m y i)
    (hk : Feasible j enc s m y k) : i = k := by
  by_contra ne
  obtain lt | gt := safe i k ne (hi.1.trans hk.1.symm)
  · have left : (j i : ℝ) + 2 ≤ (j k : ℝ) := by exact_mod_cast lt
    linarith [hk.2.1, hi.2.2]
  · have right : (j k : ℝ) + 2 ≤ (j i : ℝ) := by exact_mod_cast gt
    linarith [hi.2.1, hk.2.2]

/-- Implement a decoder by finding the unique compatible history in its
message. The residual estimate y-j is real and may be clipped if required. -/
noncomputable def guardedDecoder (j : H → Nat) (enc : H → M) (s : ℝ) (m : M) (y : ℝ) :
    Option (H × ℝ) := by
  classical
  exact if h : ∃ i, Feasible j enc s m y i then some (h.choose, y - (j h.choose : ℝ)) else none

theorem guarded_sample_bound (j : H → Nat) (enc : H → M) (s : ℝ) (small : 2*s ≤ 1)
    (safe : Guarded j enc) (i : H) (t : Residual) (y : ℝ) (noise : |y - pack (j i) t| ≤ s) :
    ∃ d : ℝ, guardedDecoder j enc s (enc i) y = some (i, d) ∧ |d - t.val| ≤ s := by
  classical
  rw [abs_le] at noise
  dsimp [pack] at noise
  have ok : Feasible j enc s (enc i) y i :=
    ⟨rfl, by linarith [t.property.1,noise.1], by linarith [t.property.2,noise.2]⟩
  have has : ∃ k, Feasible j enc s (enc i) y k := ⟨i,ok⟩
  have unique := unique_feasible j enc s y small safe has.choose_spec ok
  refine ⟨y - (j i : ℝ), ?_, ?_⟩
  · simp [guardedDecoder, has, unique]
  · rw [abs_le]
    exact ⟨by linarith [noise.1],by linarith [noise.2]⟩

#print axioms pack_injective
#print axioms unpack_pack
#print axioms scalar_iff_exact
#print axioms scalar_iff_capacity
#print axioms adjacent_coupling
#print axioms interior_coupling
#print axioms threshold_density
#print axioms branch_density_lower
#print axioms midpoint_density
#print axioms coordinate_density_lower
#print axioms unique_feasible
#print axioms guarded_sample_bound

end M5.Scalar
