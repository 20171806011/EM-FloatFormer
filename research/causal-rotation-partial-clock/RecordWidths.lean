import Charges
import Mathlib.Algebra.Order.Round

/-! Alignment with the strict records in the problem statement, and proof
that arbitrarily large such records exist for this very rotation. -/
noncomputable section
namespace PhaseCost.Rotation
open PhaseCost.Angles Real Finset

def gaussian : ℂ := ⟨3,4⟩
def β : ℝ := gaussian.arg / π
def nearest (x : ℝ) := |x - (round x : ℝ)|
def gap (d : ℕ) := nearest (d*β)
def StrictRecord (q : ℕ) := ∀ d : ℕ, 0 < d → d < q → gap q < gap d

theorem gaussian_eq : gaussian = (5:ℝ) * R := by
  apply Complex.ext <;> norm_num [gaussian, R]

theorem arg_align : gaussian.arg = θ := by
  rw [gaussian_eq, Complex.arg_real_mul _ (by norm_num)]
  rfl

theorem angle_scale (d : ℕ) : d*β*π = d*θ := by
  unfold β
  rw [arg_align, mul_assoc, div_mul_cancel₀ _ pi_ne_zero]

theorem error_scale (d : ℕ) (k : ℤ) :
    |d*β - (k:ℝ)| * π = |d*θ - (k:ℝ)*π| := by
  calc
    _ = |(d*β - (k:ℝ))*π| := by rw [abs_mul, abs_of_pos pi_pos]
    _ = _ := by rw [sub_mul, angle_scale]

theorem strict_iff (q : ℕ) : StrictRecord q ↔ Record q θ := by
  constructor
  · intro h
    refine ⟨round (q*β), ?_⟩
    intro d hd hlt j
    rw [← error_scale, ← error_scale]
    exact mul_lt_mul_of_pos_right ((h d hd hlt).trans_le (round_le _ j)) pi_pos
  · rintro ⟨k,h⟩ d hd hlt
    have b := h d hd hlt (round (d*β))
    rw [← error_scale, ← error_scale] at b
    exact (round_le _ k).trans_lt ((mul_lt_mul_iff_left₀ pi_pos).mp b)

def numerator : ℕ → ℤ
  | 0 => 0
  | 1 => 4
  | n+2 => 6*numerator (n+1) - 25*numerator n

theorem mod_five (n : ℕ) : numerator (n+1) % 5 = 4 := by
  induction n with
  | zero => decide
  | succ n ih => rw [numerator]; omega

theorem gaussian_sq : gaussian^2 = 6*gaussian-25 := by
  apply Complex.ext <;> norm_num [gaussian, pow_two]

theorem im_power (n : ℕ) : (gaussian^n).im = (numerator n:ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [numerator]
  | one => simp [numerator,gaussian]
  | more n a b =>
    have z : gaussian^(n+2) = 6*gaussian^(n+1)-25*gaussian^n := by
      rw [pow_add, gaussian_sq, pow_succ]
      ring
    rw [z,numerator]
    norm_num [Complex.mul_im,a,b]

theorem gap_pos {n : ℕ} (hn : 0 < n) : 0 < gap n := by
  apply abs_pos.mpr
  intro bad
  have eq : (n:ℝ)*θ = (round (n*β):ℝ)*π := by
    exact (angle_scale n).symm.trans (congrArg (· * π) (sub_eq_zero.mp bad))
  have vanishes : (R^n).im = 0 := by
    rw [R_as_angle, ← cis_nat, cis_im, eq, sin_int_mul_pi]
  have z : (numerator n : ℝ) = 0 := by
    rw [← im_power, gaussian_eq, mul_pow, ← Complex.ofReal_pow]
    rw [Complex.mul_im, Complex.ofReal_im, vanishes]
    ring
  have no : numerator n = 0 := by exact_mod_cast z
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have e := mod_five m
  change numerator (m+1) = 0 at no
  rw [no] at e
  norm_num at e

theorem gap_small {ε : ℝ} (h : 0 < ε) : ∃ d : ℕ, 0 < d ∧ gap d < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (1/ε))
  have big : 1 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn)
  have tight : 1 < (n:ℝ)*ε := (div_lt_iff₀ h).mp ((le_max_right _ _).trans_lt hn)
  obtain ⟨a,_,b,_,ne,k,bound⟩ := circular (range n) (fun i => i*β) 1
    zero_lt_one (by simpa using big)
  rw [card_range, mul_one] at bound
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have small : |a*β-b*β-(k:ℝ)| < ε := by
    apply (mul_lt_mul_iff_left₀ pos).mp
    exact bound.trans_lt (by rwa [mul_comm])
  rcases lt_or_gt_of_ne ne with ab | ba
  · refine ⟨b-a, Nat.sub_pos_of_lt ab, (round_le _ (-k)).trans_lt ?_⟩
    rw [Nat.cast_sub ab.le, Int.cast_neg, ← abs_neg (a*β-b*β-(k:ℝ))] at *
    convert small using 2
    ring
  · refine ⟨a-b, Nat.sub_pos_of_lt ba, (round_le _ k).trans_lt ?_⟩
    rw [Nat.cast_sub ba.le, sub_mul]
    exact small

theorem unbounded (M : ℕ) : ∃ q : ℕ, M < q ∧ StrictRecord q := by
  classical
  let A := Icc 1 (M+1)
  obtain ⟨a,ha,least⟩ := exists_min_image A gap ⟨1, mem_Icc.mpr (by omega)⟩
  have positive : 0 < gap a := gap_pos (mem_Icc.mp ha).1
  have some := gap_small positive
  let q := Nat.find some
  obtain ⟨hq,hg⟩ : 0 < q ∧ gap q < gap a := Nat.find_spec some
  refine ⟨q,?_,?_⟩
  · by_contra! bad
    exact hg.not_ge (least q (mem_Icc.mpr (by omega)))
  · intro d hd lt
    have no := Nat.find_min some lt
    exact hg.trans_le (le_of_not_gt (fun h => no ⟨hd,h⟩))

/-- No limit, hidden density hypothesis, auxiliary solution, or unnamed
constant is required. Positive q is a strict record for arg(3+4i)/π. -/
theorem on_records {q p : ℕ} (hq : 0 < q) (record : StrictRecord q) (hp : 0 < p) :
    (2*q)^5 < 2^96 * (min p (2*q) * width (2*q) p) ∧
    slots (2*q) p * (2*q)^4 < 2^97 * width (2*q) p ∧
    slots (2*q) p * width (2*q) 0 < 2^99 * width (2*q) p ∧
    width (2*q) p ≤ slots (2*q) p * width (2*q) 0 :=
  main hq ((strict_iff q).mp record) hp

#print axioms gaussian_eq
#print axioms arg_align
#print axioms angle_scale
#print axioms error_scale
#print axioms strict_iff
#print axioms mod_five
#print axioms gaussian_sq
#print axioms im_power
#print axioms gap_pos
#print axioms gap_small
#print axioms unbounded
#print axioms on_records

end PhaseCost.Rotation
