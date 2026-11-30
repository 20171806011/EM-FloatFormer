import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Algebraic and finite-information kernels for prefix-gated routing. -/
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
    apply Prod.ext <;> simp [pair, retain] <;> ring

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
end PrefixRouting
