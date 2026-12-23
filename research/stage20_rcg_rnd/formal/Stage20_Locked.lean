import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# EM-FloatFormer Stage 20 Locked Formal Theorems (`Stage20_Locked`)

Machine-checked Lean 4.36.0 (`mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
formalization of Stage 20 locked contract specifications `20-E` through `20-K`,
engineered to compile cleanly under `-DwarningAsError=true` and pass strict 1:1
transitive kernel audit against `{propext, Classical.choice, Quot.sound}`.

## Public Theorems

1. `c4_exact_power` (`20-E`):
   Exact `C4` integer group action `(I, Q), (-Q, I), (-I, -Q), (Q, -I)` on `ℤ × ℤ`,
   identity/composition/inverse/order-4 group laws, exact squared-norm `I² + Q²`
   and ordered-square `(min(I², Q²), max(I², Q²))` invariance, closure on the
   symmetric bounded interval `[-32767, 32767]`, and explicit failure witness for
   `minInt16 = -32768` under negation and quarter-turns.
2. `comp_fiber_and_interventions` (`20-F`):
   Exact fiber counts across all `256` states `Fin 4 → Fin 4`: `16` preimages per
   `(x1, x2)`; fixing any directed edge leaves `16` preimages per `x1`; for `x2`,
   fixing edge `0 → 3` (or `3 → 0`) gives `32` parity-compatible / `0` incompatible
   preimages while every other edge gives `16`; plus exact proofs of `T1(t)`, `T2(t)`,
   compensating `T1(1) T2(-1)` invariance, shared-endpoint `π2 + 1` preserving edge
   `0 → 3` while shifting `x2` by `+2 (mod 4)`, and exact bijection option-map inversion.
3. `canonical_relabel_conjugate` (`20-G`):
   For any 4-slot permutation `σ : FinPerm 4`, pairwise distinct start times, and
   Hermitian upper-triangular operator matrix, canonical ascending-start relabeling
   with reversal conjugation recovers the identical canonical starts, identical
   canonical Hermitian matrix, and identical ordered canonical query endpoints —
   paired with an explicit counterexample showing distinctness cannot be omitted.
4. `tree_gauge_and_cycle` (`20-H`):
   On any finite rooted tree with unit-modulus conjugate-symmetric edges, there exists
   a unit-modulus node potential trivializing every tree edge (both directions) to `1`;
   adding any chord preserves the fundamental cycle product under all local unit-modulus
   gauges; collinear nonzero triples have normalized Wilson loop `= 1`; and explicit
   non-collinear witness `z₁ = (1, 0), z₂ = (1, 1), z₃ = (1, i)` gives unnormalized
   loop `1 + i` (`Im = 1 ≠ 0`) and normalized loop with strictly positive imaginary part.
5. `centered_phase_bound` (`20-I`):
   For `L ≥ 1`, `0 ≤ t < L`, `τ = t - (L - 1)/2`, exact bound `|δ * τ| ≤ |δ| * (L - 1)/2`,
   exact unit-circle chord bound `‖exp(i θ) - 1‖ ≤ |θ|`, and combined sample perturbation
   bound `‖exp(i δ τ) * x - x‖ ≤ |δ| * ((L - 1) / 2) * ‖x‖`.
6. `triangle_covariance` (`20-J`):
   For fixed symmetric support `M`, real positive degrees, and real scale `α`,
   `G D_deg⁻¹ G` and the masked RMS-normalized EM2 layer are strictly gauge-covariant
   under diagonal unit-modulus `D`; real scaling and RMS normalization preserve
   Hermitian symmetry; and pure 3-point Wilson-loop inputs cannot distinguish two
   Hermitian states related by a node phase flip with opposite ground-truth sign.
7. `integer_gate_certificates` (`20-K`):
   Exact float-free integer tail certificates (scaled by `600`) for `Binom(64, 4/5)`
   boundaries `60/61` and `40/41`, exact McNemar `11:0` vs `10:0` and complete
   feasible `(w, l)` threshold characterization (`w + l ≤ 64`, `l = 0..19` and
   infeasibility for `l ≥ 20`), and exact DIR `f = 48..64` threshold characterization.
-/

namespace Stage20_Locked

open scoped BigOperators

/-! ## Shared Primitives & Private Helpers -/

/-- Explicit finite bijection (permutation) on `Fin n`. -/
structure FinPerm (n : ℕ) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i : Fin n, invFun (toFun i) = i
  right_inv : ∀ i : Fin n, toFun (invFun i) = i

/-- Complex `K`-dimensional frame vector space `ℂ^K`. -/
abbrev Vec (K : ℕ) := Fin K → ℂ

/-- Finite Hermitian inner product `⟨x, y⟩ = ∑ j, conj(x j) * y j` on `ℂ^K`. -/
noncomputable def cInner {K : ℕ} (x y : Vec K) : ℂ :=
  ∑ j : Fin K, starRingEnd ℂ (x j) * y j

/-- Normalized pairwise edge `⟨x, y⟩ / ‖⟨x, y⟩‖`. -/
noncomputable def normEdge {K : ℕ} (x y : Vec K) : ℂ :=
  cInner x y / (‖cInner x y‖ : ℂ)

/-- Unnormalized 3-point Wilson loop `⟨z₁, z₂⟩ * ⟨z₂, z₃⟩ * ⟨z₃, z₁⟩`. -/
noncomputable def rawWilsonLoop {K : ℕ} (z₁ z₂ z₃ : Vec K) : ℂ :=
  cInner z₁ z₂ * cInner z₂ z₃ * cInner z₃ z₁

/-- Normalized 3-point Wilson loop `U₁₂ * U₂₃ * U₃₁`. -/
noncomputable def normWilsonLoop {K : ℕ} (z₁ z₂ z₃ : Vec K) : ℂ :=
  normEdge z₁ z₂ * normEdge z₂ z₃ * normEdge z₃ z₁

/-- Diagonal gauge transformation `(D* G D)_{ij} = conj(d i) * G i j * d j`. -/
def matGauge {n : ℕ} (d : Fin n → ℂ) (G : Fin n → Fin n → ℂ) : Fin n → Fin n → ℂ :=
  fun i j => starRingEnd ℂ (d i) * G i j * d j

private lemma conj_conj (z : ℂ) : starRingEnd ℂ (starRingEnd ℂ z) = z := by
  apply Complex.ext
  · rw [Complex.conj_re, Complex.conj_re]
  · rw [Complex.conj_im, Complex.conj_im, neg_neg]

private lemma conj_mul_self (z : ℂ) : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

private lemma normSq_conj (z : ℂ) : Complex.normSq (starRingEnd ℂ z) = Complex.normSq z := by
  rw [Complex.normSq_apply, Complex.normSq_apply, Complex.conj_re, Complex.conj_im]
  ring

private lemma normSq_pos_of_ne_zero {z : ℂ} (hz : z ≠ 0) : 0 < Complex.normSq z :=
  lt_of_le_of_ne (Complex.normSq_nonneg z) (Ne.symm (mt Complex.normSq_eq_zero.mp hz))

private lemma conj_mul_eq_one {u : ℂ} (hu : Complex.normSq u = 1) :
    starRingEnd ℂ u * u = 1 := by
  rw [conj_mul_self, hu, Complex.ofReal_one]

private lemma mul_conj_eq_one {u : ℂ} (hu : Complex.normSq u = 1) :
    u * starRingEnd ℂ u = 1 := by
  rw [Complex.mul_conj, hu, Complex.ofReal_one]

private lemma norm_conj_eq (z : ℂ) : ‖starRingEnd ℂ z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def, normSq_conj]

private lemma finPerm_injective {n : ℕ} (σ : FinPerm n) {i j : Fin n}
    (h : σ.toFun i = σ.toFun j) : i = j := by
  have h1 := congrArg σ.invFun h
  rw [σ.left_inv i, σ.left_inv j] at h1
  exact h1

/-! ## Section 1: Theorem `20-E` (`c4_exact_power`) -/

/-- Exact addition modulo 4 on `Fin 4`. -/
def z4Add (a b : Fin 4) : Fin 4 :=
  ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Exact negation modulo 4 on `Fin 4`. -/
def z4Neg (a : Fin 4) : Fin 4 :=
  ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Exact subtraction modulo 4 on `Fin 4`. -/
def z4Sub (a b : Fin 4) : Fin 4 :=
  z4Add a (z4Neg b)

private lemma fin4_elim {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (k : Fin 4) : P k := by
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma z4Add_comm (a b : Fin 4) : z4Add a b = z4Add b a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma z4Add_assoc (a b c : Fin 4) : z4Add (z4Add a b) c = z4Add a (z4Add b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma z4Add_zero (a : Fin 4) : z4Add a 0 = a := by
  fin_cases a <;> decide

private lemma z4Add_neg_cancel (a : Fin 4) : z4Add a (z4Neg a) = 0 := by
  fin_cases a <;> decide

private lemma z4Add_right_comm (a b c : Fin 4) :
    z4Add (z4Add a b) c = z4Add (z4Add a c) b := by
  rw [z4Add_assoc, z4Add_comm b c, ← z4Add_assoc]

private lemma z4Add_add_add_comm (a b c d : Fin 4) :
    z4Add (z4Add a b) (z4Add c d) = z4Add (z4Add a c) (z4Add b d) := by
  rw [z4Add_assoc a b (z4Add c d), ← z4Add_assoc b c d, z4Add_comm b c,
    z4Add_assoc c b d, ← z4Add_assoc a c (z4Add b d)]

private lemma z4Sub_zero_right (a : Fin 4) : z4Sub a 0 = a := by
  fin_cases a <;> decide

private lemma z4Sub_zero_left (a : Fin 4) : z4Sub 0 a = z4Neg a := by
  fin_cases a <;> decide

/-- Exact integer `C4` quarter-turn action on `(I, Q) ∈ ℤ × ℤ`. -/
def c4Act (k : Fin 4) (p : ℤ × ℤ) : ℤ × ℤ :=
  match k.val with
  | 0 => (p.1, p.2)
  | 1 => (-p.2, p.1)
  | 2 => (-p.1, -p.2)
  | _ => (p.2, -p.1)

/-- Exact integer squared power `I² + Q²`. -/
def intPower (p : ℤ × ℤ) : ℤ :=
  p.1 * p.1 + p.2 * p.2

/-- Symmetric bounded signed 16-bit interval `[-32767, 32767]²`. -/
def inSymInt16 (p : ℤ × ℤ) : Prop :=
  -32767 ≤ p.1 ∧ p.1 ≤ 32767 ∧ -32767 ≤ p.2 ∧ p.2 ≤ 32767

/-- Full asymmetric signed 16-bit interval `[-32768, 32767]²`. -/
def inInt16 (p : ℤ × ℤ) : Prop :=
  -32768 ≤ p.1 ∧ p.1 ≤ 32767 ∧ -32768 ≤ p.2 ∧ p.2 ≤ 32767

/-- **Theorem 20-E (`c4_exact_power`)**:
For all `I, Q : ℤ` and `k, m : Fin 4`:
1. `c4Act` defines a `C4` group action (identity, composition law, left/right inverse,
   and 4-fold periodicity);
2. `intPower (I, Q) = I² + Q²` and the ordered squared-component pair
   `(min(I², Q²), max(I², Q²))` are strictly invariant under all `k : Fin 4`;
3. `c4Act` preserves the symmetric bounded interval `[-32767, 32767]²`;
4. `minInt16 = -32768` violates closure of `[-32768, 32767]²` under `k = 1, 2, 3`. -/
theorem c4_exact_power :
    (∀ I Q : ℤ, c4Act 0 (I, Q) = (I, Q)) ∧
    (∀ (k m : Fin 4) (I Q : ℤ),
      c4Act k (c4Act m (I, Q)) = c4Act (z4Add k m) (I, Q)) ∧
    (∀ (k : Fin 4) (I Q : ℤ),
      c4Act (z4Neg k) (c4Act k (I, Q)) = (I, Q) ∧
      c4Act k (c4Act (z4Neg k) (I, Q)) = (I, Q) ∧
      c4Act k (c4Act k (c4Act k (c4Act k (I, Q)))) = (I, Q)) ∧
    (∀ (k : Fin 4) (I Q : ℤ),
      intPower (c4Act k (I, Q)) = intPower (I, Q) ∧
      min ((c4Act k (I, Q)).1 ^ 2) ((c4Act k (I, Q)).2 ^ 2) = min (I ^ 2) (Q ^ 2) ∧
      max ((c4Act k (I, Q)).1 ^ 2) ((c4Act k (I, Q)).2 ^ 2) = max (I ^ 2) (Q ^ 2)) ∧
    (∀ (k : Fin 4) (I Q : ℤ), inSymInt16 (I, Q) → inSymInt16 (c4Act k (I, Q))) ∧
    (inInt16 (-32768, 0) ∧ ¬ inInt16 (c4Act 2 (-32768, 0)) ∧
      ¬ inInt16 (c4Act 3 (-32768, 0)) ∧
      inInt16 (0, -32768) ∧ ¬ inInt16 (c4Act 1 (0, -32768))) := by
  have hc4_step : ∀ (m : Fin 4) (I Q : ℤ),
      c4Act 1 (c4Act m (I, Q)) = c4Act (z4Add m 1) (I, Q) := by
    intro m I Q
    revert m
    refine fin4_elim ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · exact Prod.ext (by change -(-Q) = Q; ring) rfl
    · exact Prod.ext (by change -(-I) = I; ring) rfl
  have hc4_comp : ∀ (k m : Fin 4) (I Q : ℤ),
      c4Act k (c4Act m (I, Q)) = c4Act (z4Add k m) (I, Q) := by
    intro k m I Q
    revert k
    refine fin4_elim ?_ ?_ ?_ ?_
    · have h0m : z4Add 0 m = m := by fin_cases m <;> decide
      rw [h0m]
      rfl
    · rw [hc4_step m I Q, z4Add_comm m 1]
    · have h2step : c4Act 2 (c4Act m (I, Q)) = c4Act 1 (c4Act 1 (c4Act m (I, Q))) := rfl
      have h2m : z4Add (z4Add m 1) 1 = z4Add 2 m := by fin_cases m <;> decide
      rw [h2step, hc4_step m I Q, hc4_step (z4Add m 1) I Q, h2m]
    · have h3step : ∀ p : ℤ × ℤ, c4Act 3 p = c4Act 1 (c4Act 2 p) := fun p =>
        Prod.ext (by change p.2 = -(-p.2); ring) rfl
      have h2step : c4Act 2 (c4Act m (I, Q)) = c4Act 1 (c4Act 1 (c4Act m (I, Q))) := rfl
      have h3m : z4Add (z4Add (z4Add m 1) 1) 1 = z4Add 3 m := by fin_cases m <;> decide
      rw [h3step, h2step, hc4_step m I Q, hc4_step (z4Add m 1) I Q,
        hc4_step (z4Add (z4Add m 1) 1) I Q, h3m]
  refine ⟨?_, hc4_comp, ?_, ?_, ?_, ?_⟩
  · intro _ _
    rfl
  · intro k I Q
    refine ⟨?_, ?_, ?_⟩
    · rw [hc4_comp, z4Add_comm, z4Add_neg_cancel]
      rfl
    · rw [hc4_comp, z4Add_neg_cancel]
      rfl
    · have h4 : z4Add (z4Add (z4Add k k) k) k = 0 := by fin_cases k <;> decide
      rw [hc4_comp, hc4_comp, hc4_comp, h4]
      rfl
  · intro k I Q
    refine ⟨?_, ?_, ?_⟩
    · revert k
      refine fin4_elim ?_ ?_ ?_ ?_
      · rfl
      · change (-Q) * (-Q) + I * I = I * I + Q * Q; ring
      · change (-I) * (-I) + (-Q) * (-Q) = I * I + Q * Q; ring
      · change Q * Q + (-I) * (-I) = I * I + Q * Q; ring
    · revert k
      refine fin4_elim ?_ ?_ ?_ ?_
      · rfl
      · change min ((-Q) ^ 2) (I ^ 2) = min (I ^ 2) (Q ^ 2); rw [neg_sq, min_comm]
      · change min ((-I) ^ 2) ((-Q) ^ 2) = min (I ^ 2) (Q ^ 2); rw [neg_sq, neg_sq]
      · change min (Q ^ 2) ((-I) ^ 2) = min (I ^ 2) (Q ^ 2); rw [neg_sq, min_comm]
    · revert k
      refine fin4_elim ?_ ?_ ?_ ?_
      · rfl
      · change max ((-Q) ^ 2) (I ^ 2) = max (I ^ 2) (Q ^ 2); rw [neg_sq, max_comm]
      · change max ((-I) ^ 2) ((-Q) ^ 2) = max (I ^ 2) (Q ^ 2); rw [neg_sq, neg_sq]
      · change max (Q ^ 2) ((-I) ^ 2) = max (I ^ 2) (Q ^ 2); rw [neg_sq, max_comm]
  · intro k I Q ⟨h1, h2, h3, h4⟩
    revert k
    refine fin4_elim ?_ ?_ ?_ ?_
    · exact ⟨h1, h2, h3, h4⟩
    · exact ⟨by change -32767 ≤ -Q; omega, by change -Q ≤ 32767; omega, h1, h2⟩
    · exact ⟨by change -32767 ≤ -I; omega, by change -I ≤ 32767; omega,
        by change -32767 ≤ -Q; omega, by change -Q ≤ 32767; omega⟩
    · exact ⟨h3, h4, by change -32767 ≤ -I; omega, by change -I ≤ 32767; omega⟩
  · refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_, ?_,
      ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
    · intro h
      have h2 : -(-32768 : ℤ) ≤ 32767 := h.2.1
      omega
    · intro h
      have h4 : -(-32768 : ℤ) ≤ 32767 := h.2.2.2
      omega
    · intro h
      have h2 : -(-32768 : ℤ) ≤ 32767 := h.2.1
      omega

/-! ## Section 2: Theorem `20-F` (`comp_fiber_and_interventions`) -/

/-- Canonical construction of a 4-slot phase assignment `Fin 4 → Fin 4` from 4 entries. -/
def mkState4 (p0 p1 p2 p3 : Fin 4) : Fin 4 → Fin 4 :=
  fun i => match i.val with
    | 0 => p0
    | 1 => p1
    | 2 => p2
    | _ => p3

/-- Exact count of states in `Fin 4 → Fin 4` (256 total) satisfying Boolean predicate `P`. -/
def countStates4 (P : (Fin 4 → Fin 4) → Bool) : ℕ :=
  ∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
    if P (mkState4 p0 p1 p2 p3) then 1 else 0

/-- Directed mod-4 edge phase difference `k_{uv} = (φ v - φ u) mod 4`. -/
def edgeZ4 (φ : Fin 4 → Fin 4) (u v : Fin 4) : Fin 4 :=
  z4Sub (φ v) (φ u)

/-- B2 `comp1` modular sum `x1 = k01 + k23 + δ1 (mod 4)`. -/
def compX1 (φ : Fin 4 → Fin 4) (δ1 : Fin 4) : Fin 4 :=
  z4Add (z4Add (edgeZ4 φ 0 1) (edgeZ4 φ 2 3)) δ1

/-- B2 `comp2` modular sum `x2 = k02 + k32 + δ2 (mod 4)`. -/
def compX2 (φ : Fin 4 → Fin 4) (δ2 : Fin 4) : Fin 4 :=
  z4Add (z4Add (edgeZ4 φ 0 2) (edgeZ4 φ 3 2)) δ2

/-- `comp1` intervention `T1(t)`: rotate target slot `1` by `+t (mod 4)`. -/
def c1T1 (t : Fin 4) (φ : Fin 4 → Fin 4) : Fin 4 → Fin 4 :=
  fun i => if i = 1 then z4Add (φ 1) t else φ i

/-- `comp1` intervention `T2(t)`: rotate target slot `3` by `+t (mod 4)`. -/
def c1T2 (t : Fin 4) (φ : Fin 4 → Fin 4) : Fin 4 → Fin 4 :=
  fun i => if i = 3 then z4Add (φ 3) t else φ i

/-- `comp2` intervention `T1(t)`: rotate source slot `0` by `-t (mod 4)`. -/
def c2T1 (t : Fin 4) (φ : Fin 4 → Fin 4) : Fin 4 → Fin 4 :=
  fun i => if i = 0 then z4Sub (φ 0) t else φ i

/-- `comp2` intervention `T2(t)`: rotate source slot `3` by `-t (mod 4)`. -/
def c2T2 (t : Fin 4) (φ : Fin 4 → Fin 4) : Fin 4 → Fin 4 :=
  fun i => if i = 3 then z4Sub (φ 3) t else φ i

/-- `comp2` shared-endpoint intervention `π2 + 1`: rotate slot `2` by `+1 (mod 4)`. -/
def c2SharedPlus1 (φ : Fin 4 → Fin 4) : Fin 4 → Fin 4 :=
  fun i => if i = 2 then z4Add (φ 2) 1 else φ i

private lemma mkState4_0 (p0 p1 p2 p3 : Fin 4) : mkState4 p0 p1 p2 p3 0 = p0 := rfl
private lemma mkState4_1 (p0 p1 p2 p3 : Fin 4) : mkState4 p0 p1 p2 p3 1 = p1 := rfl
private lemma mkState4_2 (p0 p1 p2 p3 : Fin 4) : mkState4 p0 p1 p2 p3 2 = p2 := rfl
private lemma mkState4_3 (p0 p1 p2 p3 : Fin 4) : mkState4 p0 p1 p2 p3 3 = p3 := rfl

private lemma mkState4_eta (φ : Fin 4 → Fin 4) :
    mkState4 (φ 0) (φ 1) (φ 2) (φ 3) = φ := by
  funext i
  fin_cases i <;> rfl

private lemma z4Sub_add_cancel (a b : Fin 4) : z4Add (z4Sub a b) b = a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma z4Add_sub_cancel (a b : Fin 4) : z4Sub (z4Add a b) b = a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma z4Add_eq_iff (a b c : Fin 4) : (z4Add a b == c) = (a == z4Sub c b) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma z4Sub_shift (s a b : Fin 4) : z4Sub (z4Add s a) (z4Add s b) = z4Sub a b := by
  fin_cases s <;> fin_cases a <;> fin_cases b <;> decide

private lemma z4Add_one_ne (a : Fin 4) : z4Add a 1 ≠ a := by
  fin_cases a <;> decide

private lemma z4Sub_one_ne (a : Fin 4) : z4Sub a 1 ≠ a := by
  fin_cases a <;> decide

private lemma parity_shift_iff (c δ2 x2 : Fin 4) :
    (x2.val % 2 = (c.val + δ2.val) % 2) ↔ ((z4Sub x2 δ2).val % 2 = c.val % 2) := by
  fin_cases c <;> fin_cases δ2 <;> fin_cases x2 <;> decide

private lemma sum_z4Add_right_one (a target : Fin 4) :
    (∑ x : Fin 4, if z4Add a x == target then (1 : ℕ) else 0) = 1 := by
  rw [Fin.sum_univ_four]
  fin_cases a <;> fin_cases target <;> decide

private lemma sum_z4Sub_right_one (a target : Fin 4) :
    (∑ x : Fin 4, if z4Sub a x == target then (1 : ℕ) else 0) = 1 := by
  rw [Fin.sum_univ_four]
  fin_cases a <;> fin_cases target <;> decide

private lemma sum_z4Sub_left_one (b target : Fin 4) :
    (∑ x : Fin 4, if z4Sub x b == target then (1 : ℕ) else 0) = 1 := by
  rw [Fin.sum_univ_four]
  fin_cases b <;> fin_cases target <;> decide

private lemma sum_eq_one_fin4 (target : Fin 4) :
    (∑ x : Fin 4, if x == target then (1 : ℕ) else 0) = 1 := by
  rw [Fin.sum_univ_four]
  fin_cases target <;> decide

private lemma sum_z4Neg_eq_one (target : Fin 4) :
    (∑ x : Fin 4, if z4Neg x == target then (1 : ℕ) else 0) = 1 := by
  rw [Fin.sum_univ_four]
  fin_cases target <;> decide

private lemma sum_fin4_const_nat (c : ℕ) : (∑ _ : Fin 4, c) = 4 * c := by
  rw [Fin.sum_univ_four]
  omega

private lemma sum_fin4_z4Add_shift (s : Fin 4) (f : Fin 4 → ℕ) :
    (∑ x : Fin 4, f (z4Add s x)) = ∑ x : Fin 4, f x := by
  refine Finset.sum_bij' (fun a _ => z4Add s a) (fun b _ => z4Sub b s)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun a _ => by rw [z4Add_comm s a, z4Add_sub_cancel])
    (fun b _ => by rw [z4Add_comm s (z4Sub b s), z4Sub_add_cancel])
    (fun _ _ => rfl)

private lemma countStates4_shift_invariant (P : (Fin 4 → Fin 4) → Bool)
    (hshift : ∀ (s p1 p2 p3 : Fin 4),
      P (mkState4 s (z4Add s p1) (z4Add s p2) (z4Add s p3)) = P (mkState4 0 p1 p2 p3)) :
    countStates4 P =
      4 * ∑ q1 : Fin 4, ∑ q2 : Fin 4, ∑ q3 : Fin 4,
        if P (mkState4 0 q1 q2 q3) then 1 else 0 := by
  unfold countStates4
  have hinner : ∀ p0 : Fin 4,
      (∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
        if P (mkState4 p0 p1 p2 p3) then 1 else 0) =
      ∑ q1 : Fin 4, ∑ q2 : Fin 4, ∑ q3 : Fin 4,
        if P (mkState4 0 q1 q2 q3) then 1 else 0 := by
    intro p0
    rw [← sum_fin4_z4Add_shift p0]
    refine Finset.sum_congr rfl fun q1 _ => ?_
    rw [← sum_fin4_z4Add_shift p0]
    refine Finset.sum_congr rfl fun q2 _ => ?_
    rw [← sum_fin4_z4Add_shift p0]
    refine Finset.sum_congr rfl fun q3 _ => ?_
    rw [hshift p0 q1 q2 q3]
  have hrew :
      (∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
        if P (mkState4 p0 p1 p2 p3) then 1 else 0) =
      ∑ _ : Fin 4, ∑ q1 : Fin 4, ∑ q2 : Fin 4, ∑ q3 : Fin 4,
        if P (mkState4 0 q1 q2 q3) then 1 else 0 :=
    Finset.sum_congr rfl fun p0 _ => hinner p0
  rw [hrew, sum_fin4_const_nat]

private lemma edgeZ4_shift (s q1 q2 q3 u v : Fin 4) :
    edgeZ4 (mkState4 s (z4Add s q1) (z4Add s q2) (z4Add s q3)) u v =
      edgeZ4 (mkState4 0 q1 q2 q3) u v := by
  have hm : ∀ i : Fin 4,
      mkState4 s (z4Add s q1) (z4Add s q2) (z4Add s q3) i = z4Add s (mkState4 0 q1 q2 q3 i) := by
    intro i
    fin_cases i
    · exact (z4Add_zero s).symm
    · rfl
    · rfl
    · rfl
  unfold edgeZ4
  rw [hm v, hm u, z4Sub_shift]

private lemma fin4_beq_false_of_ne {a b : Fin 4} (h : a ≠ b) : (a == b) = false := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

private lemma fin4_beq_self (a : Fin 4) : (a == a) = true := by
  fin_cases a <;> decide

private lemma c1T1_eval (t : Fin 4) (φ : Fin 4 → Fin 4) :
    c1T1 t φ 0 = φ 0 ∧ c1T1 t φ 1 = z4Add (φ 1) t ∧ c1T1 t φ 2 = φ 2 ∧ c1T1 t φ 3 = φ 3 := by
  unfold c1T1
  exact ⟨ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide)⟩

private lemma c1T2_eval (t : Fin 4) (φ : Fin 4 → Fin 4) :
    c1T2 t φ 0 = φ 0 ∧ c1T2 t φ 1 = φ 1 ∧ c1T2 t φ 2 = φ 2 ∧ c1T2 t φ 3 = z4Add (φ 3) t := by
  unfold c1T2
  exact ⟨ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl⟩

private lemma c2T1_eval (t : Fin 4) (φ : Fin 4 → Fin 4) :
    c2T1 t φ 0 = z4Sub (φ 0) t ∧ c2T1 t φ 1 = φ 1 ∧ c2T1 t φ 2 = φ 2 ∧ c2T1 t φ 3 = φ 3 := by
  unfold c2T1
  exact ⟨ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)⟩

private lemma c2T2_eval (t : Fin 4) (φ : Fin 4 → Fin 4) :
    c2T2 t φ 0 = φ 0 ∧ c2T2 t φ 1 = φ 1 ∧ c2T2 t φ 2 = φ 2 ∧ c2T2 t φ 3 = z4Sub (φ 3) t := by
  unfold c2T2
  exact ⟨ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl⟩

private lemma c2Shared_eval (φ : Fin 4 → Fin 4) :
    c2SharedPlus1 φ 0 = φ 0 ∧ c2SharedPlus1 φ 1 = φ 1 ∧
    c2SharedPlus1 φ 2 = z4Add (φ 2) 1 ∧ c2SharedPlus1 φ 3 = φ 3 := by
  unfold c2SharedPlus1
  exact ⟨ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide)⟩

private lemma count3_bool_and_eq (A B : Fin 4 → Bool) :
    (∑ x : Fin 4, if A x && B x then (1 : ℕ) else 0) =
      ∑ x : Fin 4, (if A x then (if B x then 1 else 0) else 0) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  cases A x <;> cases B x <;> rfl

private lemma sum_if_const_nat {α : Type*} (s : Finset α) (b : Bool) (f : α → ℕ) :
    (∑ x ∈ s, if b then f x else 0) = if b then ∑ x ∈ s, f x else 0 := by
  cases b
  · simp
  · rfl

private lemma compX1_0_mk0 (q1 q2 q3 : Fin 4) :
    compX1 (mkState4 0 q1 q2 q3) 0 = z4Add q1 (z4Sub q3 q2) := by
  unfold compX1 edgeZ4
  rw [mkState4_0, mkState4_1, mkState4_2, mkState4_3, z4Add_zero, z4Sub_zero_right]

private lemma compX2_0_mk0 (q1 q2 q3 : Fin 4) :
    compX2 (mkState4 0 q1 q2 q3) 0 = z4Sub (z4Add q2 q2) q3 := by
  unfold compX2 edgeZ4
  rw [mkState4_0, mkState4_2, mkState4_3]
  fin_cases q2 <;> fin_cases q3 <;> decide

private lemma sum_q1_compX1 (q2 q3 x1 : Fin 4) :
    (∑ q1 : Fin 4, if compX1 (mkState4 0 q1 q2 q3) 0 == x1 then (1 : ℕ) else 0) = 1 := by
  have h : ∀ q1 : Fin 4,
      (compX1 (mkState4 0 q1 q2 q3) 0 == x1) = (z4Add (z4Sub q3 q2) q1 == x1) := by
    intro q1
    rw [compX1_0_mk0, z4Add_comm]
  simp_rw [h]
  exact sum_z4Add_right_one (z4Sub q3 q2) x1

private lemma sum_q2_compX1 (q1 q3 x1 : Fin 4) :
    (∑ q2 : Fin 4, if compX1 (mkState4 0 q1 q2 q3) 0 == x1 then (1 : ℕ) else 0) = 1 := by
  have h : ∀ q2 : Fin 4,
      (compX1 (mkState4 0 q1 q2 q3) 0 == x1) = (z4Sub (z4Add q1 q3) q2 == x1) := by
    intro q2
    rw [compX1_0_mk0]
    have ha : z4Add q1 (z4Sub q3 q2) = z4Sub (z4Add q1 q3) q2 := by
      fin_cases q1 <;> fin_cases q2 <;> fin_cases q3 <;> decide
    rw [ha]
  simp_rw [h]
  exact sum_z4Sub_right_one (z4Add q1 q3) x1

private lemma sum_q3_compX1 (q1 q2 x1 : Fin 4) :
    (∑ q3 : Fin 4, if compX1 (mkState4 0 q1 q2 q3) 0 == x1 then (1 : ℕ) else 0) = 1 := by
  have h : ∀ q3 : Fin 4,
      (compX1 (mkState4 0 q1 q2 q3) 0 == x1) = (z4Add (z4Sub q1 q2) q3 == x1) := by
    intro q3
    rw [compX1_0_mk0]
    have ha : z4Add q1 (z4Sub q3 q2) = z4Add (z4Sub q1 q2) q3 := by
      fin_cases q1 <;> fin_cases q2 <;> fin_cases q3 <;> decide
    rw [ha]
  simp_rw [h]
  exact sum_z4Add_right_one (z4Sub q1 q2) x1

private lemma sum_q3_compX2 (q1 q2 x2 : Fin 4) :
    (∑ q3 : Fin 4, if compX2 (mkState4 0 q1 q2 q3) 0 == x2 then (1 : ℕ) else 0) = 1 := by
  have h : ∀ q3 : Fin 4,
      (compX2 (mkState4 0 q1 q2 q3) 0 == x2) = (z4Sub (z4Add q2 q2) q3 == x2) := by
    intro q3
    rw [compX2_0_mk0]
  simp_rw [h]
  exact sum_z4Sub_right_one (z4Add q2 q2) x2

private lemma sum_q2_twoMul_sub (q3 x2 : Fin 4) :
    (∑ q2 : Fin 4, if z4Sub (z4Add q2 q2) q3 == x2 then (1 : ℕ) else 0) =
      if x2.val % 2 = q3.val % 2 then 2 else 0 := by
  rw [Fin.sum_univ_four]
  fin_cases q3 <;> fin_cases x2 <;> decide

private lemma sum_q2_twoMul_sub_neg (q3 x2 : Fin 4) :
    (∑ q2 : Fin 4, if z4Sub (z4Add q2 q2) (z4Neg q3) == x2 then (1 : ℕ) else 0) =
      if x2.val % 2 = q3.val % 2 then 2 else 0 := by
  rw [Fin.sum_univ_four]
  fin_cases q3 <;> fin_cases x2 <;> decide

private lemma count3_joint_x1_x2 (x1 x2 : Fin 4) :
    (∑ q1 : Fin 4, ∑ q2 : Fin 4, ∑ q3 : Fin 4,
      if compX1 (mkState4 0 q1 q2 q3) 0 == x1 && compX2 (mkState4 0 q1 q2 q3) 0 == x2
      then (1 : ℕ) else 0) = 4 := by
  rw [Finset.sum_comm]
  have houter : ∀ q2 : Fin 4,
      (∑ q1 : Fin 4, ∑ q3 : Fin 4,
        if compX1 (mkState4 0 q1 q2 q3) 0 == x1 && compX2 (mkState4 0 q1 q2 q3) 0 == x2
        then (1 : ℕ) else 0) = 1 := by
    intro q2
    rw [Finset.sum_comm]
    have hstep : ∀ q3 : Fin 4,
        (∑ q1 : Fin 4,
          if compX1 (mkState4 0 q1 q2 q3) 0 == x1 && compX2 (mkState4 0 q1 q2 q3) 0 == x2
          then (1 : ℕ) else 0) =
        if z4Sub (z4Add q2 q2) q3 == x2 then 1 else 0 := by
      intro q3
      have hrw : ∀ q1 : Fin 4,
          (if compX1 (mkState4 0 q1 q2 q3) 0 == x1 && compX2 (mkState4 0 q1 q2 q3) 0 == x2
           then (1 : ℕ) else 0) =
          if z4Sub (z4Add q2 q2) q3 == x2 then
            (if compX1 (mkState4 0 q1 q2 q3) 0 == x1 then 1 else 0)
          else 0 := by
        intro q1
        rw [compX2_0_mk0]
        cases (compX1 (mkState4 0 q1 q2 q3) 0 == x1) <;>
          cases (z4Sub (z4Add q2 q2) q3 == x2) <;> rfl
      simp_rw [hrw]
      rw [sum_if_const_nat, sum_q1_compX1]
    simp_rw [hstep]
    exact sum_z4Sub_right_one (z4Add q2 q2) x2
  simp_rw [houter]
  rw [sum_fin4_const_nat, mul_one]

private lemma count3_edge_x1 (u v : Fin 4) (huv : u ≠ v) (c x1 : Fin 4) :
    (∑ q1 : Fin 4, ∑ q2 : Fin 4, ∑ q3 : Fin 4,
      if edgeZ4 (mkState4 0 q1 q2 q3) u v == c && compX1 (mkState4 0 q1 q2 q3) 0 == x1
      then (1 : ℕ) else 0) = 4 := by
  have hfree_q3 : ∀ (e : Fin 4 → Fin 4 → Fin 4),
      (∀ q1 q2 q3, edgeZ4 (mkState4 0 q1 q2 q3) u v = e q1 q2) →
      (∑ q1 : Fin 4, ∑ q2 : Fin 4, if e q1 q2 == c then (1 : ℕ) else 0) = 4 →
      (∑ q1 : Fin 4, ∑ q2 : Fin 4, ∑ q3 : Fin 4,
        if edgeZ4 (mkState4 0 q1 q2 q3) u v == c && compX1 (mkState4 0 q1 q2 q3) 0 == x1
        then (1 : ℕ) else 0) = 4 := by
    intro e he hsum
    have hstep : ∀ q1 q2 : Fin 4,
        (∑ q3 : Fin 4,
          if edgeZ4 (mkState4 0 q1 q2 q3) u v == c && compX1 (mkState4 0 q1 q2 q3) 0 == x1
          then (1 : ℕ) else 0) = if e q1 q2 == c then 1 else 0 := by
      intro q1 q2
      simp_rw [he q1 q2]
      rw [count3_bool_and_eq, sum_if_const_nat, sum_q3_compX1]
    simp_rw [hstep]
    exact hsum
  have hfree_q2 : ∀ (e : Fin 4 → Fin 4 → Fin 4),
      (∀ q1 q2 q3, edgeZ4 (mkState4 0 q1 q2 q3) u v = e q1 q3) →
      (∑ q1 : Fin 4, ∑ q3 : Fin 4, if e q1 q3 == c then (1 : ℕ) else 0) = 4 →
      (∑ q1 : Fin 4, ∑ q2 : Fin 4, ∑ q3 : Fin 4,
        if edgeZ4 (mkState4 0 q1 q2 q3) u v == c && compX1 (mkState4 0 q1 q2 q3) 0 == x1
        then (1 : ℕ) else 0) = 4 := by
    intro e he hsum
    have hstep : ∀ q1 : Fin 4,
        (∑ q2 : Fin 4, ∑ q3 : Fin 4,
          if edgeZ4 (mkState4 0 q1 q2 q3) u v == c && compX1 (mkState4 0 q1 q2 q3) 0 == x1
          then (1 : ℕ) else 0) =
        ∑ q3 : Fin 4, if e q1 q3 == c then 1 else 0 := by
      intro q1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q3 _ => ?_
      have hinner : ∀ q2 : Fin 4,
          (if edgeZ4 (mkState4 0 q1 q2 q3) u v == c && compX1 (mkState4 0 q1 q2 q3) 0 == x1
           then (1 : ℕ) else 0) =
          if e q1 q3 == c then (if compX1 (mkState4 0 q1 q2 q3) 0 == x1 then 1 else 0) else 0 := by
        intro q2
        rw [he q1 q2 q3]
        cases (e q1 q3 == c) <;> cases (compX1 (mkState4 0 q1 q2 q3) 0 == x1) <;> rfl
      simp_rw [hinner]
      rw [sum_if_const_nat, sum_q2_compX1]
    simp_rw [hstep]
    exact hsum
  have hfree_q1 : ∀ (e : Fin 4 → Fin 4 → Fin 4),
      (∀ q1 q2 q3, edgeZ4 (mkState4 0 q1 q2 q3) u v = e q2 q3) →
      (∑ q2 : Fin 4, ∑ q3 : Fin 4, if e q2 q3 == c then (1 : ℕ) else 0) = 4 →
      (∑ q1 : Fin 4, ∑ q2 : Fin 4, ∑ q3 : Fin 4,
        if edgeZ4 (mkState4 0 q1 q2 q3) u v == c && compX1 (mkState4 0 q1 q2 q3) 0 == x1
        then (1 : ℕ) else 0) = 4 := by
    intro e he hsum
    rw [Finset.sum_comm]
    have hstep : ∀ q2 : Fin 4,
        (∑ q1 : Fin 4, ∑ q3 : Fin 4,
          if edgeZ4 (mkState4 0 q1 q2 q3) u v == c && compX1 (mkState4 0 q1 q2 q3) 0 == x1
          then (1 : ℕ) else 0) =
        ∑ q3 : Fin 4, if e q2 q3 == c then 1 else 0 := by
      intro q2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q3 _ => ?_
      have hinner : ∀ q1 : Fin 4,
          (if edgeZ4 (mkState4 0 q1 q2 q3) u v == c && compX1 (mkState4 0 q1 q2 q3) 0 == x1
           then (1 : ℕ) else 0) =
          if e q2 q3 == c then (if compX1 (mkState4 0 q1 q2 q3) 0 == x1 then 1 else 0) else 0 := by
        intro q1
        rw [he q1 q2 q3]
        cases (e q2 q3 == c) <;> cases (compX1 (mkState4 0 q1 q2 q3) 0 == x1) <;> rfl
      simp_rw [hinner]
      rw [sum_if_const_nat, sum_q1_compX1]
    simp_rw [hstep]
    exact hsum
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact hfree_q3 (fun q1 _ => q1) (fun q1 _ _ => z4Sub_zero_right q1)
      (by simp_rw [sum_fin4_const_nat]; rw [← Finset.mul_sum, sum_eq_one_fin4, mul_one])
  · exact hfree_q3 (fun _ q2 => q2) (fun _ q2 _ => z4Sub_zero_right q2)
      (by simp_rw [sum_eq_one_fin4]; rw [sum_fin4_const_nat, mul_one])
  · exact hfree_q1 (fun _ q3 => q3) (fun _ _ q3 => z4Sub_zero_right q3)
      (by simp_rw [sum_eq_one_fin4]; rw [sum_fin4_const_nat, mul_one])
  · exact hfree_q3 (fun q1 _ => z4Neg q1) (fun q1 _ _ => z4Sub_zero_left q1)
      (by simp_rw [sum_fin4_const_nat]; rw [← Finset.mul_sum, sum_z4Neg_eq_one, mul_one])
  · exact absurd rfl huv
  · exact hfree_q3 (fun q1 q2 => z4Sub q2 q1) (fun _ _ _ => rfl)
      (by simp_rw [sum_z4Sub_left_one]; rw [sum_fin4_const_nat, mul_one])
  · exact hfree_q2 (fun q1 q3 => z4Sub q3 q1) (fun _ _ _ => rfl)
      (by simp_rw [sum_z4Sub_left_one]; rw [sum_fin4_const_nat, mul_one])
  · exact hfree_q3 (fun _ q2 => z4Neg q2) (fun _ q2 _ => z4Sub_zero_left q2)
      (by simp_rw [sum_z4Neg_eq_one]; rw [sum_fin4_const_nat, mul_one])
  · exact hfree_q3 (fun q1 q2 => z4Sub q1 q2) (fun _ _ _ => rfl)
      (by simp_rw [sum_z4Sub_right_one]; rw [sum_fin4_const_nat, mul_one])
  · exact absurd rfl huv
  · exact hfree_q1 (fun q2 q3 => z4Sub q3 q2) (fun _ _ _ => rfl)
      (by simp_rw [sum_z4Sub_left_one]; rw [sum_fin4_const_nat, mul_one])
  · exact hfree_q1 (fun _ q3 => z4Neg q3) (fun _ _ q3 => z4Sub_zero_left q3)
      (by simp_rw [sum_z4Neg_eq_one]; rw [sum_fin4_const_nat, mul_one])
  · exact hfree_q2 (fun q1 q3 => z4Sub q1 q3) (fun _ _ _ => rfl)
      (by simp_rw [sum_z4Sub_right_one]; rw [sum_fin4_const_nat, mul_one])
  · exact hfree_q1 (fun q2 q3 => z4Sub q2 q3) (fun _ _ _ => rfl)
      (by simp_rw [sum_z4Sub_right_one]; rw [sum_fin4_const_nat, mul_one])
  · exact absurd rfl huv

private lemma count3_edge_x2 (u v : Fin 4) (huv : u ≠ v) (c x2 : Fin 4) :
    (∑ q1 : Fin 4, ∑ q2 : Fin 4, ∑ q3 : Fin 4,
      if edgeZ4 (mkState4 0 q1 q2 q3) u v == c && compX2 (mkState4 0 q1 q2 q3) 0 == x2
      then (1 : ℕ) else 0) =
    if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then
      (if x2.val % 2 = c.val % 2 then 8 else 0)
    else 4 := by
  have hfree_q3 : ∀ (a b : Fin 4) (e : Fin 4 → Fin 4 → Fin 4),
      (∀ q1 q2 q3, edgeZ4 (mkState4 0 q1 q2 q3) a b = e q1 q2) →
      (∑ q1 : Fin 4, ∑ q2 : Fin 4, if e q1 q2 == c then (1 : ℕ) else 0) = 4 →
      (∑ q1 : Fin 4, ∑ q2 : Fin 4, ∑ q3 : Fin 4,
        if edgeZ4 (mkState4 0 q1 q2 q3) a b == c && compX2 (mkState4 0 q1 q2 q3) 0 == x2
        then (1 : ℕ) else 0) = 4 := by
    intro a b e he hsum
    have hstep : ∀ q1 q2 : Fin 4,
        (∑ q3 : Fin 4,
          if edgeZ4 (mkState4 0 q1 q2 q3) a b == c && compX2 (mkState4 0 q1 q2 q3) 0 == x2
          then (1 : ℕ) else 0) = if e q1 q2 == c then 1 else 0 := by
      intro q1 q2
      simp_rw [he q1 q2]
      rw [count3_bool_and_eq, sum_if_const_nat, sum_q3_compX2]
    simp_rw [hstep]
    exact hsum
  have hedge_13 : ∀ (a b : Fin 4) (e : Fin 4 → Fin 4 → Fin 4),
      (∀ q1 q2 q3, edgeZ4 (mkState4 0 q1 q2 q3) a b = e q1 q3) →
      (∀ q3, (∑ q1 : Fin 4, if e q1 q3 == c then (1 : ℕ) else 0) = 1) →
      (∑ q1 : Fin 4, ∑ q2 : Fin 4, ∑ q3 : Fin 4,
        if edgeZ4 (mkState4 0 q1 q2 q3) a b == c && compX2 (mkState4 0 q1 q2 q3) 0 == x2
        then (1 : ℕ) else 0) = 4 := by
    intro a b e he hq1
    rw [Finset.sum_comm]
    have houter : ∀ q2 : Fin 4,
        (∑ q1 : Fin 4, ∑ q3 : Fin 4,
          if edgeZ4 (mkState4 0 q1 q2 q3) a b == c && compX2 (mkState4 0 q1 q2 q3) 0 == x2
          then (1 : ℕ) else 0) = 1 := by
      intro q2
      rw [Finset.sum_comm]
      have hstep : ∀ q3 : Fin 4,
          (∑ q1 : Fin 4,
            if edgeZ4 (mkState4 0 q1 q2 q3) a b == c && compX2 (mkState4 0 q1 q2 q3) 0 == x2
            then (1 : ℕ) else 0) = if z4Sub (z4Add q2 q2) q3 == x2 then 1 else 0 := by
        intro q3
        have hrw : ∀ q1 : Fin 4,
            (if edgeZ4 (mkState4 0 q1 q2 q3) a b == c && compX2 (mkState4 0 q1 q2 q3) 0 == x2
             then (1 : ℕ) else 0) =
            if z4Sub (z4Add q2 q2) q3 == x2 then (if e q1 q3 == c then 1 else 0) else 0 := by
          intro q1
          rw [he q1 q2 q3, compX2_0_mk0]
          cases (e q1 q3 == c) <;> cases (z4Sub (z4Add q2 q2) q3 == x2) <;> rfl
        simp_rw [hrw]
        rw [sum_if_const_nat, hq1 q3]
      simp_rw [hstep]
      exact sum_z4Sub_right_one (z4Add q2 q2) x2
    simp_rw [houter]
    rw [sum_fin4_const_nat, mul_one]
  have h23_sum : ∀ (sgn : Bool),
      (∑ q2 : Fin 4, ∑ q3 : Fin 4,
        if (if sgn then z4Sub q3 q2 else z4Sub q2 q3) == c && z4Sub (z4Add q2 q2) q3 == x2
        then (1 : ℕ) else 0) = 1 := by
    intro sgn
    simp_rw [Fin.sum_univ_four]
    cases sgn <;> fin_cases c <;> fin_cases x2 <;> decide
  revert huv
  revert u v
  refine fin4_elim ?_ ?_ ?_ ?_ <;> refine fin4_elim ?_ ?_ ?_ ?_ <;> intro huv
  · exact absurd rfl huv
  · rw [ite_eq_right (by decide : ¬ (((0 : Fin 4) = 0 ∧ (1 : Fin 4) = 3) ∨ ((0 : Fin 4) = 3 ∧ (1 : Fin 4) = 0)))]
    exact hfree_q3 0 1 (fun q1 _ => q1) (fun q1 _ _ => z4Sub_zero_right q1)
      (by simp_rw [sum_fin4_const_nat]; rw [← Finset.mul_sum, sum_eq_one_fin4, mul_one])
  · rw [ite_eq_right (by decide : ¬ (((0 : Fin 4) = 0 ∧ (2 : Fin 4) = 3) ∨ ((0 : Fin 4) = 3 ∧ (2 : Fin 4) = 0)))]
    exact hfree_q3 0 2 (fun _ q2 => q2) (fun _ q2 _ => z4Sub_zero_right q2)
      (by simp_rw [sum_eq_one_fin4]; rw [sum_fin4_const_nat, mul_one])
  · rw [ite_eq_left (Or.inl ⟨rfl, rfl⟩ : ((0 : Fin 4) = 0 ∧ (3 : Fin 4) = 3) ∨ ((0 : Fin 4) = 3 ∧ (3 : Fin 4) = 0))]
    have hq03 : ∀ q1 q2 q3 : Fin 4,
        (edgeZ4 (mkState4 0 q1 q2 q3) 0 3 == c && compX2 (mkState4 0 q1 q2 q3) 0 == x2) =
        (q3 == c && z4Sub (z4Add q2 q2) q3 == x2) := by
      intro q1 q2 q3
      rw [compX2_0_mk0]
      have he : edgeZ4 (mkState4 0 q1 q2 q3) 0 3 = q3 := z4Sub_zero_right q3
      rw [he]
    simp_rw [hq03]
    rw [sum_fin4_const_nat]
    have hq3_pick : ∀ q2 : Fin 4,
        (∑ q3 : Fin 4, if q3 == c && z4Sub (z4Add q2 q2) q3 == x2 then (1 : ℕ) else 0) =
          if z4Sub (z4Add q2 q2) c == x2 then 1 else 0 := by
      intro q2
      rw [Finset.sum_eq_single c]
      · rw [fin4_beq_self c, Bool.true_and]
      · intro q3 _ hne
        rw [fin4_beq_false_of_ne hne]
        rfl
      · intro hc
        exact absurd (Finset.mem_univ c) hc
    simp_rw [hq3_pick]
    rw [sum_q2_twoMul_sub]
    split_ifs <;> omega
  · rw [ite_eq_right (by decide : ¬ (((1 : Fin 4) = 0 ∧ (0 : Fin 4) = 3) ∨ ((1 : Fin 4) = 3 ∧ (0 : Fin 4) = 0)))]
    exact hfree_q3 1 0 (fun q1 _ => z4Neg q1) (fun q1 _ _ => z4Sub_zero_left q1)
      (by simp_rw [sum_fin4_const_nat]; rw [← Finset.mul_sum, sum_z4Neg_eq_one, mul_one])
  · exact absurd rfl huv
  · rw [ite_eq_right (by decide : ¬ (((1 : Fin 4) = 0 ∧ (2 : Fin 4) = 3) ∨ ((1 : Fin 4) = 3 ∧ (2 : Fin 4) = 0)))]
    exact hfree_q3 1 2 (fun q1 q2 => z4Sub q2 q1) (fun _ _ _ => rfl)
      (by simp_rw [sum_z4Sub_left_one]; rw [sum_fin4_const_nat, mul_one])
  · rw [ite_eq_right (by decide : ¬ (((1 : Fin 4) = 0 ∧ (3 : Fin 4) = 3) ∨ ((1 : Fin 4) = 3 ∧ (3 : Fin 4) = 0)))]
    exact hedge_13 1 3 (fun q1 q3 => z4Sub q3 q1) (fun _ _ _ => rfl) (fun q3 => sum_z4Sub_right_one q3 c)
  · rw [ite_eq_right (by decide : ¬ (((2 : Fin 4) = 0 ∧ (0 : Fin 4) = 3) ∨ ((2 : Fin 4) = 3 ∧ (0 : Fin 4) = 0)))]
    exact hfree_q3 2 0 (fun _ q2 => z4Neg q2) (fun _ q2 _ => z4Sub_zero_left q2)
      (by simp_rw [sum_z4Neg_eq_one]; rw [sum_fin4_const_nat, mul_one])
  · rw [ite_eq_right (by decide : ¬ (((2 : Fin 4) = 0 ∧ (1 : Fin 4) = 3) ∨ ((2 : Fin 4) = 3 ∧ (1 : Fin 4) = 0)))]
    exact hfree_q3 2 1 (fun q1 q2 => z4Sub q1 q2) (fun _ _ _ => rfl)
      (by simp_rw [sum_z4Sub_right_one]; rw [sum_fin4_const_nat, mul_one])
  · exact absurd rfl huv
  · rw [ite_eq_right (by decide : ¬ (((2 : Fin 4) = 0 ∧ (3 : Fin 4) = 3) ∨ ((2 : Fin 4) = 3 ∧ (3 : Fin 4) = 0)))]
    have h23_t :
        (∑ q2 : Fin 4, ∑ q3 : Fin 4,
          if (z4Sub q3 q2 == c && z4Sub (z4Add q2 q2) q3 == x2) = true then (1 : ℕ) else 0) = 1 := by
      fin_cases c <;> fin_cases x2 <;> decide
    have hrw : ∀ q1 q2 q3 : Fin 4,
        (edgeZ4 (mkState4 0 q1 q2 q3) 2 3 == c && compX2 (mkState4 0 q1 q2 q3) 0 == x2) =
        (z4Sub q3 q2 == c && z4Sub (z4Add q2 q2) q3 == x2) := by
      intro q1 q2 q3
      rw [compX2_0_mk0]
      rfl
    simp_rw [hrw]
    rw [sum_fin4_const_nat, h23_t, mul_one]
  · rw [ite_eq_left (Or.inr ⟨rfl, rfl⟩ : ((3 : Fin 4) = 0 ∧ (0 : Fin 4) = 3) ∨ ((3 : Fin 4) = 3 ∧ (0 : Fin 4) = 0))]
    have hq30 : ∀ q1 q2 q3 : Fin 4,
        (edgeZ4 (mkState4 0 q1 q2 q3) 3 0 == c && compX2 (mkState4 0 q1 q2 q3) 0 == x2) =
        (z4Neg q3 == c && z4Sub (z4Add q2 q2) q3 == x2) := by
      intro q1 q2 q3
      rw [compX2_0_mk0]
      have he : edgeZ4 (mkState4 0 q1 q2 q3) 3 0 = z4Neg q3 := z4Sub_zero_left q3
      rw [he]
    simp_rw [hq30]
    rw [sum_fin4_const_nat]
    have hq3_pick : ∀ q2 : Fin 4,
        (∑ q3 : Fin 4, if z4Neg q3 == c && z4Sub (z4Add q2 q2) q3 == x2 then (1 : ℕ) else 0) =
          if z4Sub (z4Add q2 q2) (z4Neg c) == x2 then 1 else 0 := by
      intro q2
      rw [Finset.sum_eq_single (z4Neg c)]
      · have hnn : z4Neg (z4Neg c) = c := by fin_cases c <;> decide
        rw [hnn, fin4_beq_self c, Bool.true_and]
      · intro q3 _ hne
        have hneq : z4Neg q3 ≠ c := by
          intro heq
          apply hne
          have harg := congrArg z4Neg heq
          have hnn : z4Neg (z4Neg q3) = q3 := by fin_cases q3 <;> decide
          rw [hnn] at harg
          exact harg
        rw [fin4_beq_false_of_ne hneq]
        rfl
      · intro hc
        exact absurd (Finset.mem_univ (z4Neg c)) hc
    simp_rw [hq3_pick]
    rw [sum_q2_twoMul_sub_neg]
    split_ifs <;> omega
  · rw [ite_eq_right (by decide : ¬ (((3 : Fin 4) = 0 ∧ (1 : Fin 4) = 3) ∨ ((3 : Fin 4) = 3 ∧ (1 : Fin 4) = 0)))]
    exact hedge_13 3 1 (fun q1 q3 => z4Sub q1 q3) (fun _ _ _ => rfl) (fun q3 => sum_z4Sub_left_one q3 c)
  · rw [ite_eq_right (by decide : ¬ (((3 : Fin 4) = 0 ∧ (2 : Fin 4) = 3) ∨ ((3 : Fin 4) = 3 ∧ (2 : Fin 4) = 0)))]
    have hrw : ∀ q1 q2 q3 : Fin 4,
        (edgeZ4 (mkState4 0 q1 q2 q3) 3 2 == c && compX2 (mkState4 0 q1 q2 q3) 0 == x2) =
        ((if false then z4Sub q3 q2 else z4Sub q2 q3) == c && z4Sub (z4Add q2 q2) q3 == x2) := by
      intro q1 q2 q3
      rw [compX2_0_mk0]
      rfl
    simp_rw [hrw]
    rw [sum_fin4_const_nat, h23_sum false, mul_one]
  · exact absurd rfl huv

/-- **Theorem 20-F (`comp_fiber_and_interventions`)**:
Complete B2 composite fiber census and counterfactual intervention laws over `Fin 4 → Fin 4`:
1. Total state count is `256` (with canonical bijection `mkState4`), and every joint pair
   `(x1, x2)` has exact fiber size `16` for all `δ1, δ2 : Fin 4`;
2. Fixing any directed edge `u → v` (`u ≠ v`) to any value `c` leaves exactly `16` preimages
   for every `x1`;
3. For `x2`, fixing edge `0 → 3` or `3 → 0` yields `32` preimages when
   `x2 % 2 = (c + δ2) % 2` and `0` otherwise, while fixing any other edge yields `16`;
4. Interventions `c1T1`, `c1T2`, `c2T1`, `c2T2` shift the targeted operand and sum by `+t`
   while leaving the untargeted operand invariant; compensating `T1(1) T2(-1)` changes both
   operands while keeping the composite sum invariant; `c2SharedPlus1` (`π2 + 1`) leaves
   edge `0 → 3` unchanged while shifting `x2` by `+2 (mod 4)`;
5. Any option-map bijection `opt : FinPerm 4` is uniquely inverted by `opt.invFun`, and a
   cyclic left shift `L ↦ opt (L + 1)` shifts the winning option letter by `-1 (mod 4)`
   while keeping the numerical residue invariant. -/
theorem comp_fiber_and_interventions :
    (countStates4 (fun _ => true) = 256 ∧ ∀ φ : Fin 4 → Fin 4, mkState4 (φ 0) (φ 1) (φ 2) (φ 3) = φ) ∧
    (∀ δ1 δ2 x1 x2 : Fin 4,
      countStates4 (fun φ => compX1 φ δ1 == x1 && compX2 φ δ2 == x2) = 16) ∧
    (∀ u v : Fin 4, u ≠ v → ∀ c δ1 x1 : Fin 4,
      countStates4 (fun φ => edgeZ4 φ u v == c && compX1 φ δ1 == x1) = 16) ∧
    (∀ u v : Fin 4, u ≠ v → ∀ c δ2 x2 : Fin 4,
      countStates4 (fun φ => edgeZ4 φ u v == c && compX2 φ δ2 == x2) =
        if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then
          (if x2.val % 2 = (c.val + δ2.val) % 2 then 32 else 0)
        else 16) ∧
    (∀ (φ : Fin 4 → Fin 4) (t δ1 δ2 : Fin 4),
      (edgeZ4 (c1T1 t φ) 0 1 = z4Add (edgeZ4 φ 0 1) t ∧
        edgeZ4 (c1T1 t φ) 2 3 = edgeZ4 φ 2 3 ∧
        compX1 (c1T1 t φ) δ1 = z4Add (compX1 φ δ1) t) ∧
      (edgeZ4 (c1T2 t φ) 0 1 = edgeZ4 φ 0 1 ∧
        edgeZ4 (c1T2 t φ) 2 3 = z4Add (edgeZ4 φ 2 3) t ∧
        compX1 (c1T2 t φ) δ1 = z4Add (compX1 φ δ1) t) ∧
      (let φ1 := c1T1 1 (c1T2 (z4Neg 1) φ);
        edgeZ4 φ1 0 1 = z4Add (edgeZ4 φ 0 1) 1 ∧ edgeZ4 φ1 0 1 ≠ edgeZ4 φ 0 1 ∧
        edgeZ4 φ1 2 3 = z4Sub (edgeZ4 φ 2 3) 1 ∧ edgeZ4 φ1 2 3 ≠ edgeZ4 φ 2 3 ∧
        compX1 φ1 δ1 = compX1 φ δ1) ∧
      (edgeZ4 (c2T1 t φ) 0 2 = z4Add (edgeZ4 φ 0 2) t ∧
        edgeZ4 (c2T1 t φ) 3 2 = edgeZ4 φ 3 2 ∧
        compX2 (c2T1 t φ) δ2 = z4Add (compX2 φ δ2) t) ∧
      (edgeZ4 (c2T2 t φ) 0 2 = edgeZ4 φ 0 2 ∧
        edgeZ4 (c2T2 t φ) 3 2 = z4Add (edgeZ4 φ 3 2) t ∧
        compX2 (c2T2 t φ) δ2 = z4Add (compX2 φ δ2) t) ∧
      (let φ2 := c2T1 1 (c2T2 (z4Neg 1) φ);
        edgeZ4 φ2 0 2 = z4Add (edgeZ4 φ 0 2) 1 ∧ edgeZ4 φ2 0 2 ≠ edgeZ4 φ 0 2 ∧
        edgeZ4 φ2 3 2 = z4Sub (edgeZ4 φ 3 2) 1 ∧ edgeZ4 φ2 3 2 ≠ edgeZ4 φ 3 2 ∧
        compX2 φ2 δ2 = compX2 φ δ2) ∧
      (edgeZ4 (c2SharedPlus1 φ) 0 2 = z4Add (edgeZ4 φ 0 2) 1 ∧
        edgeZ4 (c2SharedPlus1 φ) 3 2 = z4Add (edgeZ4 φ 3 2) 1 ∧
        edgeZ4 (c2SharedPlus1 φ) 0 3 = edgeZ4 φ 0 3 ∧
        compX2 (c2SharedPlus1 φ) δ2 = z4Add (compX2 φ δ2) 2)) ∧
    (∀ (opt : FinPerm 4) (r : Fin 4),
      opt.toFun (opt.invFun r) = r ∧
      (∀ L : Fin 4, opt.toFun L = r ↔ L = opt.invFun r) ∧
      opt.toFun (z4Add (z4Sub (opt.invFun r) 1) 1) = r ∧
      z4Sub (opt.invFun r) 1 ≠ opt.invFun r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, mkState4_eta⟩
    unfold countStates4
    simp_rw [sum_fin4_const_nat]
    rfl
  · intro δ1 δ2 x1 x2
    have hrew : ∀ φ : Fin 4 → Fin 4,
        (compX1 φ δ1 == x1 && compX2 φ δ2 == x2) =
        (compX1 φ 0 == z4Sub x1 δ1 && compX2 φ 0 == z4Sub x2 δ2) := by
      intro φ
      unfold compX1 compX2
      rw [z4Add_zero, z4Add_zero,
        z4Add_eq_iff (z4Add (edgeZ4 φ 0 1) (edgeZ4 φ 2 3)) δ1 x1,
        z4Add_eq_iff (z4Add (edgeZ4 φ 0 2) (edgeZ4 φ 3 2)) δ2 x2]
    have hcnt : countStates4 (fun φ => compX1 φ δ1 == x1 && compX2 φ δ2 == x2) =
        countStates4 (fun φ => compX1 φ 0 == z4Sub x1 δ1 && compX2 φ 0 == z4Sub x2 δ2) := by
      unfold countStates4
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          congrArg (fun b : Bool => if b = true then (1 : ℕ) else 0) (hrew _)
    rw [hcnt, countStates4_shift_invariant]
    · rw [count3_joint_x1_x2]
    · intro s q1 q2 q3
      unfold compX1 compX2
      rw [edgeZ4_shift, edgeZ4_shift, edgeZ4_shift, edgeZ4_shift]
  · intro u v huv c δ1 x1
    have hrew : ∀ φ : Fin 4 → Fin 4,
        (edgeZ4 φ u v == c && compX1 φ δ1 == x1) =
        (edgeZ4 φ u v == c && compX1 φ 0 == z4Sub x1 δ1) := by
      intro φ
      unfold compX1
      rw [z4Add_zero, z4Add_eq_iff]
    have hcnt : countStates4 (fun φ => edgeZ4 φ u v == c && compX1 φ δ1 == x1) =
        countStates4 (fun φ => edgeZ4 φ u v == c && compX1 φ 0 == z4Sub x1 δ1) := by
      unfold countStates4
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          congrArg (fun b : Bool => if b = true then (1 : ℕ) else 0) (hrew _)
    rw [hcnt, countStates4_shift_invariant]
    · rw [count3_edge_x1 u v huv c (z4Sub x1 δ1)]
    · intro s q1 q2 q3
      unfold compX1
      rw [edgeZ4_shift, edgeZ4_shift, edgeZ4_shift]
  · intro u v huv c δ2 x2
    have hrew : ∀ φ : Fin 4 → Fin 4,
        (edgeZ4 φ u v == c && compX2 φ δ2 == x2) =
        (edgeZ4 φ u v == c && compX2 φ 0 == z4Sub x2 δ2) := by
      intro φ
      unfold compX2
      rw [z4Add_zero, z4Add_eq_iff]
    have hcnt : countStates4 (fun φ => edgeZ4 φ u v == c && compX2 φ δ2 == x2) =
        countStates4 (fun φ => edgeZ4 φ u v == c && compX2 φ 0 == z4Sub x2 δ2) := by
      unfold countStates4
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          congrArg (fun b : Bool => if b = true then (1 : ℕ) else 0) (hrew _)
    rw [hcnt, countStates4_shift_invariant]
    · rw [count3_edge_x2 u v huv c (z4Sub x2 δ2)]
      by_cases h03 : (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)
      · rw [ite_eq_left h03, ite_eq_left h03]
        by_cases hp : x2.val % 2 = (c.val + δ2.val) % 2
        · have hp' : (z4Sub x2 δ2).val % 2 = c.val % 2 := (parity_shift_iff c δ2 x2).mp hp
          rw [ite_eq_left hp', ite_eq_left hp]
        · have hp' : ¬ ((z4Sub x2 δ2).val % 2 = c.val % 2) :=
            mt (parity_shift_iff c δ2 x2).mpr hp
          rw [ite_eq_right hp', ite_eq_right hp]
      · rw [ite_eq_right h03, ite_eq_right h03]
    · intro s q1 q2 q3
      unfold compX2
      rw [edgeZ4_shift, edgeZ4_shift, edgeZ4_shift]
  · intro φ t δ1 δ2
    have hsub_add_l : ∀ a b c : Fin 4, z4Sub (z4Add a c) b = z4Add (z4Sub a b) c := by
      intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    have hsub_sub_r : ∀ a b c : Fin 4, z4Sub a (z4Sub b c) = z4Add (z4Sub a b) c := by
      intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    have hc1T1 : edgeZ4 (c1T1 t φ) 0 1 = z4Add (edgeZ4 φ 0 1) t ∧
        edgeZ4 (c1T1 t φ) 2 3 = edgeZ4 φ 2 3 ∧
        compX1 (c1T1 t φ) δ1 = z4Add (compX1 φ δ1) t := by
      have ev := c1T1_eval t φ
      have he1 : edgeZ4 (c1T1 t φ) 0 1 = z4Add (edgeZ4 φ 0 1) t := by
        unfold edgeZ4; rw [ev.1, ev.2.1]; exact hsub_add_l (φ 1) (φ 0) t
      have he2 : edgeZ4 (c1T1 t φ) 2 3 = edgeZ4 φ 2 3 := by
        unfold edgeZ4; rw [ev.2.2.1, ev.2.2.2]
      refine ⟨he1, he2, ?_⟩
      unfold compX1
      rw [he1, he2, z4Add_right_comm (edgeZ4 φ 0 1) t (edgeZ4 φ 2 3),
        z4Add_right_comm (z4Add (edgeZ4 φ 0 1) (edgeZ4 φ 2 3)) t δ1]
    have hc1T2 : edgeZ4 (c1T2 t φ) 0 1 = edgeZ4 φ 0 1 ∧
        edgeZ4 (c1T2 t φ) 2 3 = z4Add (edgeZ4 φ 2 3) t ∧
        compX1 (c1T2 t φ) δ1 = z4Add (compX1 φ δ1) t := by
      have ev := c1T2_eval t φ
      have he1 : edgeZ4 (c1T2 t φ) 0 1 = edgeZ4 φ 0 1 := by
        unfold edgeZ4; rw [ev.1, ev.2.1]
      have he2 : edgeZ4 (c1T2 t φ) 2 3 = z4Add (edgeZ4 φ 2 3) t := by
        unfold edgeZ4; rw [ev.2.2.1, ev.2.2.2]; exact hsub_add_l (φ 3) (φ 2) t
      refine ⟨he1, he2, ?_⟩
      unfold compX1
      rw [he1, he2, ← z4Add_assoc (edgeZ4 φ 0 1) (edgeZ4 φ 2 3) t,
        z4Add_right_comm (z4Add (edgeZ4 φ 0 1) (edgeZ4 φ 2 3)) t δ1]
    have hc2T1 : edgeZ4 (c2T1 t φ) 0 2 = z4Add (edgeZ4 φ 0 2) t ∧
        edgeZ4 (c2T1 t φ) 3 2 = edgeZ4 φ 3 2 ∧
        compX2 (c2T1 t φ) δ2 = z4Add (compX2 φ δ2) t := by
      have ev := c2T1_eval t φ
      have he1 : edgeZ4 (c2T1 t φ) 0 2 = z4Add (edgeZ4 φ 0 2) t := by
        unfold edgeZ4; rw [ev.1, ev.2.2.1]; exact hsub_sub_r (φ 2) (φ 0) t
      have he2 : edgeZ4 (c2T1 t φ) 3 2 = edgeZ4 φ 3 2 := by
        unfold edgeZ4; rw [ev.2.2.1, ev.2.2.2]
      refine ⟨he1, he2, ?_⟩
      unfold compX2
      rw [he1, he2, z4Add_right_comm (edgeZ4 φ 0 2) t (edgeZ4 φ 3 2),
        z4Add_right_comm (z4Add (edgeZ4 φ 0 2) (edgeZ4 φ 3 2)) t δ2]
    have hc2T2 : edgeZ4 (c2T2 t φ) 0 2 = edgeZ4 φ 0 2 ∧
        edgeZ4 (c2T2 t φ) 3 2 = z4Add (edgeZ4 φ 3 2) t ∧
        compX2 (c2T2 t φ) δ2 = z4Add (compX2 φ δ2) t := by
      have ev := c2T2_eval t φ
      have he1 : edgeZ4 (c2T2 t φ) 0 2 = edgeZ4 φ 0 2 := by
        unfold edgeZ4; rw [ev.1, ev.2.2.1]
      have he2 : edgeZ4 (c2T2 t φ) 3 2 = z4Add (edgeZ4 φ 3 2) t := by
        unfold edgeZ4; rw [ev.2.2.1, ev.2.2.2]; exact hsub_sub_r (φ 2) (φ 3) t
      refine ⟨he1, he2, ?_⟩
      unfold compX2
      rw [he1, he2, ← z4Add_assoc (edgeZ4 φ 0 2) (edgeZ4 φ 3 2) t,
        z4Add_right_comm (z4Add (edgeZ4 φ 0 2) (edgeZ4 φ 3 2)) t δ2]
    refine ⟨hc1T1, hc1T2, ?_, hc2T1, hc2T2, ?_, ?_⟩
    · dsimp only
      have ev1 := c1T1_eval 1 (c1T2 (z4Neg 1) φ)
      have ev2 := c1T2_eval (z4Neg 1) φ
      have h1 : edgeZ4 (c1T1 1 (c1T2 (z4Neg 1) φ)) 0 1 = z4Add (edgeZ4 φ 0 1) 1 := by
        unfold edgeZ4; rw [ev1.1, ev1.2.1, ev2.1, ev2.2.1]; exact hsub_add_l (φ 1) (φ 0) 1
      have h2 : edgeZ4 (c1T1 1 (c1T2 (z4Neg 1) φ)) 2 3 = z4Sub (edgeZ4 φ 2 3) 1 := by
        unfold edgeZ4; rw [ev1.2.2.1, ev1.2.2.2, ev2.2.2.1, ev2.2.2.2]
        exact hsub_add_l (φ 3) (φ 2) (z4Neg 1)
      refine ⟨h1, by rw [h1]; exact z4Add_one_ne _, h2, by rw [h2]; exact z4Sub_one_ne _, ?_⟩
      unfold compX1
      rw [h1, h2]
      unfold z4Sub
      rw [z4Add_add_add_comm (edgeZ4 φ 0 1) 1 (edgeZ4 φ 2 3) (z4Neg 1),
        z4Add_neg_cancel, z4Add_zero]
    · dsimp only
      have ev1 := c2T1_eval 1 (c2T2 (z4Neg 1) φ)
      have ev2 := c2T2_eval (z4Neg 1) φ
      have h1 : edgeZ4 (c2T1 1 (c2T2 (z4Neg 1) φ)) 0 2 = z4Add (edgeZ4 φ 0 2) 1 := by
        unfold edgeZ4; rw [ev1.1, ev1.2.2.1, ev2.1, ev2.2.2.1]; exact hsub_sub_r (φ 2) (φ 0) 1
      have h2 : edgeZ4 (c2T1 1 (c2T2 (z4Neg 1) φ)) 3 2 = z4Sub (edgeZ4 φ 3 2) 1 := by
        unfold edgeZ4; rw [ev1.2.2.1, ev1.2.2.2, ev2.2.2.1, ev2.2.2.2]
        exact hsub_sub_r (φ 2) (φ 3) (z4Neg 1)
      refine ⟨h1, by rw [h1]; exact z4Add_one_ne _, h2, by rw [h2]; exact z4Sub_one_ne _, ?_⟩
      unfold compX2
      rw [h1, h2]
      unfold z4Sub
      rw [z4Add_add_add_comm (edgeZ4 φ 0 2) 1 (edgeZ4 φ 3 2) (z4Neg 1),
        z4Add_neg_cancel, z4Add_zero]
    · have ev := c2Shared_eval φ
      have h02 : edgeZ4 (c2SharedPlus1 φ) 0 2 = z4Add (edgeZ4 φ 0 2) 1 := by
        unfold edgeZ4; rw [ev.1, ev.2.2.1]; exact hsub_add_l (φ 2) (φ 0) 1
      have h32 : edgeZ4 (c2SharedPlus1 φ) 3 2 = z4Add (edgeZ4 φ 3 2) 1 := by
        unfold edgeZ4; rw [ev.2.2.1, ev.2.2.2]; exact hsub_add_l (φ 2) (φ 3) 1
      have h03 : edgeZ4 (c2SharedPlus1 φ) 0 3 = edgeZ4 φ 0 3 := by
        unfold edgeZ4; rw [ev.1, ev.2.2.2]
      refine ⟨h02, h32, h03, ?_⟩
      unfold compX2
      rw [h02, h32]
      have h11 : z4Add (1 : Fin 4) 1 = 2 := by decide
      rw [z4Add_add_add_comm (edgeZ4 φ 0 2) 1 (edgeZ4 φ 3 2) 1, h11,
        z4Add_right_comm (z4Add (edgeZ4 φ 0 2) (edgeZ4 φ 3 2)) 2 δ2]
  · intro opt r
    refine ⟨opt.right_inv r, ?_, ?_, z4Sub_one_ne _⟩
    · intro L
      constructor
      · intro h
        have := congrArg opt.invFun h
        rw [opt.left_inv L] at this
        exact this
      · intro h
        rw [h, opt.right_inv r]
    · rw [z4Sub_add_cancel, opt.right_inv r]

/-! ## Section 3: Theorem `20-G` (`canonical_relabel_conjugate`) -/

/-- Full Hermitian matrix reconstructed from an upper-triangular representation `U`
via reversal conjugation `G_{ij} = U_{ij}` for `i ≤ j` and `conj(U_{ji})` for `i > j`. -/
def evalUpperHerm (U : Fin 4 → Fin 4 → ℂ) (i j : Fin 4) : ℂ :=
  if i.val ≤ j.val then U i j else starRingEnd ℂ (U j i)

/-- Strict rank of slot `i` among 4 start times `s : Fin 4 → ℤ`. -/
def rankNat4 (s : Fin 4 → ℤ) (i : Fin 4) : ℕ :=
  ∑ j : Fin 4, if s j < s i then 1 else 0

private lemma rankNat4_lt (s : Fin 4 → ℤ) (i : Fin 4) : rankNat4 s i < 4 := by
  unfold rankNat4
  rw [Fin.sum_univ_four]
  revert i
  refine fin4_elim ?_ ?_ ?_ ?_
  · rw [ite_eq_right (lt_irrefl (s 0))]; split_ifs <;> omega
  · rw [ite_eq_right (lt_irrefl (s 1))]; split_ifs <;> omega
  · rw [ite_eq_right (lt_irrefl (s 2))]; split_ifs <;> omega
  · rw [ite_eq_right (lt_irrefl (s 3))]; split_ifs <;> omega

/-- Canonical ascending-start address of slot `i : Fin 4`. -/
def rankFin4 (s : Fin 4 → ℤ) (i : Fin 4) : Fin 4 :=
  ⟨rankNat4 s i, rankNat4_lt s i⟩

/-- Constructive inverse of `rankFin4 s` mapping canonical position `k` to its original slot. -/
def canonOrder4 (s : Fin 4 → ℤ) (k : Fin 4) : Fin 4 :=
  if rankFin4 s 0 = k then 0
  else if rankFin4 s 1 = k then 1
  else if rankFin4 s 2 = k then 2
  else 3

/-- Canonical ascending-start Hermitian operator matrix reconstructed from `U`. -/
def canonMat4 (s : Fin 4 → ℤ) (U : Fin 4 → Fin 4 → ℂ) (a b : Fin 4) : ℂ :=
  evalUpperHerm U (canonOrder4 s a) (canonOrder4 s b)

/-- Permuted upper-triangular operator matrix under `σ : FinPerm 4` (conjugating reversed pairs). -/
def permUpper4 (σ : FinPerm 4) (U : Fin 4 → Fin 4 → ℂ) (a b : Fin 4) : ℂ :=
  evalUpperHerm U (σ.toFun a) (σ.toFun b)

private lemma evalUpperHerm_herm (U : Fin 4 → Fin 4 → ℂ)
    (hDiag : ∀ i : Fin 4, starRingEnd ℂ (U i i) = U i i) (i j : Fin 4) :
    evalUpperHerm U j i = starRingEnd ℂ (evalUpperHerm U i j) := by
  unfold evalUpperHerm
  by_cases h1 : i.val ≤ j.val
  · by_cases h2 : j.val ≤ i.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      rw [ite_eq_left h1, hDiag i]
    · rw [ite_eq_left h1, ite_eq_right h2]
  · have h2 : j.val ≤ i.val := by omega
    rw [ite_eq_right h1, ite_eq_left h2, conj_conj]

private lemma evalUpperHerm_permUpper4 (σ : FinPerm 4) (U : Fin 4 → Fin 4 → ℂ)
    (hDiag : ∀ i : Fin 4, starRingEnd ℂ (U i i) = U i i) (a b : Fin 4) :
    evalUpperHerm (permUpper4 σ U) a b = evalUpperHerm U (σ.toFun a) (σ.toFun b) := by
  unfold evalUpperHerm permUpper4
  by_cases h : a.val ≤ b.val
  · rw [ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    exact (evalUpperHerm_herm U hDiag (σ.toFun b) (σ.toFun a)).symm

private lemma rankNat4_strictMono {s : Fin 4 → ℤ} {a b : Fin 4} (hab : s a < s b) :
    rankNat4 s a < rankNat4 s b := by
  have hle : ∀ j : Fin 4,
      (if s j < s a then (1 : ℕ) else 0) ≤ (if s j < s b then 1 else 0) := by
    intro j
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (lt_trans h1 hab))
    · omega
    · exact le_rfl
  have hlt_a : (if s a < s a then (1 : ℕ) else 0) < (if s a < s b then 1 else 0) := by
    rw [ite_eq_right (lt_irrefl _), ite_eq_left hab]
    decide
  exact Finset.sum_lt_sum (fun j _ => hle j) ⟨a, Finset.mem_univ a, hlt_a⟩

private lemma rankFin4_injective {s : Fin 4 → ℤ}
    (hdist : ∀ i j : Fin 4, s i = s j → i = j) {a b : Fin 4}
    (h : rankFin4 s a = rankFin4 s b) : a = b := by
  have hval : rankNat4 s a = rankNat4 s b := congrArg Fin.val h
  rcases lt_trichotomy (s a) (s b) with hlt | heq | hgt
  · exact False.elim (ne_of_lt (rankNat4_strictMono hlt) hval)
  · exact hdist a b heq
  · exact False.elim (ne_of_gt (rankNat4_strictMono hgt) hval)

private lemma no_four_distinct_in_three {a b c d u v w : ℕ}
    (ha : a = u ∨ a = v ∨ a = w) (hb : b = u ∨ b = v ∨ b = w)
    (hc : c = u ∨ c = v ∨ c = w) (hd : d = u ∨ d = v ∨ d = w)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  rcases ha with rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl <;>
  rcases hd with rfl | rfl | rfl <;>
  first
    | exact hab rfl | exact hac rfl | exact had rfl
    | exact hbc rfl | exact hbd rfl | exact hcd rfl

private lemma fin4_surj_of_inj (f : Fin 4 → Fin 4)
    (hinj : ∀ i j : Fin 4, f i = f j → i = j) (k : Fin 4) :
    ∃ i : Fin 4, f i = k := by
  by_contra hnone
  rcases k with ⟨kv, hkv⟩
  have hne : ∀ i : Fin 4, (f i).val ≠ kv := fun i hv => hnone ⟨i, Fin.ext hv⟩
  have h01 : (f 0).val ≠ (f 1).val := fun hv => by have := hinj 0 1 (Fin.ext hv); exact absurd this (by decide)
  have h02 : (f 0).val ≠ (f 2).val := fun hv => by have := hinj 0 2 (Fin.ext hv); exact absurd this (by decide)
  have h03 : (f 0).val ≠ (f 3).val := fun hv => by have := hinj 0 3 (Fin.ext hv); exact absurd this (by decide)
  have h12 : (f 1).val ≠ (f 2).val := fun hv => by have := hinj 1 2 (Fin.ext hv); exact absurd this (by decide)
  have h13 : (f 1).val ≠ (f 3).val := fun hv => by have := hinj 1 3 (Fin.ext hv); exact absurd this (by decide)
  have h23 : (f 2).val ≠ (f 3).val := fun hv => by have := hinj 2 3 (Fin.ext hv); exact absurd this (by decide)
  have hb0 := (f 0).isLt
  have hb1 := (f 1).isLt
  have hb2 := (f 2).isLt
  have hb3 := (f 3).isLt
  have hk0 := hne 0
  have hk1 := hne 1
  have hk2 := hne 2
  have hk3 := hne 3
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact no_four_distinct_in_three (u := 1) (v := 2) (w := 3)
      (by omega) (by omega) (by omega) (by omega) h01 h02 h03 h12 h13 h23
  · exact no_four_distinct_in_three (u := 0) (v := 2) (w := 3)
      (by omega) (by omega) (by omega) (by omega) h01 h02 h03 h12 h13 h23
  · exact no_four_distinct_in_three (u := 0) (v := 1) (w := 3)
      (by omega) (by omega) (by omega) (by omega) h01 h02 h03 h12 h13 h23
  · exact no_four_distinct_in_three (u := 0) (v := 1) (w := 2)
      (by omega) (by omega) (by omega) (by omega) h01 h02 h03 h12 h13 h23

private lemma rankFin4_canonOrder4 {s : Fin 4 → ℤ}
    (hdist : ∀ i j : Fin 4, s i = s j → i = j) (k : Fin 4) :
    rankFin4 s (canonOrder4 s k) = k := by
  obtain ⟨i, hi⟩ := fin4_surj_of_inj (rankFin4 s) (fun _ _ => rankFin4_injective hdist) k
  unfold canonOrder4
  by_cases h0 : rankFin4 s 0 = k
  · rw [ite_eq_left h0]; exact h0
  · rw [ite_eq_right h0]
    by_cases h1 : rankFin4 s 1 = k
    · rw [ite_eq_left h1]; exact h1
    · rw [ite_eq_right h1]
      by_cases h2 : rankFin4 s 2 = k
      · rw [ite_eq_left h2]; exact h2
      · rw [ite_eq_right h2]
        revert i hi
        refine fin4_elim ?_ ?_ ?_ ?_
        · intro hi; exact absurd hi h0
        · intro hi; exact absurd hi h1
        · intro hi; exact absurd hi h2
        · intro hi; exact hi

private lemma rankFin4_perm (s : Fin 4 → ℤ) (σ : FinPerm 4) (k : Fin 4) :
    rankFin4 (fun j => s (σ.toFun j)) k = rankFin4 s (σ.toFun k) := by
  apply Fin.ext
  change rankNat4 (fun j => s (σ.toFun j)) k = rankNat4 s (σ.toFun k)
  unfold rankNat4
  refine Finset.sum_bij' (fun a _ => σ.toFun a) (fun b _ => σ.invFun b)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun a _ => σ.left_inv a) (fun b _ => σ.right_inv b)
    (fun _ _ => rfl)

/-- Non-distinct witness start vector `(0, 0, 1, 2)` showing distinctness cannot be omitted. -/
def nonDistinctStarts : Fin 4 → ℤ :=
  fun i => if i.val ≤ 1 then 0 else (i.val : ℤ)

/-- Transposition swapping slots `0` and `1` on `Fin 4`. -/
def swap01 : FinPerm 4 where
  toFun := fun i => match i.val with | 0 => 1 | 1 => 0 | _ => i
  invFun := fun i => match i.val with | 0 => 1 | 1 => 0 | _ => i
  left_inv := fun i => by fin_cases i <;> decide
  right_inv := fun i => by fin_cases i <;> decide

/-- Upper-triangular Hermitian operator with opposite phases on edges `0→2` (`+i`) and `1→2` (`-i`). -/
def nonDistinctOp (i j : Fin 4) : ℂ :=
  if i = 0 ∧ j = 2 then Complex.I
  else if i = 1 ∧ j = 2 then -Complex.I
  else 0

/-- **Theorem 20-G (`canonical_relabel_conjugate`)**:
1. For any 4-slot permutation `σ : FinPerm 4`, pairwise distinct start times `s : Fin 4 → ℤ`,
   and upper-triangular Hermitian operator `U` (real diagonal `conj(U i i) = U i i`),
   canonical ascending-start relabeling with reversal conjugation yields strictly ascending
   starts, a Hermitian canonical matrix, identical canonical starts, identical canonical
   matrix, and identical ordered canonical query endpoints for every query `(u, v)`.
2. Explicit non-distinct counterexample (`nonDistinctStarts`, `swap01`, `nonDistinctOp`)
   proving that dropping distinctness allows identical start vectors to carry opposite edge
   phases (`+i ≠ -i`). -/
theorem canonical_relabel_conjugate :
    (∀ (σ : FinPerm 4) (s : Fin 4 → ℤ) (U : Fin 4 → Fin 4 → ℂ),
      (∀ i j : Fin 4, s i = s j → i = j) →
      (∀ i : Fin 4, starRingEnd ℂ (U i i) = U i i) →
      let s' : Fin 4 → ℤ := fun j => s (σ.toFun j)
      let U' : Fin 4 → Fin 4 → ℂ := permUpper4 σ U
      (∀ a b : Fin 4, a.val < b.val → s (canonOrder4 s a) < s (canonOrder4 s b)) ∧
      (∀ a b : Fin 4, canonMat4 s U b a = starRingEnd ℂ (canonMat4 s U a b)) ∧
      (∀ k : Fin 4, s' (canonOrder4 s' k) = s (canonOrder4 s k)) ∧
      (∀ a b : Fin 4, canonMat4 s' U' a b = canonMat4 s U a b) ∧
      (∀ u v : Fin 4,
        (rankFin4 s' (σ.invFun u), rankFin4 s' (σ.invFun v)) =
          (rankFin4 s u, rankFin4 s v))) ∧
    ((∀ i : Fin 4, starRingEnd ℂ (nonDistinctOp i i) = nonDistinctOp i i) ∧
      (∀ i : Fin 4, nonDistinctStarts (swap01.toFun i) = nonDistinctStarts i) ∧
      evalUpperHerm (permUpper4 swap01 nonDistinctOp) 0 2 ≠ evalUpperHerm nonDistinctOp 0 2) := by
  refine ⟨?_, ?_⟩
  · intro σ s U hdist hDiag
    dsimp only
    have hdist' : ∀ i j : Fin 4, s (σ.toFun i) = s (σ.toFun j) → i = j := by
      intro i j hij
      exact finPerm_injective σ (hdist (σ.toFun i) (σ.toFun j) hij)
    have hord_perm : ∀ k : Fin 4,
        σ.toFun (canonOrder4 (fun j => s (σ.toFun j)) k) = canonOrder4 s k := by
      intro k
      apply rankFin4_injective hdist
      rw [← rankFin4_perm s σ (canonOrder4 (fun j => s (σ.toFun j)) k),
        rankFin4_canonOrder4 (s := fun j => s (σ.toFun j)) hdist', rankFin4_canonOrder4 hdist]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      rcases lt_trichotomy (s (canonOrder4 s a)) (s (canonOrder4 s b)) with hlt | heq | hgt
      · exact hlt
      · have hco := hdist _ _ heq
        have hrk := congrArg (rankFin4 s) hco
        rw [rankFin4_canonOrder4 hdist, rankFin4_canonOrder4 hdist] at hrk
        exact False.elim (ne_of_lt hab (congrArg Fin.val hrk))
      · have hgt_rk := rankNat4_strictMono hgt
        have ha : rankNat4 s (canonOrder4 s a) = a.val :=
          congrArg Fin.val (rankFin4_canonOrder4 hdist a)
        have hb : rankNat4 s (canonOrder4 s b) = b.val :=
          congrArg Fin.val (rankFin4_canonOrder4 hdist b)
        omega
    · intro a b
      exact evalUpperHerm_herm U hDiag (canonOrder4 s a) (canonOrder4 s b)
    · intro k
      rw [hord_perm k]
    · intro a b
      unfold canonMat4
      rw [evalUpperHerm_permUpper4 σ U hDiag
          (canonOrder4 (fun j => s (σ.toFun j)) a) (canonOrder4 (fun j => s (σ.toFun j)) b),
        hord_perm a, hord_perm b]
    · intro u v
      apply Prod.ext
      · rw [rankFin4_perm s σ (σ.invFun u), σ.right_inv u]
      · rw [rankFin4_perm s σ (σ.invFun v), σ.right_inv v]
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      have h0 : ¬ (i = 0 ∧ i = 2) := by
        rintro ⟨rfl, h⟩
        exact absurd h (by decide)
      have h1 : ¬ (i = 1 ∧ i = 2) := by
        rintro ⟨rfl, h⟩
        exact absurd h (by decide)
      unfold nonDistinctOp
      rw [ite_eq_right h0, ite_eq_right h1, map_zero]
    · intro i
      fin_cases i <;> decide
    · intro heq
      have hs0 : swap01.toFun 0 = 1 := rfl
      have hs2 : swap01.toFun 2 = 2 := rfl
      have h02 : (0 : Fin 4).val ≤ (2 : Fin 4).val := by decide
      have h12 : (1 : Fin 4).val ≤ (2 : Fin 4).val := by decide
      have hne10 : ¬ ((1 : Fin 4) = 0 ∧ (2 : Fin 4) = 2) := by decide
      have heq12 : (1 : Fin 4) = 1 ∧ (2 : Fin 4) = 2 := ⟨rfl, rfl⟩
      have heq02 : (0 : Fin 4) = 0 ∧ (2 : Fin 4) = 2 := ⟨rfl, rfl⟩
      have h1 : evalUpperHerm (permUpper4 swap01 nonDistinctOp) 0 2 = -Complex.I := by
        unfold evalUpperHerm permUpper4
        rw [ite_eq_left h02, hs0, hs2]
        unfold evalUpperHerm
        rw [ite_eq_left h12]
        unfold nonDistinctOp
        rw [ite_eq_right hne10, ite_eq_left heq12]
      have h2 : evalUpperHerm nonDistinctOp 0 2 = Complex.I := by
        unfold evalUpperHerm nonDistinctOp
        rw [ite_eq_left h02, ite_eq_left heq02]
      rw [h1, h2] at heq
      have him := congrArg Complex.im heq
      rw [Complex.neg_im, Complex.I_im] at him
      linarith

/-! ## Section 4: Theorem `20-H` (`tree_gauge_and_cycle`) -/

/-- Finite rooted tree on `Fin n` specified by root, parent map, and strictly decreasing depth. -/
structure RootedTree (n : ℕ) where
  root : Fin n
  parent : Fin n → Fin n
  depth : Fin n → ℕ
  depth_root : depth root = 0
  parent_root : parent root = root
  depth_parent_lt : ∀ v : Fin n, v ≠ root → depth (parent v) < depth v

/-- Unit-modulus conjugate-symmetric edge matrix on `Fin n`. -/
def IsUnitHerm {n : ℕ} (U : Fin n → Fin n → ℂ) : Prop :=
  (∀ i j : Fin n, Complex.normSq (U i j) = 1) ∧
  (∀ i j : Fin n, U j i = starRingEnd ℂ (U i j))

/-- Fuel-indexed edge product along the unique tree path from `T.root` down to `v`. -/
noncomputable def rootPathProdAux {n : ℕ} (T : RootedTree n) (U : Fin n → Fin n → ℂ) :
    ℕ → Fin n → ℂ
  | 0, _ => 1
  | fuel + 1, v =>
    if v = T.root then 1
    else rootPathProdAux T U fuel (T.parent v) * U (T.parent v) v

/-- Exact tree path product from `T.root` to `v`. -/
noncomputable def rootPathProd {n : ℕ} (T : RootedTree n) (U : Fin n → Fin n → ℂ) (v : Fin n) : ℂ :=
  rootPathProdAux T U (T.depth v) v

/-- Tree-trivializing unit-modulus node potential `d_v = conj(rootPathProd T U v)`. -/
noncomputable def treePotential {n : ℕ} (T : RootedTree n) (U : Fin n → Fin n → ℂ) (v : Fin n) : ℂ :=
  starRingEnd ℂ (rootPathProd T U v)

/-- Fundamental cycle product formed by adding chord `(a, b)` to rooted tree `T`. -/
noncomputable def fundCycleProd {n : ℕ} (T : RootedTree n) (U : Fin n → Fin n → ℂ)
    (a b : Fin n) : ℂ :=
  rootPathProd T U a * U a b * starRingEnd ℂ (rootPathProd T U b)

/-- Non-collinear witness triple `z₁ = (1, 0), z₂ = (1, 1), z₃ = (1, i)` in `ℂ²`. -/
def nonColZ1 : Vec 2 := fun j => if j = 0 then 1 else 0
def nonColZ2 : Vec 2 := fun _ => 1
def nonColZ3 : Vec 2 := fun j => if j = 0 then 1 else Complex.I

private lemma eq_root_of_depth_zero {n : ℕ} (T : RootedTree n) {v : Fin n}
    (h0 : T.depth v = 0) : v = T.root := by
  by_contra hne
  have hlt := T.depth_parent_lt v hne
  omega

private lemma rootPathProdAux_eq_of_ge {n : ℕ} (T : RootedTree n) (U : Fin n → Fin n → ℂ) :
    ∀ (f1 f2 : ℕ) (v : Fin n),
      T.depth v ≤ f1 → T.depth v ≤ f2 →
      rootPathProdAux T U f1 v = rootPathProdAux T U f2 v
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, v, h1, _ => by
    have hv : v = T.root := eq_root_of_depth_zero T (by omega)
    unfold rootPathProdAux
    rw [ite_eq_left hv]
  | _ + 1, 0, v, _, h2 => by
    have hv : v = T.root := eq_root_of_depth_zero T (by omega)
    unfold rootPathProdAux
    rw [ite_eq_left hv]
  | k + 1, m + 1, v, h1, h2 => by
    unfold rootPathProdAux
    by_cases hv : v = T.root
    · rw [ite_eq_left hv, ite_eq_left hv]
    · rw [ite_eq_right hv, ite_eq_right hv]
      have hlt := T.depth_parent_lt v hv
      rw [rootPathProdAux_eq_of_ge T U k m (T.parent v) (by omega) (by omega)]

private lemma rootPathProd_root {n : ℕ} (T : RootedTree n) (U : Fin n → Fin n → ℂ) :
    rootPathProd T U T.root = 1 := by
  unfold rootPathProd
  rw [T.depth_root]
  rfl

private lemma rootPathProd_step {n : ℕ} (T : RootedTree n) (U : Fin n → Fin n → ℂ)
    {v : Fin n} (hv : v ≠ T.root) :
    rootPathProd T U v = rootPathProd T U (T.parent v) * U (T.parent v) v := by
  have hlt := T.depth_parent_lt v hv
  unfold rootPathProd
  cases hd : T.depth v with
  | zero => omega
  | succ k =>
    change (if v = T.root then 1 else rootPathProdAux T U k (T.parent v) * U (T.parent v) v) = _
    rw [ite_eq_right hv]
    have hle : T.depth (T.parent v) ≤ k := by omega
    rw [rootPathProdAux_eq_of_ge T U k (T.depth (T.parent v)) (T.parent v) hle le_rfl]

private lemma normSq_rootPathProdAux {n : ℕ} (T : RootedTree n) (U : Fin n → Fin n → ℂ)
    (hunit : ∀ i j : Fin n, Complex.normSq (U i j) = 1) :
    ∀ (fuel : ℕ) (v : Fin n), Complex.normSq (rootPathProdAux T U fuel v) = 1
  | 0, _ => Complex.normSq_one
  | fuel + 1, v => by
    unfold rootPathProdAux
    by_cases hv : v = T.root
    · rw [ite_eq_left hv]
      exact Complex.normSq_one
    · rw [ite_eq_right hv, Complex.normSq_mul, normSq_rootPathProdAux T U hunit fuel (T.parent v),
        hunit (T.parent v) v, mul_one]

private lemma normSq_rootPathProd {n : ℕ} (T : RootedTree n) (U : Fin n → Fin n → ℂ)
    (hunit : ∀ i j : Fin n, Complex.normSq (U i j) = 1) (v : Fin n) :
    Complex.normSq (rootPathProd T U v) = 1 :=
  normSq_rootPathProdAux T U hunit (T.depth v) v

private lemma rootPathProdAux_gauge {n : ℕ} (T : RootedTree n) (U : Fin n → Fin n → ℂ)
    (d : Fin n → ℂ) (hd : ∀ v : Fin n, Complex.normSq (d v) = 1) :
    ∀ (fuel : ℕ) (v : Fin n), T.depth v ≤ fuel →
      rootPathProdAux T (matGauge d U) fuel v =
        starRingEnd ℂ (d T.root) * rootPathProdAux T U fuel v * d v
  | 0, v, hle => by
    have hv : v = T.root := eq_root_of_depth_zero T (by omega)
    subst hv
    change (1 : ℂ) = starRingEnd ℂ (d T.root) * 1 * d T.root
    rw [mul_one, conj_mul_eq_one (hd T.root)]
  | fuel + 1, v, hle => by
    unfold rootPathProdAux
    by_cases hv : v = T.root
    · subst hv
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, conj_mul_eq_one (hd T.root)]
    · rw [ite_eq_right hv, ite_eq_right hv]
      have hlt := T.depth_parent_lt v hv
      rw [rootPathProdAux_gauge T U d hd fuel (T.parent v) (by omega)]
      unfold matGauge
      have hcancel : d (T.parent v) * starRingEnd ℂ (d (T.parent v)) = 1 :=
        mul_conj_eq_one (hd (T.parent v))
      calc starRingEnd ℂ (d T.root) * rootPathProdAux T U fuel (T.parent v) * d (T.parent v) *
              (starRingEnd ℂ (d (T.parent v)) * U (T.parent v) v * d v)
          = starRingEnd ℂ (d T.root) * (rootPathProdAux T U fuel (T.parent v) * U (T.parent v) v) *
              d v * (d (T.parent v) * starRingEnd ℂ (d (T.parent v))) := by ring
        _ = starRingEnd ℂ (d T.root) * (rootPathProdAux T U fuel (T.parent v) * U (T.parent v) v) *
              d v := by rw [hcancel, mul_one]

private lemma rootPathProd_gauge {n : ℕ} (T : RootedTree n) (U : Fin n → Fin n → ℂ)
    (d : Fin n → ℂ) (hd : ∀ v : Fin n, Complex.normSq (d v) = 1) (v : Fin n) :
    rootPathProd T (matGauge d U) v =
      starRingEnd ℂ (d T.root) * rootPathProd T U v * d v :=
  rootPathProdAux_gauge T U d hd (T.depth v) v le_rfl

/-- **Theorem 20-H (`tree_gauge_and_cycle`)**:
1. On any finite rooted tree `T` with unit-modulus Hermitian edge matrix `U`, the node
   potential `d = treePotential T U` is unit-modulus (`d root = 1`), makes every tree edge
   `(parent v, v)` and `(v, parent v)` equal to `1`, and puts the fundamental cycle product
   on every chord `(a, b)`;
2. For every local unit-modulus gauge `g`, the fundamental cycle product `fundCycleProd`
   for any chord `(a, b)` is strictly invariant;
3. For any nonzero vector `u ∈ ℂ^K` and nonzero scalars `c₁, c₂, c₃ ∈ ℂ`, the collinear
   triple `(c₁ u, c₂ u, c₃ u)` has normalized Wilson loop identically equal to `1`;
4. Explicit non-collinear witness `z₁ = (1, 0), z₂ = (1, 1), z₃ = (1, i)` yields
   `rawWilsonLoop = 1 + i` (`Im = 1 ≠ 0`) and `(normWilsonLoop).im > 0` (`normWilsonLoop ≠ 1`). -/
theorem tree_gauge_and_cycle :
    (∀ {n : ℕ} (T : RootedTree n) (U : Fin n → Fin n → ℂ),
      IsUnitHerm U →
      let d := treePotential T U
      d T.root = 1 ∧
      (∀ v : Fin n, Complex.normSq (d v) = 1) ∧
      (∀ v : Fin n, v ≠ T.root →
        matGauge d U (T.parent v) v = 1 ∧ matGauge d U v (T.parent v) = 1) ∧
      (∀ a b : Fin n, matGauge d U a b = fundCycleProd T U a b) ∧
      (∀ (g : Fin n → ℂ), (∀ v : Fin n, Complex.normSq (g v) = 1) →
        ∀ a b : Fin n, fundCycleProd T (matGauge g U) a b = fundCycleProd T U a b)) ∧
    (∀ {K : ℕ} (u : Vec K) (c₁ c₂ c₃ : ℂ),
      (∃ j : Fin K, u j ≠ 0) → c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 →
      normWilsonLoop (fun j => c₁ * u j) (fun j => c₂ * u j) (fun j => c₃ * u j) = 1) ∧
    (rawWilsonLoop nonColZ1 nonColZ2 nonColZ3 = 1 + Complex.I ∧
      (rawWilsonLoop nonColZ1 nonColZ2 nonColZ3).re = 1 ∧
      (rawWilsonLoop nonColZ1 nonColZ2 nonColZ3).im = 1 ∧
      (rawWilsonLoop nonColZ1 nonColZ2 nonColZ3).im ≠ 0 ∧
      0 < (normWilsonLoop nonColZ1 nonColZ2 nonColZ3).im ∧
      normWilsonLoop nonColZ1 nonColZ2 nonColZ3 ≠ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n T U ⟨hunit, hherm⟩
    dsimp only
    have hd_root : treePotential T U T.root = 1 := by
      unfold treePotential
      rw [rootPathProd_root, map_one]
    have hd_unit : ∀ v : Fin n, Complex.normSq (treePotential T U v) = 1 := by
      intro v
      unfold treePotential
      rw [normSq_conj, normSq_rootPathProd T U hunit v]
    have hchord : ∀ a b : Fin n, matGauge (treePotential T U) U a b = fundCycleProd T U a b := by
      intro a b
      unfold matGauge treePotential fundCycleProd
      rw [conj_conj]
    refine ⟨hd_root, hd_unit, ?_, hchord, ?_⟩
    · intro v hv
      have hfwd : matGauge (treePotential T U) U (T.parent v) v = 1 := by
        rw [hchord (T.parent v) v]
        unfold fundCycleProd
        rw [rootPathProd_step T U hv, map_mul]
        have hp := mul_conj_eq_one (normSq_rootPathProd T U hunit (T.parent v))
        have he := mul_conj_eq_one (hunit (T.parent v) v)
        calc rootPathProd T U (T.parent v) * U (T.parent v) v *
                (starRingEnd ℂ (rootPathProd T U (T.parent v)) *
                  starRingEnd ℂ (U (T.parent v) v))
            = (rootPathProd T U (T.parent v) * starRingEnd ℂ (rootPathProd T U (T.parent v))) *
                (U (T.parent v) v * starRingEnd ℂ (U (T.parent v) v)) := by ring
          _ = 1 := by rw [hp, he, mul_one]
      have hrev : matGauge (treePotential T U) U v (T.parent v) = 1 := by
        have hsym : matGauge (treePotential T U) U v (T.parent v) =
            starRingEnd ℂ (matGauge (treePotential T U) U (T.parent v) v) := by
          unfold matGauge
          rw [map_mul, map_mul, conj_conj, ← hherm (T.parent v) v]
          ring
        rw [hsym, hfwd, map_one]
      exact ⟨hfwd, hrev⟩
    · intro g hg a b
      unfold fundCycleProd
      rw [rootPathProd_gauge T U g hg a, rootPathProd_gauge T U g hg b]
      unfold matGauge
      rw [map_mul, map_mul, conj_conj]
      have hr := conj_mul_eq_one (hg T.root)
      have ha := mul_conj_eq_one (hg a)
      have hb := mul_conj_eq_one (hg b)
      calc starRingEnd ℂ (g T.root) * rootPathProd T U a * g a *
              (starRingEnd ℂ (g a) * U a b * g b) *
              (g T.root * starRingEnd ℂ (rootPathProd T U b) * starRingEnd ℂ (g b))
          = (starRingEnd ℂ (g T.root) * g T.root) * (g a * starRingEnd ℂ (g a)) *
              (g b * starRingEnd ℂ (g b)) *
              (rootPathProd T U a * U a b * starRingEnd ℂ (rootPathProd T U b)) := by ring
        _ = rootPathProd T U a * U a b * starRingEnd ℂ (rootPathProd T U b) := by
            rw [hr, ha, hb, one_mul, one_mul, one_mul]
  · intro K u c₁ c₂ c₃ ⟨j₀, hj₀⟩ hc1 hc2 hc3
    set P : ℝ := ∑ j : Fin K, Complex.normSq (u j)
    have hP_pos : 0 < P := by
      have hj_pos : 0 < Complex.normSq (u j₀) := normSq_pos_of_ne_zero hj₀
      have hj_le : Complex.normSq (u j₀) ≤ P :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (u j)) (Finset.mem_univ j₀)
      linarith
    have hcol : ∀ a b : ℂ,
        cInner (fun j => a * u j) (fun j => b * u j) = (starRingEnd ℂ a * b) * (P : ℂ) := by
      intro a b
      unfold cInner
      have hcast : (P : ℂ) = ∑ j : Fin K, (Complex.normSq (u j) : ℂ) := by
        dsimp only [P]
        push_cast
        rfl
      rw [hcast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      calc starRingEnd ℂ a * starRingEnd ℂ (u j) * (b * u j)
          = (starRingEnd ℂ a * b) * (starRingEnd ℂ (u j) * u j) := by ring
        _ = (starRingEnd ℂ a * b) * (Complex.normSq (u j) : ℂ) := by rw [conj_mul_self]
    have hnorm_col : ∀ a b : ℂ,
        ‖cInner (fun j => a * u j) (fun j => b * u j)‖ = ‖a‖ * ‖b‖ * P := by
      intro a b
      rw [hcol a b, Complex.norm_mul, Complex.norm_mul, norm_conj_eq,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP_pos]
    unfold normWilsonLoop normEdge
    have hden_eq :
        ((‖cInner (fun j => c₁ * u j) (fun j => c₂ * u j)‖ : ℂ) *
          (‖cInner (fun j => c₂ * u j) (fun j => c₃ * u j)‖ : ℂ) *
          (‖cInner (fun j => c₃ * u j) (fun j => c₁ * u j)‖ : ℂ)) =
        ((Complex.normSq c₁ * Complex.normSq c₂ * Complex.normSq c₃ * (P * P * P) : ℝ) : ℂ) := by
      rw [hnorm_col c₁ c₂, hnorm_col c₂ c₃, hnorm_col c₃ c₁]
      have hreal :
          (‖c₁‖ * ‖c₂‖ * P) * (‖c₂‖ * ‖c₃‖ * P) * (‖c₃‖ * ‖c₁‖ * P) =
            Complex.normSq c₁ * Complex.normSq c₂ * Complex.normSq c₃ * (P * P * P) := by
        calc (‖c₁‖ * ‖c₂‖ * P) * (‖c₂‖ * ‖c₃‖ * P) * (‖c₃‖ * ‖c₁‖ * P)
            = (‖c₁‖ * ‖c₁‖) * (‖c₂‖ * ‖c₂‖) * (‖c₃‖ * ‖c₃‖) * (P * P * P) := by ring
          _ = Complex.normSq c₁ * Complex.normSq c₂ * Complex.normSq c₃ * (P * P * P) := by
              rw [Complex.norm_mul_self_eq_normSq, Complex.norm_mul_self_eq_normSq,
                Complex.norm_mul_self_eq_normSq]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal]
    have hnum_eq :
        cInner (fun j => c₁ * u j) (fun j => c₂ * u j) *
          cInner (fun j => c₂ * u j) (fun j => c₃ * u j) *
          cInner (fun j => c₃ * u j) (fun j => c₁ * u j) =
        ((Complex.normSq c₁ * Complex.normSq c₂ * Complex.normSq c₃ * (P * P * P) : ℝ) : ℂ) := by
      rw [hcol c₁ c₂, hcol c₂ c₃, hcol c₃ c₁]
      calc starRingEnd ℂ c₁ * c₂ * (P : ℂ) * (starRingEnd ℂ c₂ * c₃ * (P : ℂ)) *
              (starRingEnd ℂ c₃ * c₁ * (P : ℂ))
          = (starRingEnd ℂ c₁ * c₁) * (starRingEnd ℂ c₂ * c₂) * (starRingEnd ℂ c₃ * c₃) *
              ((P : ℂ) * (P : ℂ) * (P : ℂ)) := by ring
        _ = (Complex.normSq c₁ : ℂ) * (Complex.normSq c₂ : ℂ) * (Complex.normSq c₃ : ℂ) *
              ((P : ℂ) * (P : ℂ) * (P : ℂ)) := by
            rw [conj_mul_self, conj_mul_self, conj_mul_self]
        _ = ((Complex.normSq c₁ * Complex.normSq c₂ * Complex.normSq c₃ * (P * P * P) : ℝ) : ℂ) := by
            push_cast
            ring
    have hpos_val : 0 < Complex.normSq c₁ * Complex.normSq c₂ * Complex.normSq c₃ * (P * P * P) :=
      mul_pos
        (mul_pos
          (mul_pos (normSq_pos_of_ne_zero hc1) (normSq_pos_of_ne_zero hc2))
          (normSq_pos_of_ne_zero hc3))
        (mul_pos (mul_pos hP_pos hP_pos) hP_pos)
    have hne_val :
        ((Complex.normSq c₁ * Complex.normSq c₂ * Complex.normSq c₃ * (P * P * P) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt hpos_val)
    rw [div_mul_div_comm, div_mul_div_comm, hnum_eq, hden_eq, div_self hne_val]
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h12 : cInner nonColZ1 nonColZ2 = 1 := by
      unfold cInner nonColZ1 nonColZ2
      rw [Fin.sum_univ_two, ite_eq_left rfl, ite_eq_right h10, map_one, map_zero]
      ring
    have h23 : cInner nonColZ2 nonColZ3 = 1 + Complex.I := by
      unfold cInner nonColZ2 nonColZ3
      rw [Fin.sum_univ_two, ite_eq_left rfl, ite_eq_right h10, map_one]
      ring
    have h31 : cInner nonColZ3 nonColZ1 = 1 := by
      unfold cInner nonColZ3 nonColZ1
      rw [Fin.sum_univ_two, ite_eq_left rfl, ite_eq_left rfl,
        ite_eq_right h10, ite_eq_right h10, map_one]
      ring
    have hraw : rawWilsonLoop nonColZ1 nonColZ2 nonColZ3 = 1 + Complex.I := by
      unfold rawWilsonLoop
      rw [h12, h23, h31, one_mul, mul_one]
    have hre : (rawWilsonLoop nonColZ1 nonColZ2 nonColZ3).re = 1 := by
      rw [hraw, Complex.add_re, Complex.one_re, Complex.I_re, add_zero]
    have him : (rawWilsonLoop nonColZ1 nonColZ2 nonColZ3).im = 1 := by
      rw [hraw, Complex.add_im, Complex.one_im, Complex.I_im, zero_add]
    have hnorm1 : (‖(1 : ℂ)‖ : ℂ) = 1 := by
      have hn : ‖(1 : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_one, Real.sqrt_one]
      rw [hn, Complex.ofReal_one]
    have hnorm1i_pos : 0 < ‖(1 : ℂ) + Complex.I‖ := by
      rw [Complex.norm_def]
      apply Real.sqrt_pos.mpr
      rw [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im]
      norm_num
    have hnorm_loop :
        normWilsonLoop nonColZ1 nonColZ2 nonColZ3 =
          ((‖(1 : ℂ) + Complex.I‖⁻¹ : ℝ) : ℂ) * (1 + Complex.I) := by
      unfold normWilsonLoop normEdge
      rw [h12, h23, h31, hnorm1, div_one, one_mul, mul_one, div_eq_mul_inv, Complex.ofReal_inv]
      ring
    have hnorm_im_pos : 0 < (normWilsonLoop nonColZ1 nonColZ2 nonColZ3).im := by
      rw [hnorm_loop, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      have hinv : 0 < ‖(1 : ℂ) + Complex.I‖⁻¹ := inv_pos.mpr hnorm1i_pos
      linarith
    have hnorm_ne1 : normWilsonLoop nonColZ1 nonColZ2 nonColZ3 ≠ 1 := by
      intro heq
      have him0 := congrArg Complex.im heq
      rw [Complex.one_im] at him0
      linarith
    refine ⟨hraw, hre, him, by rw [him]; norm_num, hnorm_im_pos, hnorm_ne1⟩

/-! ## Section 5: Theorem `20-I` (`centered_phase_bound`) -/

/-- **Theorem 20-I (`centered_phase_bound`)**:
1. For any burst length `L ≥ 1`, discrete sample index `0 ≤ t < L`, and residual frequency
   error `δ : ℝ`, the centered sample coordinate `τ = t - (L - 1) / 2` satisfies
   `|τ| ≤ (L - 1) / 2` and `|δ * τ| ≤ |δ| * ((L - 1) / 2)`;
2. For every phase angle `θ : ℝ` and complex sample `x : ℂ`,
   `‖exp(i θ) - 1‖ ≤ |θ|` and `‖exp(i θ) * x - x‖ ≤ |θ| * ‖x‖`;
3. Combining (1) and (2) yields the per-sample complex perturbation envelope
   `‖exp(i δ τ) * x - x‖ ≤ |δ| * ((L - 1) / 2) * ‖x‖`. -/
theorem centered_phase_bound :
    (∀ (L t : ℕ), 1 ≤ L → t < L → ∀ δ : ℝ,
      let τ : ℝ := (t : ℝ) - ((L : ℝ) - 1) / 2
      |τ| ≤ ((L : ℝ) - 1) / 2 ∧
      |δ * τ| ≤ |δ| * (((L : ℝ) - 1) / 2)) ∧
    (∀ (θ : ℝ) (x : ℂ),
      ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| ∧
      ‖Complex.exp ((θ : ℂ) * Complex.I) * x - x‖ ≤ |θ| * ‖x‖) ∧
    (∀ (L t : ℕ), 1 ≤ L → t < L → ∀ (δ : ℝ) (x : ℂ),
      let τ : ℝ := (t : ℝ) - ((L : ℝ) - 1) / 2
      ‖Complex.exp (((δ * τ : ℝ) : ℂ) * Complex.I) * x - x‖ ≤
        |δ| * (((L : ℝ) - 1) / 2) * ‖x‖) := by
  have htau : ∀ (L t : ℕ), 1 ≤ L → t < L → ∀ δ : ℝ,
      let τ : ℝ := (t : ℝ) - ((L : ℝ) - 1) / 2
      |τ| ≤ ((L : ℝ) - 1) / 2 ∧
      |δ * τ| ≤ |δ| * (((L : ℝ) - 1) / 2) := by
    intro L t _ htl δ
    dsimp only
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hle : t + 1 ≤ L := htl
    have hcast : ((t + 1 : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hle
    rw [Nat.cast_add, Nat.cast_one] at hcast
    have hτ : |(t : ℝ) - ((L : ℝ) - 1) / 2| ≤ ((L : ℝ) - 1) / 2 := by
      rw [abs_le]
      constructor <;> linarith
    refine ⟨hτ, ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hτ (abs_nonneg δ)
  have hchord : ∀ (θ : ℝ) (x : ℂ),
      ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| ∧
      ‖Complex.exp ((θ : ℂ) * Complex.I) * x - x‖ ≤ |θ| * ‖x‖ := by
    intro θ x
    have h1 : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
      have hcomm : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
      rw [hcomm]
      have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
      rwa [Real.norm_eq_abs] at h
    refine ⟨h1, ?_⟩
    have hfac : Complex.exp ((θ : ℂ) * Complex.I) * x - x =
        (Complex.exp ((θ : ℂ) * Complex.I) - 1) * x := by ring
    rw [hfac, Complex.norm_mul]
    exact mul_le_mul_of_nonneg_right h1 (Complex.norm_nonneg x)
  refine ⟨htau, hchord, ?_⟩
  intro L t hL htl δ x
  dsimp only
  have h1 := (htau L t hL htl δ).2
  have h2 := (hchord (δ * ((t : ℝ) - ((L : ℝ) - 1) / 2)) x).2
  exact le_trans h2 (mul_le_mul_of_nonneg_right h1 (Complex.norm_nonneg x))

/-! ## Section 6: Theorem `20-J` (`triangle_covariance`) -/

/-- Degree-normalized 2-hop triangle product `(G D_deg⁻¹ G)_{ij} = ∑_k G_{ik} deg_k⁻¹ G_{kj}`. -/
noncomputable def triProd {n : ℕ} (G : Fin n → Fin n → ℂ) (deg : Fin n → ℝ) :
    Fin n → Fin n → ℂ :=
  fun i j => ∑ k : Fin n, G i k * ((deg k)⁻¹ : ℂ) * G k j

/-- EM2 degree functional `d_k = c0 + ∑_j ‖G_{kj}‖`. -/
noncomputable def emDeg {n : ℕ} (c0 : ℝ) (G : Fin n → Fin n → ℂ) (k : Fin n) : ℝ :=
  c0 + ∑ j : Fin n, ‖G k j‖

/-- Support-masked EM2 update `H = M ⊙ (G + α G D_deg⁻¹ G)`. -/
noncomputable def emMaskedStep {n : ℕ} (M : Fin n → Fin n → ℝ) (α : ℝ)
    (deg : Fin n → ℝ) (G : Fin n → Fin n → ℂ) : Fin n → Fin n → ℂ :=
  fun i j => (M i j : ℂ) * (G i j + (α : ℂ) * triProd G deg i j)

/-- Real RMS normalization denominator `√((∑_{ij} |H_{ij}|²) / mCount + ε)`. -/
noncomputable def rmsScaleDenom {n : ℕ} (ε mCount : ℝ) (H : Fin n → Fin n → ℂ) : ℝ :=
  Real.sqrt ((∑ i : Fin n, ∑ j : Fin n, Complex.normSq (H i j)) / mCount + ε)

/-- Real RMS-normalized matrix `H / rmsScaleDenom`. -/
noncomputable def rmsNormMat {n : ℕ} (ε mCount : ℝ) (H : Fin n → Fin n → ℂ) :
    Fin n → Fin n → ℂ :=
  fun i j => (((rmsScaleDenom ε mCount H)⁻¹ : ℝ) : ℂ) * H i j

/-- All 3-point Wilson loops `W_{ijk}(G) = G_{ij} G_{jk} G_{ki}`. -/
def wilsonLoops3 {n : ℕ} (G : Fin n → Fin n → ℂ) (i j k : Fin n) : ℂ :=
  G i j * G j k * G k i

/-- Witness positive-sign 3-node Hermitian unit-modulus operator (`Gpos 0 1 = +i`). -/
def loopWitnessZPos : Fin 3 → ℂ :=
  fun i => if i = 1 then Complex.I else 1

def loopWitnessGPos (i j : Fin 3) : ℂ :=
  starRingEnd ℂ (loopWitnessZPos i) * loopWitnessZPos j

/-- Node-1 π phase-flip gauge `d = (1, -1, 1)` inverting edge `0 → 1` from `+i` to `-i`. -/
def loopWitnessFlip : Fin 3 → ℂ :=
  fun i => if i = 1 then -1 else 1

def loopWitnessGNeg : Fin 3 → Fin 3 → ℂ :=
  matGauge loopWitnessFlip loopWitnessGPos

/-- **Theorem 20-J (`triangle_covariance`)**:
1. Under any diagonal unit-modulus gauge `d`, `triProd`, `emDeg`, `emMaskedStep`,
   `rmsScaleDenom`, and the full RMS-normalized EM2 update are strictly gauge-covariant
   (`emDeg` and `rmsScaleDenom` are gauge-invariant; the matrix operators transform as
   `H ↦ D* H D`);
2. For real symmetric support `M`, real degrees `deg`, real scale `α`, and any real
   positive RMS scale, `triProd`, `emMaskedStep`, real scalar multiplication, and
   `rmsNormMat` all preserve Hermitian symmetry;
3. Every 3-point Wilson loop `G_{ij} G_{jk} G_{ki}` is strictly invariant under all
   diagonal unit-modulus node phase rotations, and explicit opposite-sign Hermitian states
   `loopWitnessGPos` (`Im(G 0 1) = +1 > 0`) and `loopWitnessGNeg` (`Im(G 0 1) = -1 < 0`)
   produce the exact same Wilson-loop tensor (so no Wilson-loop-only classifier can
   separate them). -/
theorem triangle_covariance :
    (∀ {n : ℕ} (G : Fin n → Fin n → ℂ) (d : Fin n → ℂ) (M : Fin n → Fin n → ℝ)
      (deg : Fin n → ℝ) (c0 α ε mCount : ℝ),
      (∀ k : Fin n, Complex.normSq (d k) = 1) →
      (∀ i j : Fin n, triProd (matGauge d G) deg i j = matGauge d (triProd G deg) i j) ∧
      (∀ k : Fin n, emDeg c0 (matGauge d G) k = emDeg c0 G k) ∧
      (∀ i j : Fin n,
        emMaskedStep M α deg (matGauge d G) i j = matGauge d (emMaskedStep M α deg G) i j) ∧
      rmsScaleDenom ε mCount (matGauge d (emMaskedStep M α deg G)) =
        rmsScaleDenom ε mCount (emMaskedStep M α deg G) ∧
      (∀ i j : Fin n,
        rmsNormMat ε mCount (emMaskedStep M α deg (matGauge d G)) i j =
          matGauge d (rmsNormMat ε mCount (emMaskedStep M α deg G)) i j)) ∧
    (∀ {n : ℕ} (G : Fin n → Fin n → ℂ) (M : Fin n → Fin n → ℝ)
      (deg : Fin n → ℝ) (α s ε mCount : ℝ),
      (∀ i j : Fin n, G j i = starRingEnd ℂ (G i j)) →
      (∀ i j : Fin n, M j i = M i j) →
      (∀ i j : Fin n, triProd G deg j i = starRingEnd ℂ (triProd G deg i j)) ∧
      (∀ i j : Fin n,
        emMaskedStep M α deg G j i = starRingEnd ℂ (emMaskedStep M α deg G i j)) ∧
      (∀ i j : Fin n,
        (s : ℂ) * G j i = starRingEnd ℂ ((s : ℂ) * G i j)) ∧
      (∀ i j : Fin n,
        rmsNormMat ε mCount (emMaskedStep M α deg G) j i =
          starRingEnd ℂ (rmsNormMat ε mCount (emMaskedStep M α deg G) i j))) ∧
    ((∀ {n : ℕ} (G : Fin n → Fin n → ℂ) (d : Fin n → ℂ),
        (∀ k : Fin n, Complex.normSq (d k) = 1) →
        ∀ i j k : Fin n, wilsonLoops3 (matGauge d G) i j k = wilsonLoops3 G i j k) ∧
      (∀ i j : Fin 3, loopWitnessGPos j i = starRingEnd ℂ (loopWitnessGPos i j)) ∧
      (∀ i j : Fin 3, loopWitnessGNeg j i = starRingEnd ℂ (loopWitnessGNeg i j)) ∧
      (loopWitnessGPos 0 1).im = 1 ∧ (loopWitnessGNeg 0 1).im = -1 ∧
      0 < (loopWitnessGPos 0 1).im ∧ (loopWitnessGNeg 0 1).im < 0 ∧
      wilsonLoops3 loopWitnessGPos = wilsonLoops3 loopWitnessGNeg ∧
      ∀ {β : Type*} (F : (Fin 3 → Fin 3 → Fin 3 → ℂ) → β),
        F (wilsonLoops3 loopWitnessGPos) = F (wilsonLoops3 loopWitnessGNeg)) := by
  have hloop_inv : ∀ {n : ℕ} (G : Fin n → Fin n → ℂ) (d : Fin n → ℂ),
      (∀ k : Fin n, Complex.normSq (d k) = 1) →
      ∀ i j k : Fin n, wilsonLoops3 (matGauge d G) i j k = wilsonLoops3 G i j k := by
    intro n G d hd i j k
    unfold wilsonLoops3 matGauge
    have hi := mul_conj_eq_one (hd i)
    have hj := mul_conj_eq_one (hd j)
    have hk := mul_conj_eq_one (hd k)
    calc starRingEnd ℂ (d i) * G i j * d j * (starRingEnd ℂ (d j) * G j k * d k) *
            (starRingEnd ℂ (d k) * G k i * d i)
        = (d i * starRingEnd ℂ (d i)) * (d j * starRingEnd ℂ (d j)) *
            (d k * starRingEnd ℂ (d k)) * (G i j * G j k * G k i) := by ring
      _ = G i j * G j k * G k i := by rw [hi, hj, hk, one_mul, one_mul, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro n G d M deg c0 α ε mCount hd
    have htri : ∀ i j : Fin n, triProd (matGauge d G) deg i j = matGauge d (triProd G deg) i j := by
      intro i j
      unfold triProd matGauge
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := mul_conj_eq_one (hd k)
      calc starRingEnd ℂ (d i) * G i k * d k * ((deg k)⁻¹ : ℂ) *
              (starRingEnd ℂ (d k) * G k j * d j)
          = (d k * starRingEnd ℂ (d k)) *
              (starRingEnd ℂ (d i) * (G i k * ((deg k)⁻¹ : ℂ) * G k j) * d j) := by ring
        _ = starRingEnd ℂ (d i) * (G i k * ((deg k)⁻¹ : ℂ) * G k j) * d j := by rw [hk, one_mul]
    have hdeg : ∀ k : Fin n, emDeg c0 (matGauge d G) k = emDeg c0 G k := by
      intro k
      have hsum_eq : (∑ j : Fin n, ‖matGauge d G k j‖) = ∑ j : Fin n, ‖G k j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold matGauge
        have hdk : ‖starRingEnd ℂ (d k)‖ = 1 := by
          rw [norm_conj_eq, Complex.norm_def, hd k, Real.sqrt_one]
        have hdj : ‖d j‖ = 1 := by
          rw [Complex.norm_def, hd j, Real.sqrt_one]
        rw [Complex.norm_mul, Complex.norm_mul, hdk, hdj, one_mul, mul_one]
      unfold emDeg
      rw [hsum_eq]
    have hstep : ∀ i j : Fin n,
        emMaskedStep M α deg (matGauge d G) i j = matGauge d (emMaskedStep M α deg G) i j := by
      intro i j
      unfold emMaskedStep
      rw [htri i j]
      unfold matGauge
      ring
    have hrms_eq : ∀ H : Fin n → Fin n → ℂ,
        rmsScaleDenom ε mCount (matGauge d H) = rmsScaleDenom ε mCount H := by
      intro H
      have hsum_eq :
          (∑ i : Fin n, ∑ j : Fin n, Complex.normSq (matGauge d H i j)) =
            ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (H i j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        unfold matGauge
        rw [Complex.normSq_mul, Complex.normSq_mul, normSq_conj, hd i, hd j, one_mul, mul_one]
      unfold rmsScaleDenom
      rw [hsum_eq]
    refine ⟨htri, hdeg, hstep, hrms_eq (emMaskedStep M α deg G), ?_⟩
    intro i j
    have hmat_eq : emMaskedStep M α deg (matGauge d G) = matGauge d (emMaskedStep M α deg G) := by
      funext a b
      exact hstep a b
    unfold rmsNormMat
    rw [hmat_eq, hrms_eq (emMaskedStep M α deg G)]
    unfold matGauge
    ring
  · intro n G M deg α s ε mCount hG hM
    have htri_h : ∀ i j : Fin n, triProd G deg j i = starRingEnd ℂ (triProd G deg i j) := by
      intro i j
      unfold triProd
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, ← hG i k, ← hG k j, ← Complex.ofReal_inv, Complex.conj_ofReal]
      ring
    have hstep_h : ∀ i j : Fin n,
        emMaskedStep M α deg G j i = starRingEnd ℂ (emMaskedStep M α deg G i j) := by
      intro i j
      unfold emMaskedStep
      rw [map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, hM i j,
        ← hG i j, ← htri_h i j]
    have hscale_h : ∀ (r : ℝ) (H : Fin n → Fin n → ℂ),
        (∀ i j : Fin n, H j i = starRingEnd ℂ (H i j)) →
        ∀ i j : Fin n, (r : ℂ) * H j i = starRingEnd ℂ ((r : ℂ) * H i j) := by
      intro r H hH i j
      rw [map_mul, Complex.conj_ofReal, hH i j]
    refine ⟨htri_h, hstep_h, hscale_h s G hG, ?_⟩
    intro i j
    unfold rmsNormMat
    exact hscale_h (rmsScaleDenom ε mCount (emMaskedStep M α deg G))⁻¹
      (emMaskedStep M α deg G) hstep_h i j
  · have hd_flip : ∀ k : Fin 3, Complex.normSq (loopWitnessFlip k) = 1 := by
      intro k
      unfold loopWitnessFlip
      by_cases hk : k = 1
      · rw [ite_eq_left hk, Complex.normSq_apply, Complex.neg_re, Complex.neg_im,
          Complex.one_re, Complex.one_im]
        norm_num
      · rw [ite_eq_right hk]
        exact Complex.normSq_one
    have hGpos_h : ∀ i j : Fin 3,
        loopWitnessGPos j i = starRingEnd ℂ (loopWitnessGPos i j) := by
      intro i j
      unfold loopWitnessGPos
      rw [map_mul, conj_conj, mul_comm]
    have hGneg_h : ∀ i j : Fin 3,
        loopWitnessGNeg j i = starRingEnd ℂ (loopWitnessGNeg i j) := by
      intro i j
      unfold loopWitnessGNeg matGauge
      rw [map_mul, map_mul, conj_conj, ← hGpos_h i j]
      ring
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hpos01 : loopWitnessGPos 0 1 = Complex.I := by
      unfold loopWitnessGPos loopWitnessZPos
      rw [ite_eq_right h01, ite_eq_left rfl, map_one, one_mul]
    have hneg01 : loopWitnessGNeg 0 1 = -Complex.I := by
      unfold loopWitnessGNeg matGauge loopWitnessFlip
      rw [hpos01, ite_eq_right h01, ite_eq_left rfl, map_one]
      ring
    have hpos_im : (loopWitnessGPos 0 1).im = 1 := by rw [hpos01, Complex.I_im]
    have hneg_im : (loopWitnessGNeg 0 1).im = -1 := by rw [hneg01, Complex.neg_im, Complex.I_im]
    have hloops_eq : wilsonLoops3 loopWitnessGPos = wilsonLoops3 loopWitnessGNeg := by
      funext i j k
      exact (hloop_inv loopWitnessGPos loopWitnessFlip hd_flip i j k).symm
    refine ⟨hloop_inv, hGpos_h, hGneg_h, hpos_im, hneg_im,
      by rw [hpos_im]; norm_num, by rw [hneg_im]; norm_num, hloops_eq, ?_⟩
    intro _ F
    rw [hloops_eq]

/-! ## Section 7: Theorem `20-K` (`integer_gate_certificates`) -/

/-- Exact mathematical binomial coefficient defined by Pascal's recurrence. -/
def binom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Exact integer upper tail sum for `Binom(64, 4/5)` (common denominator `5^64`). -/
def upperBinom64 (k : ℕ) : ℕ :=
  ∑ j : Fin (65 - k), binom 64 (k + j.val) * 4 ^ (k + j.val)

/-- Exact integer lower tail sum for `Binom(64, 4/5)` (common denominator `5^64`). -/
def lowerBinom64 (k : ℕ) : ℕ :=
  ∑ j : Fin (k + 1), binom 64 j.val * 4 ^ j.val

/-- Exact integer two-sided McNemar pass predicate (`w ≥ l`, `w + l ≤ 64`, `|w - l| ≥ 8`,
`2 * 2^(-(w+l)) * ∑_{i=0}^l C(w+l, i) ≤ 1/600`). -/
def mcnemarPass (w l : ℕ) : Prop :=
  l ≤ w ∧ w + l ≤ 64 ∧ l + 8 ≤ w ∧
  1200 * (∑ i : Fin (l + 1), binom (w + l) i.val) ≤ 2 ^ (w + l)

/-- Locked Stage 20 §5 McNemar minimum majority-win threshold table for minority `l = 0..19`. -/
def mcnemarThresh (l : Fin 20) : ℕ :=
  match l.val with
  | 0 => 11 | 1 => 14 | 2 => 16 | 3 => 18 | 4 => 20
  | 5 => 22 | 6 => 24 | 7 => 26 | 8 => 28 | 9 => 29
  | 10 => 31 | 11 => 33 | 12 => 34 | 13 => 36 | 14 => 38
  | 15 => 39 | 16 => 41 | 17 => 42 | 18 => 44 | _ => 45

/-- Exact integer one-sided DIR pass predicate (`48 ≤ f ≤ 64`, `y2 ≤ f`, `Y₂ - Yrev ≥ 16`,
`2^(-f) * ∑_{i=y2}^f C(f, i) ≤ 1/600`). -/
def dirPass (f y2 : ℕ) : Prop :=
  48 ≤ f ∧ f ≤ 64 ∧ y2 ≤ f ∧ f + 16 ≤ 2 * y2 ∧
  600 * (∑ i : Fin (f + 1 - y2), binom f (y2 + i.val)) ≤ 2 ^ f

/-- Locked Stage 20 §5 DIR minimum `Y₂` threshold table for `f = 48..64`. -/
def dirThresh (k : Fin 17) : ℕ :=
  match k.val with
  | 0 => 35 | 1 => 36 | 2 => 36 | 3 => 37 | 4 => 37
  | 5 => 38 | 6 => 39 | 7 => 39 | 8 => 40 | 9 => 40
  | 10 => 41 | 11 => 42 | 12 => 42 | 13 => 43 | 14 => 43
  | 15 => 44 | _ => 45

private def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sumRange f m + f m

private lemma sumRange_eq_fin_sum (f : ℕ → ℕ) :
    ∀ m : ℕ, sumRange f m = ∑ i : Fin m, f i.val
  | 0 => rfl
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    unfold sumRange
    rw [sumRange_eq_fin_sum f m]
    rfl

private lemma sumRange_congr {f g : ℕ → ℕ} :
    ∀ (m : ℕ), (∀ i : ℕ, i < m → f i = g i) → sumRange f m = sumRange g m
  | 0, _ => rfl
  | m + 1, h => by
    unfold sumRange
    rw [sumRange_congr m (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private lemma sumRange_succ_shift (f : ℕ → ℕ) :
    ∀ m : ℕ, sumRange f (m + 1) = f 0 + sumRange (fun i => f (i + 1)) m
  | 0 => by change (0 + f 0) = f 0 + 0; omega
  | m + 1 => by
    have ih := sumRange_succ_shift f m
    change sumRange f (m + 1) + f (m + 1) = f 0 + (sumRange (fun i => f (i + 1)) m + f (m + 1))
    omega

private lemma sumRange_add (f g : ℕ → ℕ) :
    ∀ m : ℕ, sumRange (fun i => f i + g i) m = sumRange f m + sumRange g m
  | 0 => rfl
  | m + 1 => by
    have ih := sumRange_add f g m
    unfold sumRange
    omega

private lemma sumRange_split (f : ℕ → ℕ) (a : ℕ) :
    ∀ b : ℕ, sumRange f (a + b) = sumRange f a + sumRange (fun i => f (a + i)) b
  | 0 => by change sumRange f a = sumRange f a + 0; omega
  | b + 1 => by
    have ih := sumRange_split f a b
    have hadd : a + (b + 1) = (a + b) + 1 := by omega
    rw [hadd]
    change sumRange f (a + b) + f (a + b) =
      sumRange f a + (sumRange (fun i => f (a + i)) b + f (a + b))
    omega

private lemma binom_eq_zero_of_lt : ∀ (n k : ℕ), n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    unfold binom
    rw [binom_eq_zero_of_lt n k (by omega), binom_eq_zero_of_lt n (k + 1) (by omega)]

private lemma sumRange_binom : ∀ n : ℕ, sumRange (binom n) (n + 1) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [sumRange_succ_shift]
    have h0 : binom (n + 1) 0 = 1 := rfl
    rw [h0]
    have hrec : sumRange (fun k => binom (n + 1) (k + 1)) (n + 1) =
        sumRange (binom n) (n + 1) + sumRange (fun k => binom n (k + 1)) (n + 1) := by
      have h1 : ∀ k : ℕ, binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := fun _ => rfl
      rw [sumRange_congr (n + 1) (fun k _ => h1 k), sumRange_add]
    have htail : sumRange (fun k => binom n (k + 1)) (n + 1) =
        sumRange (fun k => binom n (k + 1)) n := by
      change sumRange (fun k => binom n (k + 1)) n + binom n (n + 1) =
        sumRange (fun k => binom n (k + 1)) n
      rw [binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n), Nat.add_zero]
    have hshift : 1 + sumRange (fun k => binom n (k + 1)) n = sumRange (binom n) (n + 1) := by
      have hbn0 : binom n 0 = 1 := by cases n <;> rfl
      rw [sumRange_succ_shift, hbn0]
    have ih := sumRange_binom n
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    omega

private def listGet0 : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGet0 xs k

private def addAdjacent : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x + y) :: addAdjacent (y :: rest)

private def nextPascalRow (r : List ℕ) : List ℕ :=
  1 :: addAdjacent r

private def pascalRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => nextPascalRow (pascalRow n)

private lemma length_addAdjacent : ∀ r : List ℕ, (addAdjacent r).length = r.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => by
    unfold addAdjacent
    simp only [List.length_cons]
    rw [length_addAdjacent (y :: rest)]
    rfl

private lemma length_pascalRow : ∀ n : ℕ, (pascalRow n).length = n + 1
  | 0 => rfl
  | n + 1 => by
    unfold pascalRow nextPascalRow
    simp only [List.length_cons]
    rw [length_addAdjacent, length_pascalRow n]

private lemma listGet0_addAdjacent :
    ∀ (r : List ℕ) (k : ℕ), listGet0 (addAdjacent r) k = listGet0 r k + listGet0 r (k + 1)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | [_], 0 => rfl
  | [_], _ + 1 => rfl
  | _ :: _ :: _, 0 => rfl
  | _ :: y :: rest, k + 1 => listGet0_addAdjacent (y :: rest) k

private lemma listGet0_pascalRow : ∀ (n k : ℕ), listGet0 (pascalRow n) k = binom n k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => by
    unfold pascalRow nextPascalRow
    change listGet0 (addAdjacent (pascalRow n)) k = binom n k + binom n (k + 1)
    rw [listGet0_addAdjacent, listGet0_pascalRow n k, listGet0_pascalRow n (k + 1)]

private def prefixSumsAux (acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => let s := acc + x; s :: prefixSumsAux s xs

private def prefixSums (r : List ℕ) : List ℕ :=
  prefixSumsAux 0 r

private def walkPow4 (lo hi : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | _, _, [] => 0
  | j, p4, c :: cs =>
    (if lo ≤ j ∧ j ≤ hi then c * p4 else 0) + walkPow4 lo hi (j + 1) (p4 * 4) cs

private lemma walkPow4_eq (lo hi : ℕ) :
    ∀ (r : List ℕ) (j : ℕ),
      walkPow4 lo hi j (4 ^ j) r =
        sumRange (fun t => if lo ≤ j + t ∧ j + t ≤ hi then listGet0 r t * 4 ^ (j + t) else 0) r.length
  | [], _ => rfl
  | c :: cs, j => by
    unfold walkPow4
    have hpow : 4 ^ j * 4 = 4 ^ (j + 1) := (pow_succ 4 j).symm
    rw [hpow, walkPow4_eq lo hi cs (j + 1)]
    simp only [List.length_cons]
    rw [sumRange_succ_shift]
    apply congrArg (fun s => (if lo ≤ j ∧ j ≤ hi then c * 4 ^ j else 0) + s)
    refine sumRange_congr cs.length fun t _ => ?_
    have hadd : j + 1 + t = j + (t + 1) := by omega
    rw [hadd]
    rfl

private lemma sumRange_zero : ∀ m : ℕ, sumRange (fun _ => 0) m = 0
  | 0 => rfl
  | m + 1 => by
    unfold sumRange
    rw [sumRange_zero m]

private lemma upperBinom64_eq_walkPow4 (k : ℕ) (hk : k ≤ 64) :
    upperBinom64 k = walkPow4 k 64 0 1 (pascalRow 64) := by
  have hwalk := walkPow4_eq k 64 (pascalRow 64) 0
  rw [length_pascalRow 64] at hwalk
  change walkPow4 k 64 0 1 (pascalRow 64) = _ at hwalk
  rw [hwalk]
  have hsplit := sumRange_split
    (fun t => if k ≤ 0 + t ∧ 0 + t ≤ 64 then listGet0 (pascalRow 64) t * 4 ^ (0 + t) else 0)
    k (65 - k)
  have h65 : k + (65 - k) = 65 := by omega
  rw [h65] at hsplit
  rw [hsplit]
  have hlo0 : sumRange
      (fun t => if k ≤ 0 + t ∧ 0 + t ≤ 64 then listGet0 (pascalRow 64) t * 4 ^ (0 + t) else 0) k = 0 := by
    exact Eq.trans
      (sumRange_congr k fun t ht => by
        rw [ite_eq_right (by omega : ¬ (k ≤ 0 + t ∧ 0 + t ≤ 64))])
      (sumRange_zero k)
  rw [hlo0, Nat.zero_add]
  unfold upperBinom64
  rw [← sumRange_eq_fin_sum (fun j => binom 64 (k + j) * 4 ^ (k + j))]
  refine sumRange_congr (65 - k) fun t ht => ?_
  have h0t : 0 + (k + t) = k + t := by omega
  rw [h0t, ite_eq_left (by omega : k ≤ k + t ∧ k + t ≤ 64), listGet0_pascalRow]

private lemma lowerBinom64_eq_walkPow4 (k : ℕ) (hk : k ≤ 64) :
    lowerBinom64 k = walkPow4 0 k 0 1 (pascalRow 64) := by
  have hwalk := walkPow4_eq 0 k (pascalRow 64) 0
  rw [length_pascalRow 64] at hwalk
  change walkPow4 0 k 0 1 (pascalRow 64) = _ at hwalk
  rw [hwalk]
  have hsplit := sumRange_split
    (fun t => if 0 ≤ 0 + t ∧ 0 + t ≤ k then listGet0 (pascalRow 64) t * 4 ^ (0 + t) else 0)
    (k + 1) (64 - k)
  have h65 : (k + 1) + (64 - k) = 65 := by omega
  rw [h65] at hsplit
  rw [hsplit]
  have hhi0 : sumRange
      (fun t => if 0 ≤ 0 + (k + 1 + t) ∧ 0 + (k + 1 + t) ≤ k then
        listGet0 (pascalRow 64) (k + 1 + t) * 4 ^ (0 + (k + 1 + t)) else 0) (64 - k) = 0 := by
    exact Eq.trans
      (sumRange_congr (64 - k) fun t _ => by
        rw [ite_eq_right (by omega : ¬ (0 ≤ 0 + (k + 1 + t) ∧ 0 + (k + 1 + t) ≤ k))])
      (sumRange_zero (64 - k))
  rw [hhi0, Nat.add_zero]
  unfold lowerBinom64
  rw [← sumRange_eq_fin_sum (fun j => binom 64 j * 4 ^ j)]
  refine sumRange_congr (k + 1) fun t ht => ?_
  have h0t : 0 + t = t := by omega
  rw [h0t, ite_eq_left (by omega : 0 ≤ t ∧ t ≤ k), listGet0_pascalRow]

private def mcnemarThreshNat (l : ℕ) : ℕ :=
  if h : l < 20 then mcnemarThresh ⟨l, h⟩ else 65

private def checkMcNemarWalk (n twoN : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | l, p :: rest =>
    if 2 * l ≤ n then
      (decide (l + 8 ≤ n - l ∧ 1200 * p ≤ twoN) == decide (mcnemarThreshNat l ≤ n - l)) &&
        checkMcNemarWalk n twoN (l + 1) rest
    else true

private def checkDirWalk (f twoF t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | y2, prevPref, p :: rest =>
    (decide (f + 16 ≤ 2 * y2 ∧ 600 * (twoF - prevPref) ≤ twoF) == decide (t ≤ y2)) &&
      checkDirWalk f twoF t (y2 + 1) p rest

private def checkRowN (n : ℕ) (row : List ℕ) : Bool :=
  checkMcNemarWalk n (2 ^ n) 0 (prefixSums row) &&
  (if h : 48 ≤ n ∧ n - 48 < 17 then
    checkDirWalk n (2 ^ n) (dirThresh ⟨n - 48, h.2⟩) 0 0 (prefixSums row)
  else true)

private def checkAllRows : ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => true
  | n, row, steps + 1 =>
    checkRowN n row && checkAllRows (n + 1) (nextPascalRow row) steps

private lemma bool_eq_of_beq {a b : Bool} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private lemma checkMcNemarWalk_sound (n : ℕ) :
    ∀ (r : List ℕ) (l acc : ℕ),
      (∀ t : ℕ, t < r.length → listGet0 r t = binom n (l + t)) →
      acc = sumRange (binom n) l →
      checkMcNemarWalk n (2 ^ n) l (prefixSumsAux acc r) = true →
      ∀ l' : ℕ, l ≤ l' → l' < l + r.length → 2 * l' ≤ n →
        ((l' + 8 ≤ n - l' ∧ 1200 * sumRange (binom n) (l' + 1) ≤ 2 ^ n) ↔
          mcnemarThreshNat l' ≤ n - l')
  | [], _, _, _, _, _, _, hge, hlt, _ => by simp only [List.length_nil] at hlt; omega
  | c :: cs, l, acc, hr, hacc, hchk, l', hge, hlt, h2l => by
    change checkMcNemarWalk n (2 ^ n) l ((acc + c) :: prefixSumsAux (acc + c) cs) = true at hchk
    unfold checkMcNemarWalk at hchk
    have h2l0 : 2 * l ≤ n := by omega
    rw [ite_eq_left h2l0] at hchk
    have hsplit := Bool.and_eq_true_iff.mp hchk
    have hc : c = binom n l := hr 0 (Nat.zero_lt_succ cs.length)
    have hacc_next : acc + c = sumRange (binom n) (l + 1) := by
      rw [hacc, hc]
      rfl
    by_cases hll' : l' = l
    · rw [hll']
      have hbeq : decide (l + 8 ≤ n - l ∧ 1200 * (acc + c) ≤ 2 ^ n) =
          decide (mcnemarThreshNat l ≤ n - l) := bool_eq_of_beq hsplit.1
      rw [hacc_next] at hbeq
      constructor
      · intro hp
        have h1 : decide (l + 8 ≤ n - l ∧ 1200 * sumRange (binom n) (l + 1) ≤ 2 ^ n) = true :=
          decide_eq_true hp
        rw [hbeq] at h1
        exact of_decide_eq_true h1
      · intro hp
        have h1 : decide (mcnemarThreshNat l ≤ n - l) = true := decide_eq_true hp
        rw [← hbeq] at h1
        exact of_decide_eq_true h1
    · have hlt' : l' < (l + 1) + cs.length := by simp only [List.length_cons] at hlt; omega
      have hcs : ∀ t : ℕ, t < cs.length → listGet0 cs t = binom n ((l + 1) + t) := by
        intro t ht
        have ht' := hr (t + 1) (by simp only [List.length_cons]; omega)
        have hadd : l + (t + 1) = (l + 1) + t := by omega
        rw [hadd] at ht'
        exact ht'
      exact checkMcNemarWalk_sound n cs (l + 1) (acc + c) hcs hacc_next hsplit.2
        l' (by omega) hlt' h2l

private lemma checkDirWalk_sound (f t : ℕ) :
    ∀ (r : List ℕ) (y2 acc : ℕ),
      (∀ j : ℕ, j < r.length → listGet0 r j = binom f (y2 + j)) →
      acc = sumRange (binom f) y2 →
      checkDirWalk f (2 ^ f) t y2 acc (prefixSumsAux acc r) = true →
      ∀ y : ℕ, y2 ≤ y → y < y2 + r.length → y ≤ f →
        ((f + 16 ≤ 2 * y ∧ 600 * sumRange (fun i => binom f (y + i)) (f + 1 - y) ≤ 2 ^ f) ↔
          t ≤ y)
  | [], _, _, _, _, _, _, hge, hlt, _ => by simp only [List.length_nil] at hlt; omega
  | c :: cs, y2, acc, hr, hacc, hchk, y, hge, hlt, hyf => by
    change checkDirWalk f (2 ^ f) t y2 acc ((acc + c) :: prefixSumsAux (acc + c) cs) = true at hchk
    unfold checkDirWalk at hchk
    have hsplit := Bool.and_eq_true_iff.mp hchk
    have hc : c = binom f y2 := hr 0 (Nat.zero_lt_succ cs.length)
    have hacc_next : acc + c = sumRange (binom f) (y2 + 1) := by
      rw [hacc, hc]
      rfl
    by_cases hyy2 : y = y2
    · subst hyy2
      have htail_eq : 2 ^ f - acc = sumRange (fun i => binom f (y + i)) (f + 1 - y) := by
        have htot := sumRange_binom f
        have hsp := sumRange_split (binom f) y (f + 1 - y)
        have hf1 : y + (f + 1 - y) = f + 1 := by omega
        rw [hf1, htot] at hsp
        rw [hacc]
        omega
      have hbeq : decide (f + 16 ≤ 2 * y ∧ 600 * (2 ^ f - acc) ≤ 2 ^ f) = decide (t ≤ y) :=
        bool_eq_of_beq hsplit.1
      rw [htail_eq] at hbeq
      constructor
      · intro hp
        have h1 : decide (f + 16 ≤ 2 * y ∧
            600 * sumRange (fun i => binom f (y + i)) (f + 1 - y) ≤ 2 ^ f) = true :=
          decide_eq_true hp
        rw [hbeq] at h1
        exact of_decide_eq_true h1
      · intro hp
        have h1 : decide (t ≤ y) = true := decide_eq_true hp
        rw [← hbeq] at h1
        exact of_decide_eq_true h1
    · have hlt' : y < (y2 + 1) + cs.length := by simp only [List.length_cons] at hlt; omega
      have hcs : ∀ j : ℕ, j < cs.length → listGet0 cs j = binom f ((y2 + 1) + j) := by
        intro j hj
        have hj' := hr (j + 1) (by simp only [List.length_cons]; omega)
        have hadd : y2 + (j + 1) = (y2 + 1) + j := by omega
        rw [hadd] at hj'
        exact hj'
      exact checkDirWalk_sound f t cs (y2 + 1) (acc + c) hcs hacc_next hsplit.2
        y (by omega) hlt' hyf

private lemma checkAllRows_sound :
    ∀ (steps n : ℕ),
      checkAllRows n (pascalRow n) steps = true →
      ∀ m : ℕ, n ≤ m → m < n + steps → checkRowN m (pascalRow m) = true
  | 0, _, _, _, hge, hlt => by omega
  | steps + 1, n, hchk, m, hge, hlt => by
    unfold checkAllRows at hchk
    have hsplit := Bool.and_eq_true_iff.mp hchk
    by_cases hmn : m = n
    · subst hmn
      exact hsplit.1
    · exact checkAllRows_sound steps (n + 1) hsplit.2 m (by omega) (by omega)

private lemma checkAllRows_65_true : checkAllRows 0 [1] 65 = true := by
  decide

private lemma binom64_bounds_true :
    600 * walkPow4 61 64 0 1 (pascalRow 64) ≤ 5 ^ 64 ∧
    5 ^ 64 < 600 * walkPow4 60 64 0 1 (pascalRow 64) ∧
    600 * walkPow4 0 40 0 1 (pascalRow 64) ≤ 5 ^ 64 ∧
    5 ^ 64 < 600 * walkPow4 0 41 0 1 (pascalRow 64) := by
  decide

/-- **Theorem 20-K (`integer_gate_certificates`)**:
Exact float-free integer certificates for the Stage 20 §5 locked statistical family (`α = 1/600`):
1. `Binom(64, 4/5)` exact upper boundary `60 / 61` (`600 * tail(61) ≤ 5^64 < 600 * tail(60)`)
   and exact lower boundary `40 / 41` (`600 * lower(40) ≤ 5^64 < 600 * lower(41)`);
2. Exact McNemar `11:0` pass vs `10:0` fail, plus complete threshold characterization for
   every feasible pair `(w, l)` with `l ≤ w` and `w + l ≤ 64`: for `l < 20`,
   `mcnemarPass w l ↔ mcnemarThresh ⟨l, hl⟩ ≤ w`, and for `l ≥ 20`, `¬ mcnemarPass w l`;
3. Exact DIR threshold characterization for every `k : Fin 17` (`f = 48 + k`) and every
   `y2 ≤ f`: `dirPass f y2 ↔ dirThresh k ≤ y2`, witnessing both pass at `dirThresh k`
   and failure at `dirThresh k - 1`. -/
theorem integer_gate_certificates :
    (600 * upperBinom64 61 ≤ 5 ^ 64 ∧ 5 ^ 64 < 600 * upperBinom64 60 ∧
      600 * lowerBinom64 40 ≤ 5 ^ 64 ∧ 5 ^ 64 < 600 * lowerBinom64 41) ∧
    (mcnemarPass 11 0 ∧ ¬ mcnemarPass 10 0 ∧
      (∀ (w l : ℕ), l ≤ w → w + l ≤ 64 →
        (∀ hl : l < 20, mcnemarPass w l ↔ mcnemarThresh ⟨l, hl⟩ ≤ w) ∧
        (20 ≤ l → ¬ mcnemarPass w l)) ∧
      (∀ l : Fin 20, mcnemarPass (mcnemarThresh l) l.val ∧ ¬ mcnemarPass (mcnemarThresh l - 1) l.val)) ∧
    ((∀ (k : Fin 17) (y2 : ℕ), y2 ≤ 48 + k.val →
        (dirPass (48 + k.val) y2 ↔ dirThresh k ≤ y2)) ∧
      (∀ k : Fin 17, dirPass (48 + k.val) (dirThresh k) ∧ ¬ dirPass (48 + k.val) (dirThresh k - 1))) := by
  have hall : ∀ n : ℕ, n ≤ 64 → checkRowN n (pascalRow n) = true := fun n hn =>
    checkAllRows_sound 65 0 checkAllRows_65_true n (Nat.zero_le n) (by omega)
  have hmc_all : ∀ (w l : ℕ), l ≤ w → w + l ≤ 64 →
      (mcnemarPass w l ↔ mcnemarThreshNat l ≤ w) := by
    intro w l hlw hwl
    have hrow := hall (w + l) hwl
    unfold checkRowN at hrow
    have hmc := (Bool.and_eq_true_iff.mp hrow).1
    have hsound := checkMcNemarWalk_sound (w + l) (pascalRow (w + l)) 0 0
      (fun t _ => by rw [Nat.zero_add, listGet0_pascalRow])
      rfl hmc l (Nat.zero_le l)
      (by rw [Nat.zero_add, length_pascalRow]; omega) (by omega)
    have hsub : (w + l) - l = w := by omega
    rw [hsub] at hsound
    unfold mcnemarPass
    rw [← sumRange_eq_fin_sum (binom (w + l))]
    constructor
    · rintro ⟨_, _, h8, htail⟩
      exact hsound.mp ⟨h8, htail⟩
    · intro hth
      obtain ⟨h8, htail⟩ := hsound.mpr hth
      exact ⟨hlw, hwl, h8, htail⟩
  have hdir_all : ∀ (k : Fin 17) (y2 : ℕ), y2 ≤ 48 + k.val →
      (dirPass (48 + k.val) y2 ↔ dirThresh k ≤ y2) := by
    intro k y2 hy
    have hf64 : 48 + k.val ≤ 64 := by have := k.isLt; omega
    have hrow := hall (48 + k.val) hf64
    unfold checkRowN at hrow
    have hdir := (Bool.and_eq_true_iff.mp hrow).2
    have hcond : 48 ≤ 48 + k.val ∧ (48 + k.val) - 48 < 17 := by
      have := k.isLt; omega
    rw [dite_eq_left hcond] at hdir
    have hidx : (⟨(48 + k.val) - 48, hcond.2⟩ : Fin 17) = k :=
      Fin.ext (show (48 + k.val) - 48 = k.val by omega)
    rw [hidx] at hdir
    have hsound := checkDirWalk_sound (48 + k.val) (dirThresh k) (pascalRow (48 + k.val)) 0 0
      (fun j _ => by rw [Nat.zero_add, listGet0_pascalRow])
      rfl hdir y2 (Nat.zero_le y2)
      (by rw [Nat.zero_add, length_pascalRow]; omega) hy
    unfold dirPass
    rw [← sumRange_eq_fin_sum (fun i => binom (48 + k.val) (y2 + i))]
    constructor
    · rintro ⟨_, _, _, h16, htail⟩
      exact hsound.mp ⟨h16, htail⟩
    · intro hth
      obtain ⟨h16, htail⟩ := hsound.mpr hth
      exact ⟨by omega, hf64, hy, h16, htail⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases binom64_bounds_true with ⟨h61, h60, h40, h41⟩
    rw [upperBinom64_eq_walkPow4 61 (by decide), upperBinom64_eq_walkPow4 60 (by decide),
      lowerBinom64_eq_walkPow4 40 (by decide), lowerBinom64_eq_walkPow4 41 (by decide)]
    exact ⟨h61, h60, h40, h41⟩
  · have h11 : mcnemarPass 11 0 := (hmc_all 11 0 (by omega) (by omega)).mpr (by decide)
    have h10 : ¬ mcnemarPass 10 0 := by
      rw [hmc_all 10 0 (by omega) (by omega)]
      decide
    refine ⟨h11, h10, ?_, ?_⟩
    · intro w l hlw hwl
      refine ⟨?_, ?_⟩
      · intro hl
        have h := hmc_all w l hlw hwl
        unfold mcnemarThreshNat at h
        rw [dite_eq_left hl] at h
        exact h
      · intro hl20
        have h := hmc_all w l hlw hwl
        unfold mcnemarThreshNat at h
        rw [dite_eq_right (by omega : ¬ l < 20)] at h
        rw [h]
        omega
    · intro l
      have hfeas : l.val ≤ mcnemarThresh l ∧ mcnemarThresh l + l.val ≤ 64 ∧ 0 < mcnemarThresh l := by
        fin_cases l <;> decide
      have hl_eta : (⟨l.val, l.isLt⟩ : Fin 20) = l := Fin.ext rfl
      have hpass : mcnemarPass (mcnemarThresh l) l.val := by
        have h := hmc_all (mcnemarThresh l) l.val hfeas.1 hfeas.2.1
        unfold mcnemarThreshNat at h
        rw [dite_eq_left l.isLt, hl_eta] at h
        exact h.mpr le_rfl
      have hfail : ¬ mcnemarPass (mcnemarThresh l - 1) l.val := by
        by_cases hle : l.val ≤ mcnemarThresh l - 1
        · have h := hmc_all (mcnemarThresh l - 1) l.val hle (by omega)
          unfold mcnemarThreshNat at h
          rw [dite_eq_left l.isLt, hl_eta] at h
          rw [h]
          omega
        · intro hp
          exact hle hp.1
      exact ⟨hpass, hfail⟩
  · refine ⟨hdir_all, ?_⟩
    intro k
    have hfeas : dirThresh k ≤ 48 + k.val ∧ 0 < dirThresh k := by
      fin_cases k <;> decide
    have hpass : dirPass (48 + k.val) (dirThresh k) :=
      (hdir_all k (dirThresh k) hfeas.1).mpr le_rfl
    have hfail : ¬ dirPass (48 + k.val) (dirThresh k - 1) := by
      rw [hdir_all k (dirThresh k - 1) (by omega)]
      omega
    exact ⟨hpass, hfail⟩

/-! ## Strict 1:1 Transitive Kernel Axiom Audit -/

#print axioms c4_exact_power
#print axioms comp_fiber_and_interventions
#print axioms canonical_relabel_conjugate
#print axioms tree_gauge_and_cycle
#print axioms centered_phase_bound
#print axioms triangle_covariance
#print axioms integer_gate_certificates

end Stage20_Locked
