import Tracking
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Book J} {P : Process S X O} {q : X → ℕ → J → K}
variable {a : K} {b t T : ℕ}

noncomputable def advance (b : ℕ) (A B : Board J) : Board J :=
  route A B (dist A B) (min b (dist A B))

omit [Fintype J] in
theorem advance_bounds (b : ℕ) (A B : Board J) :
    dist A (advance b A B)≤b ∧ dist (advance b A B) B≤dist A B-b := by
  let n := dist A B
  let f := route A B n
  have g : Walk A B n f := follows (le_refl _)
  have a1 := bounded_path f g.step (Nat.zero_le (min b n)) (min_le_right _ _)
  have a2 := bounded_path f g.step (min_le_right b n) (le_refl _)
  rw [g.start] at a1
  rw [g.finish] at a2
  change dist A (f (min b n))≤b ∧ dist (f (min b n)) B≤n-b
  constructor <;> omega

noncomputable def pursuit (a : K) (b : ℕ) (u : ℕ → J → K) : ℕ → Board J
  | 0 => ∅
  | t+1 => advance b (pursuit a b u t) (want a u (t+1))

noncomputable def lag (a : K) (b : ℕ) (u : ℕ → J → K) (t : ℕ) :=
  dist (pursuit a b u t) (want a u t)

omit [IsStrictOrderedRing K] in
theorem pursuit_causal (a : K) (ok : SoftEnd P b T q) {i k : X} (s : same P t i k) :
    pursuit a b (q i) t=pursuit a b (q k) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pursuit,pursuit,ih (before s (Nat.le_succ _)),causal_modes a ok s]

omit [IsStrictOrderedRing K] in
theorem progress_lag (a : K) (b : ℕ) (u : ℕ → J → K) (t : ℕ) :
    lag a b u (t+1)=0 ∨ lag a b u (t+1)+b≤
      lag a b u t+dist (want a u t) (want a u (t+1)) := by
  have step := (advance_bounds b (pursuit a b u t) (want a u (t+1))).2
  have via := triangle (pursuit a b u t) (want a u t) (want a u (t+1))
  unfold lag
  rw [pursuit]
  omega

theorem debt_travel (h : RangeOK a) (ok : SoftEnd P b T q) (i : X) (le : t≤T) :
    debt a (q i) t ≤ (b:K)*t := by
  induction t with
  | zero => rw [first_debt h ok];simp
  | succ t ih =>
    have m := progress h ok i le
    have last := ih (by omega)
    have a0 : 0≤a := by have := h.1;linarith
    have pos := mul_nonneg a0 (Nat.cast_nonneg (α:=K)
      (dist (want a (q i) t) (want a (q i) (t+1))))
    push_cast
    linarith

theorem amortized (h : RangeOK a) (ok : SoftEnd P b T q) (i : X) (le : t≤T) :
    a*(lag a b (q i) t : K)+debt a (q i) t ≤
      (1-a)*b*t+a*a*Fintype.card J := by
  have pos : 0≤a := by have := h.1;linarith
  have hi : 0≤1-a := sub_nonneg.mpr h.2
  induction t with
  | zero =>
    have z : lag a b (q i) 0=0 := by
      rw [lag,pursuit,want,init_modes h ok,panel_empty,self_dist]
    rw [z,first_debt h ok]
    simp only [Nat.cast_zero,mul_zero,zero_add]
    exact mul_nonneg (mul_nonneg pos pos) (Nat.cast_nonneg _)
  | succ t ih =>
    rcases progress_lag a b (q i) t with z|move
    · rw [z,Nat.cast_zero,mul_zero,zero_add]
      have g := mul_le_mul_of_nonneg_left (bounded_debt h ok i le) pos
      have r := mul_le_mul_of_nonneg_left (debt_travel h ok i le) hi
      linarith
    · have tr := progress h ok i le
      have last := ih (by omega)
      have m := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=K) |>.mpr move) pos
      rw [Nat.cast_add,Nat.cast_add] at m
      rw [Nat.cast_succ]
      linarith

#print axioms advance_bounds
#print axioms pursuit_causal
#print axioms progress_lag
#print axioms debt_travel
#print axioms amortized
end Reveal
