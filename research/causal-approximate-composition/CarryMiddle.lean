import CarryShift

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n G k i j : ℕ} {a : ℕ → ℕ} {R : ℕ → ℕ → Prop} {g : ℝ}

theorem crossing (x : ℕ → ℝ) (p : x 0 < g/2) (q : g/2 ≤ x k) :
    ∃ i, i+1 ≤ k ∧ x i < g/2 ∧ g/2 ≤ x (i+1) := by
  have v : ∃ j, g/2 ≤ x j := ⟨k,q⟩
  have u := Nat.find_min' v q
  have h := Nat.find_spec v
  have f : ∀ j, j < Nat.find v → ¬ g/2 ≤ x j := fun _ d => Nat.find_min v d
  cases w : Nat.find v with
  | zero =>
    rw [w] at h
    exact (p.not_ge h).elim
  | succ i =>
    rw [w] at f u h
    exact ⟨i,u,lt_of_not_ge (f i (by omega)),h⟩

theorem span_bound (δ : ∀ h, h < k → (a (h+1):ℝ) ≤ a h+g) (s : i ≤ j) (u : j ≤ k) :
    (a j:ℝ) ≤ a i+((j:ℝ)-i)*g := by
  induction j,s using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [Nat.cast_succ]
    linarith [ih (by omega),δ j u]

theorem middle_count (w : Walk n R a 0 k) (p : 0 < g) (v : g ≤ n)
    (δ : ∀ h, h < k → (a (h+1):ℝ) ≤ a h+g) :
    ∃ i j, i ≤ k ∧ j ≤ k ∧ g/2 ≤ (a i:ℝ) ∧ g/2 ≤ n-(a (k-j):ℝ) ∧
      n/g+(i:ℝ)+j ≤ k+3 := by
  obtain ⟨h,d,l,u⟩ := crossing (k := k) (g := g) (fun i => (a i:ℝ))
    (by rw [w.first,Nat.cast_zero];linarith) (by rw [w.done];linarith)
  obtain ⟨z,f,r,c⟩ := crossing (k := k) (g := g) (fun i => (n-(a (k-i):ℝ)))
    (by rw [Nat.sub_zero,w.done];linarith) (by rw [Nat.sub_self,w.first,Nat.cast_zero];linarith)
  have t : h ≤ k-z := by
    by_contra! s
    have y := Nat.cast_le (α := ℝ) |>.mpr (walk_mono w s.le (by omega))
    linarith
  have b := span_bound δ t (Nat.sub_le _ _)
  rw [Nat.cast_sub (by omega)] at b
  have e : n/g ≤ (k:ℝ)-h-z+1 :=
    (div_le_iff₀ p).mpr (by linarith)
  refine ⟨h+1,z+1,d,f,u,c,?_⟩
  push_cast
  linarith

variable {κ e w l r t d : ℝ} {s u : ℕ}

def estimate (n G : ℕ) (κ e l r : ℝ) : ℝ :=
  n/(G:ℝ) + shrinking l G (cushion n κ e G) + shrinking r G (cushion n κ e G)

theorem lattice_count [NeZero n] (p : Paid n κ e G) (f : 0 ≤ κ) (b : 0 < w)
    (l₀ : 0 ≤ l) (r₀ : 0 ≤ r) (l₁ : l < 1) (r₁ : r < 1)
    (hl : Offset l w s) (hr : Offset r w u)
    (W : Walk n (WaitAt n l r t d) a 0 k)
    (x : 0 ≤ t) (y : 0 ≤ d) (A : Lattice n G κ e t d g w) :
    estimate n G κ e l r ≤ (k:ℝ)+s+u+5 := by
  have v : g ≤ n := A.cap.trans (Nat.cast_le.mpr p.cap)
  have δ (i : ℕ) (h : i < k) : (a (i+1):ℝ) ≤ a i+g :=
    A.fit _ _ (Nat.cast_le.mpr (walk_top W h))
      (walk_last_skip W h l₁.le r₁.le y x).1
  obtain ⟨i,j,d',e',z,q,c⟩ := middle_count W A.pos v δ
  let m := ⌈overrun n G g/2⌉₊
  have h : overrun n G g ≤ 2*m := by
    have t' : overrun n G g/2 ≤ (m:ℝ) := Nat.le_ceil _
    linarith
  have m' : (m:ℝ) < overrun n G g/2+1 :=
    Nat.ceil_lt_add_one (div_nonneg (overrun_nonneg A) (by norm_num))
  have L := growth_left W d' l₀ l₁.le r₁.le y x
  have R := growth_right W e' r₀ l₁.le r₁.le y x
  have side₁ : l^i*(1-l)*(g/2) ≤ 1+n*d := by
    have v₁ := mul_le_mul_of_nonneg_left z (mul_nonneg (pow_nonneg l₀ i) (sub_nonneg.mpr l₁.le))
    linarith [mul_nonneg (pow_nonneg l₀ i) (show (0:ℝ) ≤ n*d+1 by positivity)]
  have side₂ : r^j*(1-r)*(g/2) ≤ 1+n*d := by
    have v₂ := mul_le_mul_of_nonneg_left q (mul_nonneg (pow_nonneg r₀ j) (sub_nonneg.mpr r₁.le))
    linarith [mul_nonneg (pow_nonneg r₀ j) (show (0:ℝ) ≤ n*d+1 by positivity)]
  have a₁ := Nat.cast_le (α := ℝ) |>.mpr (pay_endpoint p f A b l₀ l₁ hl h side₁)
  have a₂ := Nat.cast_le (α := ℝ) |>.mpr (pay_endpoint p f A b r₀ r₁ hr h side₂)
  push_cast at a₁ a₂
  unfold estimate
  unfold overrun at m'
  linarith

end Carry

#print axioms Carry.crossing
#print axioms Carry.span_bound
#print axioms Carry.middle_count
#print axioms Carry.lattice_count
