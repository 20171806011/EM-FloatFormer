import Converse

/- Abstract all-cut converse, finite, no limits. The envelopes may arise by
   replacing unretained sensor tapes by fair bits and averaging over projections.
   Each bad path may choose a different witness cut. -/
noncomputable section
namespace LateEvidence

open Finset

variable {X M Y J : Type} [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype M] [Fintype Y] [Fintype J]

theorem envelope_trace (h : Test X) (g : M → Y → Table X) (m : X → M)
    (L : X → Y → ℝ) (p : M → Y → ℝ)
    (hp : ∀ a y, 0 ≤ p a y) (henv : ∀ x y, L x y ≤ p (m x) y) :
    (∑ x, ∑ y, L x y * (corr h (g (m x) y) x)^2) ≤ ∑ a, ∑ y, p a y := by
  calc
    _ ≤ ∑ x : X, ∑ a : M, ∑ y, p a y * (corr h (g a y) x)^2 := by
      apply sum_le_sum
      intro x _
      refine le_trans ?_ (single_le_sum
        (f:=fun a => ∑ y, p a y * (corr h (g a y) x)^2)
        (fun a _ => sum_nonneg fun y _ => mul_nonneg (hp a y) (sq_nonneg _))
        (mem_univ (m x)))
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (henv x y) (sq_nonneg _)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← mul_sum,parseval,mul_one]

theorem low_budget (h : Test X) (g : M → Y → Table X) (m : X → M)
    (L : X → Y → ℝ) (p : M → Y → ℝ)
    (hn : ∀ x y, 0 ≤ L x y) (hm : ∀ x, ∑ y, L x y ≤ 1)
    (hp : ∀ a y, 0 ≤ p a y) (henv : ∀ x y, L x y ≤ p (m x) y) :
    (∑ x, ∑ y, L x y * corr h (g (m x) y) x)^2 ≤ size X * ∑ a, ∑ y, p a y := by
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := fun xy : X × Y => L xy.1 xy.2 * corr h (g (m xy.1) xy.2) xy.1)
    (f := fun xy : X × Y => L xy.1 xy.2)
    (g := fun xy : X × Y => L xy.1 xy.2 * corr h (g (m xy.1) xy.2) xy.1 ^ 2)
    univ (fun _ _ => hn _ _) (fun _ _ => mul_nonneg (hn _ _) (sq_nonneg _))
    (fun _ _ => by simp only [mul_pow]; exact le_of_eq (by ring))
  simp only [Fintype.sum_prod_type] at hc
  apply le_trans hc
  refine mul_le_mul ?_ (envelope_trace h g m L p hp henv)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hn _ _) (sq_nonneg _))
    (positive_size X).le
  refine le_trans (sum_le_sum (s := univ) (fun x _ => hm x)) ?_
  simp [size]

theorem cut_packing (h : Test X) (g : M → Y → Table X) (m : X → M)
    (L : X → Y → ℝ) (p : J → M → Y → ℝ) (δ : ℝ)
    (hn : ∀ x y, 0 ≤ L x y) (hm : ∀ x, ∑ y, L x y ≤ 1)
    (hp : ∀ j a y, 0 ≤ p j a y) (hs : ∀ j a, ∑ y, p j a y ≤ δ)
    (henv : ∀ x y, ∃ j, L x y ≤ p j (m x) y) :
    (∑ x, ∑ y, L x y * corr h (g (m x) y) x)^2 ≤ size X * (size M * (size J * δ)) := by
  let q : M → Y → ℝ := fun a y => ∑ j, p j a y
  have hq : ∀ a y, 0 ≤ q a y := fun _ _ => sum_nonneg fun _ _ => hp _ _ _
  have hL : ∀ x y, L x y ≤ q (m x) y := by
    intro x y
    obtain ⟨j,hj⟩ := henv x y
    exact le_trans hj (single_le_sum (f := fun i => p i (m x) y)
      (fun _ _ => hp _ _ _) (mem_univ j))
  have hsum : ∑ a, ∑ y, q a y ≤ size M * (size J * δ) := by
    calc
      _ ≤ ∑ _ : M, ∑ _ : J, δ := by
        apply sum_le_sum
        intro a _
        unfold q
        rw [sum_comm]
        exact sum_le_sum fun j _ => hs j a
      _ = _ := by simp [size]
  exact le_trans (low_budget h g m L q hn hm hq hL)
    (mul_le_mul_of_nonneg_left hsum (positive_size X).le)

theorem joint_converse (h : Test X) (g : M → Y → Table X) (m : X → M)
    (L H : X → Y → ℝ) (p : J → M → Y → ℝ) (δ s top : ℝ)
    (hn : ∀ x y, 0 ≤ L x y) (hm : ∀ x, ∑ y, L x y ≤ 1)
    (hp : ∀ j a y, 0 ≤ p j a y) (hs : ∀ j a, ∑ y, p j a y ≤ δ)
    (henv : ∀ x y, ∃ j, L x y ≤ p j (m x) y)
    (hH : ∀ x y, 0 ≤ H x y) (htop : ∑ x, ∑ y, H x y ≤ size X * top)
    (hb : size X * s ≤ ∑ x, ∑ y, (L x y + H x y) * corr h (g (m x) y) x)
    (hg : top ≤ s) :
    size X * (s-top)^2 ≤ size M * (size J * δ) := by
  have hup : (∑ x, ∑ y, H x y * corr h (g (m x) y) x) ≤ size X * top := by
    refine le_trans ?_ htop
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      mul_le_of_le_one_right (hH _ _) (corr_le _ _ _)
  simp only [add_mul,sum_add_distrib] at hb
  have hl : size X * (s-top) ≤ ∑ x, ∑ y, L x y * corr h (g (m x) y) x := by
    linarith only [hb, hup]
  have hsq := le_trans
    (pow_le_pow_left₀ (mul_nonneg (positive_size X).le (sub_nonneg.mpr hg)) hl 2)
    (cut_packing h g m L p δ hn hm hp hs henv)
  rw [mul_pow,sq,mul_assoc] at hsq
  exact le_of_mul_le_mul_left hsq (positive_size X)

/- When all possible experiments factor through one fixed finite projection
   of the old word, no adaptive schedule can remove this aliasing cost. -/
theorem alias_floor (h : Test X) (g : M → Y → Table X) (m : X → M)
    (P : M → J → Y → ℝ) (u : X → J)
    (hp : ∀ a j y, 0 ≤ P a j y) (hm : ∀ a j, ∑ y, P a j y = 1)
    (s : ℝ) (hs : 0 ≤ s)
    (hb : size X * s ≤ ∑ x, ∑ y, P (m x) (u x) y * corr h (g (m x) y) x) :
    size X * s^2 ≤ size M * size J := by
  let L (x : X) (y : Y) := P (m x) (u x) y
  let q (j : J) (a : M) (y : Y) := P a j y
  have hc := cut_packing h g m L q 1 (fun _ _ => hp _ _ _) (fun _ => (hm _ _).le)
    (fun _ _ _ => hp _ _ _) (fun _ _ => (hm _ _).le) (fun x _ => ⟨u x,le_rfl⟩)
  have hh := le_trans (pow_le_pow_left₀ (mul_nonneg (positive_size X).le hs) hb 2) hc
  rw [mul_pow,sq,mul_assoc,mul_one] at hh
  exact le_of_mul_le_mul_left hh (positive_size X)

end LateEvidence

