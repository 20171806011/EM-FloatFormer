import Age
import Margin

/-! Geometric gap for a signed sparse numeral; fixed thresholds with
three shared commands; and an encoder-independent address lower bound. -/
noncomputable section
namespace Margin
namespace Geometry

open Twin Twin.Ring Twin.Trace

def radius (q : ℝ) := 1/(1-q)
def spacing (q : ℝ) := (1-2*q)/(1-q)

def series (q : ℝ) : List Bool → ℝ
  | [] => 0
  | b :: u => sgn b + q * series q u

theorem radius_identity {q : ℝ} (hq : q < 1) :
    1 + q*radius q = radius q := by
  unfold radius
  field_simp [show 1-q ≠ 0 by linarith only [hq]]
  ring

theorem spacing_identity {q : ℝ} (hq : q < 1) :
    1 - q * radius q = spacing q := by
  unfold radius spacing
  field_simp [show 1-q ≠ 0 by linarith only [hq]]
  ring

theorem spacing_pos {q : ℝ} (hq : q < 1/2) : 0 < spacing q := by
  unfold spacing
  exact div_pos (by linarith only [hq]) (by linarith only [hq])

theorem series_bound {q : ℝ} (hn : 0 ≤ q) (hq : q < 1) (w : List Bool) :
    |series q w| ≤ radius q := by
  induction w with
  | nil =>
    simp only [series,abs_zero,radius]
    exact div_nonneg zero_le_one (by linarith only [hq])
  | cons b u ih =>
    have hsg : |sgn b| = 1 := by cases b <;> simp [sgn]
    rw [series]
    calc
      |sgn b + q*series q u| ≤ |sgn b| + |q*series q u| := by
        simpa using abs_add_le (sgn b) (q*series q u)
      _ ≤ 1 + q*radius q := by
        rw [hsg,abs_mul,abs_of_nonneg hn]
        exact add_le_add_right (mul_le_mul_of_nonneg_left ih hn) 1
      _ = radius q := radius_identity hq

theorem series_padding {q : ℝ} (hn : 0 ≤ q) (hq : q < 1/2) (b : Bool) (w : List Bool) :
    spacing q ≤ |series q (b::w)| := by
  have hs := series_bound hn (by linarith only [hq]) w
  have hb := abs_le.mp hs
  have h₁ : -(q*radius q) ≤ q*series q w := by simpa only [mul_neg] using mul_le_mul_of_nonneg_left hb.1 hn
  have h₂ := mul_le_mul_of_nonneg_left hb.2 hn
  have hp := spacing_identity (show q < 1 by linarith only [hq])
  cases b
  · have h : -(series q (false::w)) ≤ |series q (false::w)| := neg_le_abs _
    rw [series] at h ⊢
    simp only [sgn,Bool.false_eq_true,ite_false] at h ⊢
    linarith only [h,h₂,hp]
  have h : series q (true::w) ≤ |series q (true::w)| := le_abs_self _
  rw [series] at h ⊢
  simp only [sgn,ite_true] at h ⊢
  linarith only [h,h₁,hp]

theorem series_opposite {q : ℝ} (hn : 0 ≤ q) (hq : q < 1/2) (b : Bool) (u v : List Bool) :
    2 * spacing q ≤ |series q (b::u) - series q ((!b)::v)| := by
  have hu := abs_le.mp (series_bound hn (by linarith only [hq]) u)
  have hv := abs_le.mp (series_bound hn (by linarith only [hq]) v)
  have hu₁ : -(q*radius q) ≤ q*series q u := by simpa only [mul_neg] using mul_le_mul_of_nonneg_left hu.1 hn
  have hu₂ := mul_le_mul_of_nonneg_left hu.2 hn
  have hv₁ : -(q*radius q) ≤ q*series q v := by simpa only [mul_neg] using mul_le_mul_of_nonneg_left hv.1 hn
  have hv₂ := mul_le_mul_of_nonneg_left hv.2 hn
  have hp := spacing_identity (show q < 1 by linarith only [hq])
  cases b
  · have h := neg_le_abs (series q (false::u) - series q (true::v))
    simp only [Bool.not_false,series,sgn,Bool.false_eq_true,ite_false,ite_true] at h ⊢
    linarith only [h,hu₂,hv₁,hp]
  have h := le_abs_self (series q (true::u) - series q (false::v))
  simp only [Bool.not_true,series,sgn,Bool.false_eq_true,ite_false,ite_true] at h ⊢
  linarith only [h,hu₁,hv₂,hp]

theorem scaled_separation {l q : ℝ} (hl : 0 ≤ l) {k : ℕ}
    {tail : ℝ} (hh : spacing q ≤ |tail|) :
    spacing q * l^k ≤ |l^k*tail| := by
  rw [abs_mul,abs_of_nonneg (pow_nonneg hl _),mul_comm (spacing q)]
  exact mul_le_mul_of_nonneg_left hh (pow_nonneg hl _)

theorem shifted_good {a G τ : ℝ} (hτ : τ = 3/8*G) :
    3/8*(G-a/2) = τ-3*a/16 := by rw [hτ]; ring

theorem shifted_bad {a G τ : ℝ} (hτ : τ = 3/8*G) :
    3/8*(G-a/2 + a) = τ+3*a/16 := by rw [hτ]; ring

theorem fixed_threshold (a : ℝ) :
    3/8*((1:ℝ)/128-a/2) = 3/1024-3*a/16 ∧
    3/8*((1:ℝ)/128-a/2+a) = 3/1024+3*a/16 := by
  constructor <;> ring

theorem address_bound [Fintype M] {K L : Type} {n : ℕ} {e : ℝ} {d : Word → ℝ}
    (hd : ∀ w, mild (d w)) (he : e < 1/16) (hf : fits d M K L e)
    (ask : Fin (n+1) → Word) (amp : Fin (n+1) → ℝ)
    (hamp : ∀ j, e < 3/256*amp j)
    (hdial : ∀ j (w : Block n), d (ask j ++ word w) = amp j * sgn (w j)) :
      2^(n+1) ≤ Fintype.card M := by
  have hc : Fintype.card (Block n) = 2^(n+1) := by simp [Block]
  rw [←hc]
  apply distinguish hd he hf (word (n:=n))
  intro v w hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hh : w i = !(v i) := by cases hv : v i <;> cases hw : w i <;> simp_all
  refine ⟨ask i,v i,?_⟩
  rw [hdial,hdial,hh]
  exact ⟨Age.face (hamp i) _,Age.face (hamp i) _⟩

theorem strong_binary_gap {a τ δ : ℝ} (h : 0 < a) (hh : δ = 3*a/32) :
    τ-3*a/16 < τ-δ ∧ τ+δ < τ+3*a/16 := by
  constructor <;> linarith only [h,hh]

/-- Full-history R versus the shared three-command candidate, for one row
    after both routes and both binary guesses have been certified correct. -/
def threeCost (a G : ℝ) (right : Bool) : ℝ :=
  3/8 * ((G-a/2) + if right then 0 else a)

theorem three_cost_margin (a : ℝ) : threeCost a (1/128) true = 3/1024-3*a/16 ∧
    threeCost a (1/128) false = 3/1024+3*a/16 := by
  simp only [threeCost,ite_true,Bool.false_eq_true,ite_false]
  constructor <;> ring

end Geometry
end Margin
