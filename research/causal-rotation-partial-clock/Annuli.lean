import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Annular multiplicities for separated alias representatives.
All distances refer to an orthonormal frame placing the two selected
centres at (0,0) and (d,0); no stochastic assumptions or open noise balls.
-/
namespace RoundFour.Annuli
open Finset

theorem squared_gap {r b σ : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hg : |r - b| ≤ 6 * σ^3) :
    |r^2 - b^2| ≤ 12 * σ^3 := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hr hb),mul_comm]
  calc
    _ ≤ |r - b| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ ≤ _ := by linarith

def Strip (σ b d x y : ℝ) : Prop :=
  |x| ≤ 1 ∧ |x^2 + y^2 - b^2| ≤ 12 * σ^3 ∧
    |(x-d)^2 + y^2 - b^2| ≤ 12 * σ^3

theorem annular_strip {σ b d x y r s : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h1 : r^2 = x^2 + y^2) (h2 : s^2 = (x-d)^2 + y^2)
    (ha : |r-b| ≤ 6 * σ^3) (hc : |s-b| ≤ 6 * σ^3) : Strip σ b d x y := by
  have h : x^2 ≤ 1 := by nlinarith [sq_nonneg y]
  have ax : |x| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨ax, ?_, ?_⟩
  · rw [← h1]
    exact squared_gap hr hr1 hb hb1 ha
  · rw [← h2]
    exact squared_gap hs hs1 hb hb1 hc

theorem abscissa {σ b d x y u v : ℝ} (hp : 0 < σ) (hd : 2*σ < d)
    (p : Strip σ b d x y) (q : Strip σ b d u v) : x - u ≤ 12*σ^2 := by
  have e := (abs_le.mp p.2.1).2
  have f := (abs_le.mp p.2.2).1
  have g := (abs_le.mp q.2.1).1
  have h := (abs_le.mp q.2.2).2
  have upper : 2*d*(x-u) ≤ 48*σ^3 := by linarith
  by_contra! fail
  have a := mul_lt_mul_of_pos_left fail (show 0 < 2*d by linarith)
  have c := mul_lt_mul_of_pos_right hd (show 0 < 24*σ^2 by positivity)
  linarith

theorem ordinate {σ b d x y u v : ℝ} (hp : 0 < σ) (hs : σ ≤ 1/12)
    (hd : 2*σ < d) (p : Strip σ b d x y) (q : Strip σ b d u v) :
    |y| - |v| < 7*σ := by
  have hx : |u - x| ≤ 12*σ^2 :=
    abs_sub_le_iff.mpr ⟨abscissa hp hd q p, abscissa hp hd p q⟩
  have hh : |u + x| ≤ 2 := by
    have h := abs_add_le u x
    linarith [p.1,q.1]
  have hf : u^2 - x^2 ≤ 24*σ^2 := by
    rw [sq_sub_sq]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul hx hh (abs_nonneg _) (by positivity)]
  have ht := mul_le_mul_of_nonneg_right hs (sq_nonneg σ)
  have hy : y^2 - v^2 ≤ 26*σ^2 := by
    linarith [(abs_le.mp p.2.1).2,(abs_le.mp q.2.1).1]
  by_contra! fail
  have hg := mul_self_le_mul_self (show 0 ≤ |v| + 7*σ by positivity)
                    (show |v| + 7*σ ≤ |y| by linarith)
  nlinarith [sq_abs y, sq_abs v, mul_nonneg (abs_nonneg v) hp.le]

theorem codegree {ι : Type} {σ b d : ℝ} (hp : 0 < σ) (hs : σ ≤ 1/12)
    (hd : 2*σ < d) (V : Finset ι) (x y : ι → ℝ)
    (points : ∀ i ∈ V, Strip σ b d (x i) (y i))
    (sep : ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
      (2*σ)^2 < (x i-x j)^2+(y i-y j)^2) :
    V.card ≤ 14 := by
  classical
  by_cases empty : V.Nonempty
  · obtain ⟨k,hk,minimal⟩ := V.exists_min_image (fun i => |y i|) empty
    let z := fun i => (|y i| - |y k|) / σ
    let code := fun i => (decide (0 ≤ y i), ⌊z i⌋₊)
    have pos (i) (hi : i ∈ V) : 0 ≤ z i :=
      div_nonneg (sub_nonneg.mpr (minimal i hi)) hp.le
    have f : Set.MapsTo code ↑V ↑(univ ×ˢ range 7 : Finset (Bool × ℕ)) := by
      intro i hi
      refine mem_product.mpr ⟨mem_univ _,mem_range.mpr ?_⟩
      apply (Nat.floor_lt (pos i hi)).mpr
      change (|y i| - |y k|)/σ < (↑(7 : ℕ) : ℝ)
      norm_num
      exact (div_lt_iff₀ hp).mpr (ordinate hp hs hd (points i hi) (points k hk))
    have g : Set.InjOn code ↑V := by
      intro i hi j hj same
      have signs : decide (0 ≤ y i) = decide (0 ≤ y j) := congrArg Prod.fst same
      have bins : ⌊z i⌋₊ = ⌊z j⌋₊ := congrArg Prod.snd same
      have ai := Nat.floor_le (pos i hi)
      have aj := Nat.floor_le (pos j hj)
      have bi := Nat.lt_floor_add_one (z i)
      have bj := Nat.lt_floor_add_one (z j)
      rw [bins] at ai bi
      have d1 : z i - z j < 1 := by linarith
      have d2 : z j - z i < 1 := by linarith
      dsimp [z] at d1 d2
      rw [← sub_div,div_lt_iff₀ hp] at d1 d2
      have yy : (y i-y j)^2 < σ^2 := by
        by_cases si : 0 ≤ y i
        · have sj : 0 ≤ y j := by simpa [si] using signs.symm
          rw [abs_of_nonneg si, abs_of_nonneg sj] at d1 d2
          apply sq_lt_sq' <;> linarith
        · have sj : ¬ 0 ≤ y j := by simpa [si] using signs.symm
          rw [abs_of_neg (lt_of_not_ge si), abs_of_neg (lt_of_not_ge sj)] at d1 d2
          apply sq_lt_sq' <;> linarith
      have t := mul_le_mul_of_nonneg_right hs hp.le
      have l := abscissa hp hd (points i hi) (points j hj)
      have r := abscissa hp hd (points j hj) (points i hi)
      have xx : (x i-x j)^2 ≤ σ^2 := by apply sq_le_sq' <;> nlinarith
      by_contra hne
      nlinarith [sep i hi j hj hne]
    simpa using card_le_card_of_injOn code f g
  · simp [not_nonempty_iff_eq_empty.mp empty]

/-- Ordered incidences. Loops and asymmetry are harmless. -/
theorem incidence {ι : Type} (V : Finset ι) (R : ι → ι → Prop)
    [∀ i j, Decidable (R i j)]
    (h : ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
      (V.filter fun z => R i z ∧ R j z).card ≤ 14) :
    (∑ z ∈ V, (V.filter fun i => R i z).card)^2 ≤ 15*V.card^3 := by
  classical
  let d := fun z => (V.filter fun i => R i z).card
  let c := fun i j => (V.filter fun z => R i z ∧ R j z).card
  have double : ∑ z ∈ V, d z^2 = ∑ i ∈ V, ∑ j ∈ V, c i j := by
    simp only [d,c,card_filter,pow_two,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i _
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro j _
    refine sum_congr rfl ?_
    intro z _
    by_cases a : R i z <;> by_cases b : R j z <;> simp [a,b]
  have row (i) (hi : i ∈ V) : ∑ j ∈ V, c i j ≤ 15*V.card := by
    calc
      _ ≤ ∑ j ∈ V, (14 + if i = j then V.card else 0) := by
        refine sum_le_sum ?_
        intro j hj
        by_cases e : i = j
        · rw [ite_eq_left e]
          exact (card_filter_le V _).trans (by omega)
        · rw [ite_eq_right e,add_zero]
          exact h i hi j hj e
      _ = _ := by
        rw [sum_add_distrib,sum_ite_eq,ite_eq_left hi]
        simp
        ring
  have total : ∑ i ∈ V, ∑ j ∈ V, c i j ≤ V.card*(15*V.card) := by
    simpa using sum_le_card_nsmul V (fun i => ∑ j ∈ V, c i j) (15*V.card) row
  have cs := sum_mul_sq_le_sq_mul_sq V (fun _ => (1 : ℕ)) d
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at cs
  change (∑ z ∈ V, d z)^2 ≤ _
  rw [double] at cs
  exact cs.trans ((Nat.mul_le_mul_left _ total).trans (le_of_eq (by ring)))


/-- Ordered edges among the original points; the orientation and
translation into the two-centre frame are performed in this theorem. -/
theorem annulus_bound {ι : Type} {σ b : ℝ} (hp : 0 < σ) (hs : σ ≤ 1/12)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (V : Finset ι) (X Y : ι → ℝ)
    (dist : ι → ι → ℝ)
    (metric : ∀ i ∈ V, ∀ j ∈ V, (dist i j)^2 = (X j-X i)^2 + (Y j-Y i)^2)
    (rangeD : ∀ i ∈ V, ∀ j ∈ V, 0 ≤ dist i j ∧ dist i j ≤ 1)
    (sep : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → 2*σ < dist i j) :
    (∑ z ∈ V, (V.filter fun i => |dist i z - b| ≤ 6*σ^3).card)^2 ≤
       15*V.card^3 := by
  classical
  refine incidence V (fun i z => |dist i z - b| ≤ 6*σ^3) ?_
  intro i hi j hj ij
  have hd := sep i hi j hj ij
  have hd0 : 0 < dist i j := by linarith
  let c := (X j-X i) / dist i j
  let s := (Y j-Y i) / dist i j
  have unit : c^2+s^2=1 := by
    dsimp [c,s]
    field_simp
    linarith [metric i hi j hj]
  let x := fun k => c*(X k-X i)+s*(Y k-Y i)
  let y := fun k => c*(Y k-Y i)-s*(X k-X i)
  have rig (k) (hk : k ∈ V) (l) (hl : l ∈ V) :
      (dist k l)^2 = (x l-x k)^2+(y l-y k)^2 := by
    rw [metric k hk l hl]
    dsimp [x,y]
    calc
      _ = (c^2+s^2)*((X l-X k)^2+(Y l-Y k)^2) := by rw [unit, one_mul]
      _ = _ := by ring
  have xi : x i = 0 := by simp [x]
  have yi : y i = 0 := by simp [y]
  have xj : x j = dist i j := by
    dsimp [x,c,s]
    field_simp
    nlinarith [metric i hi j hj]
  have yj : y j = 0 := by
    dsimp [y,c,s]
    field_simp
    ring
  refine codegree hp hs hd _ x y (b := b) ?_ ?_
  · intro k hk
    obtain ⟨hk,hik,hjk⟩ := mem_filter.mp hk
    obtain ⟨a,b'⟩ := rangeD i hi k hk
    obtain ⟨e,f⟩ := rangeD j hj k hk
    exact annular_strip a b' e f hb hb1 (by simpa [xi,yi] using rig i hi k hk)
      (by simpa [xj,yj] using rig j hj k hk) hik hjk
  · intro k hk l hl ne
    have hk' := (mem_filter.mp hk).1
    have hl' := (mem_filter.mp hl).1
    rw [← rig l hl' k hk']
    exact pow_lt_pow_left₀ (sep l hl' k hk' (Ne.symm ne)) (by positivity) (by decide)

#print axioms annulus_bound
#print axioms squared_gap
#print axioms annular_strip
#print axioms abscissa
#print axioms ordinate
#print axioms codegree
#print axioms incidence

end RoundFour.Annuli
