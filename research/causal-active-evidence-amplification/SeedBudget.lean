import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open Finset

noncomputable section
namespace Active

section Packing
variable {d : ℕ} {B J : Type}

theorem inc_mono {x y a : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (ha : 0 ≤ a) (d : ℕ) :
    (x + a)^d - x^d ≤ (y + a)^d - y^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h0 := sub_nonneg.mpr (pow_le_pow_left₀ hx (le_add_of_nonneg_right ha) d)
    have h1 := mul_le_mul ih h hx (h0.trans ih)
    have h2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg hx ha) (add_le_add_left h a) d) ha
    rw [pow_succ,pow_succ,pow_succ,pow_succ]
    linarith

theorem cross_mono {x y a b : ℝ} (hx : 0 ≤ x) (h : x ≤ y)
    (ha : 0 ≤ a) (hab : a ≤ b) (d : ℕ) :
    (x + a)^d - x^d - a^d ≤ (y + b)^d - y^d - b^d := by
  have h1 := inc_mono hx h ha d
  have h2 := inc_mono ha hab (hx.trans h) d
  rw [add_comm a y,add_comm b y] at h2
  linarith

theorem cost_mono (s : Finset J) (x y : J → ℝ)
    (hx : ∀ j, 0 ≤ x j) (h : ∀ j, x j ≤ y j) (d : ℕ) :
    (∑ j ∈ s, x j)^d - ∑ j ∈ s, x j^d ≤
    (∑ j ∈ s, y j)^d - ∑ j ∈ s, y j^d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hcross := cross_mono (hx j) (h j) (sum_nonneg (s := s) (fun i _ => hx i))
      (sum_le_sum (fun i _ => h i)) d
    simp only [sum_insert hj]
    linarith

def slope (d k : ℕ) : ℝ := ((k:ℝ)+1)^d - (k:ℝ)^d

theorem grid_support (d k n : ℕ) :
    (k:ℝ)^d + slope d k * (n - (k:ℝ)) ≤ (n:ℝ)^d := by
  have up (u : ℕ) (hu : k ≤ u) : slope d k ≤ (u+1:ℝ)^d - (u:ℝ)^d :=
    inc_mono (by positivity) (Nat.cast_le.mpr hu) zero_le_one _
  have dn (u : ℕ) (hu : u ≤ k) : (u+1:ℝ)^d - (u:ℝ)^d ≤ slope d k :=
    inc_mono (by positivity) (Nat.cast_le.mpr hu) zero_le_one _
  rcases le_total k n with hk|hk
  · induction n, hk using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      rw [Nat.cast_succ]; linarith [up n h]
  · have down (m : ℕ) (h : m ≤ k) :
        (k:ℝ)^d + slope d k * ((k-m:ℕ) - (k:ℝ)) ≤ ((k-m:ℕ):ℝ)^d := by
      induction m with
      | zero => simp
      | succ m ih =>
        have e : k - m = k - (m+1) + 1 := by omega
        have h' := ih (by omega)
        rw [e,Nat.cast_succ] at h'
        linarith [dn (k - (m+1)) (Nat.sub_le _ _)]
    simpa only [Nat.sub_sub_self hk] using down (k-n) (Nat.sub_le _ _)

/-- Interpolate at 0 and 1 in one normalized column. -/
theorem rounded_increment {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hu1 : u ≤ 1) (d : ℕ) :
    (1 - u^d) * a^d + u^d * (a+1)^d ≤ (a+u)^d := by
  have h := inc_mono (mul_nonneg hu ha) (mul_le_of_le_one_left ha hu1) hu d
  have he : u*a + u = u*(a+1) := by ring
  rw [he,mul_pow,mul_pow] at h
  linarith

theorem fractional_support (s : Finset J) (z : J → ℝ)
    (hz : ∀ j, 0 ≤ z j) (hz1 : ∀ j, z j ≤ 1) (d k n : ℕ) :
    (k:ℝ)^d + slope d k * ((n:ℝ) + (∑ j ∈ s, z j ^ d) - k) ≤
      ((n:ℝ) + ∑ j ∈ s, z j)^d := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simpa using grid_support d k n
  | @insert j s hj ih =>
    have h0 := mul_le_mul_of_nonneg_left (ih n)
      (sub_nonneg.mpr (pow_le_one₀ (n := d) (hz j) (hz1 j)))
    have h1 := mul_le_mul_of_nonneg_left (ih (n+1)) (pow_nonneg (hz j) d)
    rw [Nat.cast_succ, add_right_comm (n:ℝ) 1 (∑ i ∈ s, z i)] at h1
    have h2 := rounded_increment (add_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (sum_nonneg (s := s) (fun i _ => hz i))) (hz j) (hz1 j) d
    rw [sum_insert hj,sum_insert hj,add_comm (z j) (∑ i ∈ s, z i),← add_assoc (n:ℝ) _ (z j)]
    linarith

end Packing


section Seed
variable {B J : Type} [Fintype B] [Fintype J] {d : ℕ}

/-- At k = floor(m/L), this is the sum of d-th powers of balanced loads. -/
def bill (d k L m : ℕ) : ℝ :=
  (L:ℝ) * (k:ℝ)^d + slope d k * ((m:ℝ) - (L:ℝ)*k)

theorem row_load (z : B → J → ℝ)
    (hz : ∀ b j, 0 ≤ z b j) (hz1 : ∀ b j, z b j ≤ 1)
    (ht : ∀ j, (∑ b, z b j ^ d) = 1) (k : ℕ) :
    bill d k (Fintype.card B) (Fintype.card J) ≤
      ∑ b, (∑ j, z b j) ^ d := by
  have h (b : B) := fractional_support univ (z b) (hz b) (hz1 b) d k 0
  simp only [Nat.cast_zero,zero_add] at h
  have hs := sum_le_sum (s := univ) (fun b _ => h b)
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_comm] at hs
  simpa only [bill,ht,sum_const,card_univ,nsmul_eq_mul,mul_one] using hs

theorem cost_inequality (x z : B → J → ℝ)
    (hz : ∀ b j, 0 ≤ z b j) (hz1 : ∀ b j, z b j ≤ 1)
    (ht : ∀ j, (∑ b, z b j ^ d) = 1) (k : ℕ)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ b j, r * z b j ≤ x b j) :
    (∑ j, ∑ b, x b j^d) +
      (bill d k (Fintype.card B) (Fintype.card J) - Fintype.card J) * r^d ≤
      ∑ b, (∑ j, x b j)^d := by
  have hh (b : B) := cost_mono univ (fun j => r * z b j) (x b)
    (fun j => mul_nonneg hr (hz b j)) (h b) d
  have hsum := sum_le_sum (s := univ) (fun b _ => hh b)
  simp only [← mul_sum,mul_pow,sum_sub_distrib] at hsum
  have ht' : (∑ b, ∑ j, z b j ^ d) = (Fintype.card J : ℝ) := by
    rw [sum_comm]
    simp [ht]
  rw [ht'] at hsum
  rw [sum_comm]
  linarith [mul_le_mul_of_nonneg_left (row_load z hz hz1 ht k) (pow_nonneg hr d)]

omit [Fintype J] in
/-- A table of d-th roots of conditional probabilities. -/
theorem normalize_hits (x : B → J → ℝ) (hx : ∀ b j, 0 ≤ x b j)
    (hd : d ≠ 0) (r : ℝ) (hr : 0 < r) (hmin : ∀ j, r^d ≤ ∑ b, x b j ^ d) :
    ∃ z : B → J → ℝ, (∀ b j, 0 ≤ z b j) ∧ (∀ b j, z b j ≤ 1) ∧
      (∀ j, (∑ b, z b j ^ d) = 1) ∧ ∀ b j, r * z b j ≤ x b j := by
  let t (j : J) : ℝ := (∑ b, x b j ^ d) ^ (d:ℝ)⁻¹
  have t0 (j : J) : 0 ≤ t j :=
    Real.rpow_nonneg (sum_nonneg fun b _ => pow_nonneg (hx b j) d) _
  have tp (j : J) : (t j)^d = ∑ b, x b j^d :=
    Real.rpow_inv_natCast_pow (sum_nonneg fun b _ => pow_nonneg (hx b j) d) hd
  have ht (j : J) : r ≤ t j := by
    apply (pow_le_pow_iff_left₀ hr.le (t0 j) hd).mp
    rw [tp]; exact hmin j
  have tt (j : J) : 0 < t j := hr.trans_le (ht j)
  refine ⟨fun b j => x b j / t j,fun b j => div_nonneg (hx b j) (t0 j),?_,?_,?_⟩
  · intro b j
    apply (div_le_iff₀ (tt j)).mpr
    rw [one_mul]
    apply (pow_le_pow_iff_left₀ (hx b j) (t0 j) hd).mp
    rw [tp]
    exact single_le_sum (f := fun i => x i j^d) (fun i _ => pow_nonneg (hx i j) _) (mem_univ b)
  · intro j
    simp only [div_pow]
    simp only [div_eq_mul_inv,← sum_mul,← tp]
    exact mul_inv_cancel₀ (pow_ne_zero d (tt j).ne')
  · intro b j
    exact le_trans (mul_le_mul_of_nonneg_right (ht j) (div_nonneg (hx b j) (t0 j)))
      (mul_div_cancel₀ _ (tt j).ne').le

theorem seed_budget (x : B → J → ℝ) (hx : ∀ b j, 0 ≤ x b j)
    (hd : d ≠ 0) (hc : (∑ b, (∑ j, x b j)^d) ≤ 1)
    (r : ℝ) (hr : 0 ≤ r) (hmin : ∀ j, r ≤ ∑ b, x b j ^ d) (k : ℕ) :
    (∑ j, ∑ b, x b j^d) +
      (bill d k (Fintype.card B) (Fintype.card J) - Fintype.card J) * r ≤ 1 := by
  rcases hr.eq_or_lt with hr0 | hr0
  · rw [← hr0,mul_zero,add_zero,sum_comm]
    refine le_trans (sum_le_sum ?_) hc
    intro b _
    have h := cost_mono univ (fun _ => 0) (x b) (fun _ => le_rfl) (hx b) d
    simp [zero_pow hd] at h
    linarith
  · let t := r ^ (d:ℝ)⁻¹
    have ht : 0 < t := Real.rpow_pos_of_pos hr0 _
    have he : t^d = r := Real.rpow_inv_natCast_pow hr hd
    obtain ⟨z,hz,hz1,hzt,h⟩ := normalize_hits x hx hd t ht (by rw [he]; exact hmin)
    rw [← he]
    exact le_trans (cost_inequality x z hz hz1 hzt k t ht.le h) hc

end Seed


section Blind
variable {B J : Type} [Fintype B] [Fintype J] {d : ℕ}

def matched (p : B → ℝ) (f : B → Fin d → J → ℝ) (j : J) :=
  ∑ b, p b * ∏ t, f b t j

theorem blind_budget (p : B → ℝ) (f : B → Fin d → J → ℝ)
    (hp0 : ∀ b, 0 ≤ p b) (hp : (∑ b, p b) = 1)
    (hf0 : ∀ b t j, 0 ≤ f b t j) (hf : ∀ b t, (∑ j, f b t j) = 1)
    (hd : d ≠ 0) (r : ℝ) (hr : 0 ≤ r) (hmin : ∀ j, r ≤ matched p f j) (k : ℕ) :
    (∑ j, matched p f j) +
      (bill d k (Fintype.card B) (Fintype.card J) - Fintype.card J) * r ≤ 1 := by
  let w := (d:ℝ)⁻¹
  have hw0 : 0 ≤ w := by unfold w; positivity
  have hw : (∑ _ : Fin d, w) = 1 := by
    simp only [w,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hd)
  let x (b : B) (j : J) := p b ^ w * ∏ t, f b t j ^ w
  have hx (b : B) (j : J) : 0 ≤ x b j := mul_nonneg
    (Real.rpow_nonneg (hp0 b) _) (prod_nonneg (fun t _ => Real.rpow_nonneg (hf0 b t j) _))
  have eq (j : J) : matched p f j = ∑ b, x b j^d := by
    apply sum_congr rfl
    intro b _
    unfold x
    rw [mul_pow,Real.rpow_inv_natCast_pow (hp0 b) hd, ← prod_pow]
    exact congrArg (p b * ·) (prod_congr rfl
      (fun t _ => (Real.rpow_inv_natCast_pow (hf0 b t j) hd).symm))
  have hc (b : B) : (∑ j, x b j) ^ d ≤ p b := by
    have h (j : J) := Real.geom_mean_le_arith_mean_weighted univ (fun _ => w)
      (fun t => f b t j) (fun _ _ => hw0) hw (fun t _ => hf0 b t j)
    have bound := sum_le_sum (s := univ) (fun j _ => h j)
    rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset (Fin d)))] at bound
    simp only [← mul_sum,hf,mul_one,hw] at bound
    have he : (∑ j, x b j) ≤ p b ^ w := by
      unfold x
      rw [← mul_sum]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (hp0 b) _) bound
    exact le_trans (pow_le_pow_left₀ (sum_nonneg (fun j _ => hx b j)) he d)
      (Real.rpow_inv_natCast_pow (hp0 b) hd).le
  simp_rw [eq] at hmin ⊢
  exact seed_budget x hx hd ((sum_le_sum (s := univ) (fun b _ => hc b)).trans hp.le)
    r hr hmin k

theorem phase_bound {m D g x r : ℝ} (hD : 0 < D) (hg : g ≤ 1) (hr : 0 ≤ r)
    (hl : m*r ≤ x) (hb : x + (D-m)*r ≤ 1) :
    (1-g)*x + g*r ≤ max (1-g) ((m-(m-1)*g) / D) := by
  have unit : D*r ≤ 1 := by linarith
  have lim : (1-g)*x + g*r ≤ (1-g) + (g - (1-g)*(D-m))*r := by
    linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hg)]
  apply le_trans lim
  rcases le_total (g - (1-g)*(D-m)) 0 with h|h
  · apply le_trans _ (le_max_left _ _)
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h hr)
  · apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ hD).mpr
    linarith [mul_le_mul_of_nonneg_left unit h]

theorem worst_blind [Nonempty J] (p : B → ℝ) (f : B → Fin d → J → ℝ)
    (hp0 : ∀ b, 0 ≤ p b) (hp : (∑ b, p b) = 1)
    (hf0 : ∀ b t j, 0 ≤ f b t j) (hf : ∀ b t, (∑ j, f b t j) = 1)
    (hd : d ≠ 0) (g : ℝ) (hg : g ≤ 1) (k : ℕ)
    (hD : 0 < bill d k (Fintype.card B) (Fintype.card J)) :
    ∃ j, (1-g)*(∑ i, matched p f i) + g * matched p f j ≤ max (1-g)
      ((Fintype.card J - ((Fintype.card J : ℝ)-1)*g) /
        bill d k (Fintype.card B) (Fintype.card J)) := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ (matched p f) univ_nonempty
  have hmin := fun i => hj i (mem_univ i)
  have hr : 0 ≤ matched p f j :=
    sum_nonneg (fun b _ => mul_nonneg (hp0 b) (prod_nonneg fun t _ => hf0 b t j))
  have h := sum_le_sum (s := univ) (fun i _ => hmin i)
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  exact ⟨j,phase_bound hD hg hr h (blind_budget p f hp0 hp hf0 hf hd _ hr hmin k)⟩

end Blind


section Attainment
open scoped Classical
variable {B J : Type} [Fintype B] [Fintype J] {d : ℕ}

def loadSize (a : J → B) (b : B) := (univ.filter fun j => a j = b).card

theorem load_sum (a : J → B) : (∑ b, loadSize a b) = Fintype.card J := by
  have h := sum_fiberwise univ a (fun _ => (1:ℕ))
  simpa only [sum_const,smul_eq_mul,mul_one,card_univ,loadSize] using h

theorem balanced_cost (a : J → B) (d k : ℕ)
    (hb : ∀ b, loadSize a b = k ∨ loadSize a b = k+1) :
    (∑ b, (loadSize a b : ℝ)^d) = bill d k (Fintype.card B) (Fintype.card J) := by
  have he (b : B) : (loadSize a b : ℝ)^d =
      (k:ℝ)^d + slope d k * ((loadSize a b:ℝ) - k) := by
    rcases hb b with h|h
    · simp [h]
    · rw [h,Nat.cast_succ,slope]; ring
  simp only [he,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,← Nat.cast_sum,load_sum,bill]

theorem repeated_groups (a : J → B) (hd : d ≠ 0) (k : ℕ)
    (hb : ∀ b, loadSize a b = k ∨ loadSize a b = k+1)
    (hne : ∀ b, 0 < loadSize a b)
    (hD : 0 < bill d k (Fintype.card B) (Fintype.card J)) :
    ∃ (p : B → ℝ) (f : B → Fin d → J → ℝ),
      (∀ b, 0 ≤ p b) ∧ (∑ b, p b) = 1 ∧
      (∀ b t j, 0 ≤ f b t j) ∧ (∀ b t, (∑ j, f b t j) = 1) ∧
      ∀ j, matched p f j = 1 / bill d k (Fintype.card B) (Fintype.card J) := by
  let D := bill d k (Fintype.card B) (Fintype.card J)
  let n (b : B) := (loadSize a b : ℝ)
  let p (b : B) := n b^d / D
  let f := fun (b : B) (_ : Fin d) (j : J) => if a j = b then 1 / n b else 0
  have hn (b : B) : 0 < n b := Nat.cast_pos.mpr (hne b)
  have h1 : 0 < D := hD
  refine ⟨p,f,fun b => div_nonneg (pow_nonneg (hn b).le _) h1.le,?_,?_,?_,?_⟩
  · simp only [p,n,div_eq_mul_inv,← sum_mul,balanced_cost a d k hb]
    exact mul_inv_cancel₀ h1.ne'
  · intro b _ j
    unfold f
    split
    · exact div_nonneg zero_le_one (hn b).le
    · exact le_rfl
  · intro b _
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ _ (hn b).ne'
  · intro j
    have row (b : B) : p b * (∏ t : Fin d, f b t j) = if a j = b then 1 / D else 0 := by
      unfold p f
      rw [prod_const,card_univ,Fintype.card_fin]
      by_cases ht : a j = b
      · rw [ite_eq_left ht,ite_eq_left ht,div_pow,one_pow]
        have hn' := hn b
        field_simp
      · simp [ht,zero_pow hd]
    simp only [matched,row,sum_ite_eq,mem_univ,ite_true]
    rfl

end Attainment

end Active

#print axioms Active.inc_mono
#print axioms Active.cross_mono
#print axioms Active.cost_mono
#print axioms Active.grid_support
#print axioms Active.rounded_increment
#print axioms Active.fractional_support
#print axioms Active.row_load
#print axioms Active.cost_inequality
#print axioms Active.normalize_hits
#print axioms Active.seed_budget
#print axioms Active.blind_budget
#print axioms Active.phase_bound
#print axioms Active.worst_blind
#print axioms Active.load_sum
#print axioms Active.balanced_cost
#print axioms Active.repeated_groups
