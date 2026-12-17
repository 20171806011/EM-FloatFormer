import Exposure
import Spacer

/-! Accuracy of the concrete 786-entry finite seed for every fixed
real-valued vector. The complement of the exceptional set is uniform
over all legal noise values, without any distribution on receipts. -/
noncomputable section
open Finset Function RandomClock.Spacer
namespace RandomClock.FiniteSeed

section Product
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

theorem total (p : I → A → ℝ) (law : ∀ i, ∑ a, p i a = 1) :
    ∑ s, weight p s = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ => A) p]
  simp [law]

theorem variance (p y : I → A → ℝ) (pos : ∀ i a, 0 ≤ p i a)
    (law : ∀ i, ∑ a, p i a = 1)
    (moment : ∀ i x, ∑ a, p i a * (x + y i a)^2 ≤ x^2 + 1/4) (J : Finset I) :
    (∑ s, weight p s * (∑ i ∈ J, y i (s i))^2) ≤ (J.card:ℝ)/4 := by
  induction J using Finset.induction with
  | empty => simp
  | @insert i J ne ih =>
    let f := fun (s : I → A) => (∑ j ∈ insert i J, y j (s j))^2
    let old := fun (s : I → A) => ∑ j ∈ J, y j (s j)
    have bound : ∀ s, ∑ a, p i a * f (update s i a) ≤ (old s)^2 + 1/4 := by
      intro s
      apply le_trans _ (moment i (old s))
      apply sum_le_sum
      intro a _
      have t : (∑ j ∈ J, y j (update s i a j)) = old s := by
        apply sum_congr rfl
        intro j hj
        have ji : j ≠ i := fun eq => ne (eq ▸ hj)
        rw [update_of_ne ji]
      unfold f
      rw [sum_insert ne,update_self,t,add_comm]
    rw [← refresh p f i (law i)]
    calc
      _ ≤ ∑ s, weight p s * ((old s)^2 + 1/4) :=
        sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (bound s)
          (prod_nonneg (fun j _ => pos j (s j))))
      _ ≤ _ := by
        rw [card_insert_of_notMem ne]
        simp only [old,mul_add,sum_add_distrib,← sum_mul,total p law]
        push_cast
        linarith

end Product

open Exposure Quantizer

def frac (x : ℝ) := x - (⌊x⌋:ℝ)
def cutoff (x : ℝ) : ℤ := ⌊786*frac x⌋
def prob (x : ℝ) : ℝ := (cutoff x:ℝ)/786
def coin (x : ℝ) (r : Age) : Bool := decide ((r.val:ℤ) < cutoff x)
def centered (x : ℝ) (r : Age) := bit (coin x r) - prob x
def density (_ : Age) (_ : Age) : ℝ := 1/786
def seedWeight (r : Age → Age) := weight density r

theorem law (i : Age) : (∑ a, density i a) = 1 := by
  norm_num [Age,density]

theorem range_cutoff (x : ℝ) : 0 ≤ cutoff x ∧ cutoff x < 786 := by
  unfold cutoff frac
  have h := Int.floor_le x
  have u := Int.lt_floor_add_one x
  constructor
  · exact Int.floor_nonneg.mpr (by linarith)
  · exact Int.floor_lt.mpr (by push_cast; linarith)

theorem count (x : ℝ) : (∑ r, bit (coin x r)) = (cutoff x:ℝ) := by
  have hl := (range_cutoff x).1
  have hs := (range_cutoff x).2
  let g := fun i : ℕ => if (i:ℤ) < cutoff x then (1:ℝ) else 0
  have a : (∑ r, bit (coin x r)) = ∑ i ∈ range 786, g i := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro r _
    simp [g,coin,bit]
  have b : (range 786).filter (fun i : ℕ => (i:ℤ) < cutoff x) = range (cutoff x).toNat := by
    ext n
    simp only [mem_filter,mem_range]
    omega
  rw [a]
  unfold g
  rw [← sum_filter,b,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast Int.toNat_of_nonneg hl

theorem one (x y : ℝ) (i : Age) :
    ∑ r, density i r * (y + centered x r)^2 ≤ y^2 + 1/4 := by
  have h : ∑ r, density i r * bit (coin x r) = (∑ r, density i r) * prob x := by
    rw [law]
    unfold density prob
    rw [← mul_sum,count]
    ring
  have u := row_cost univ (density i) (coin x) y (prob x) (fun r => by
    norm_num [density]) h
  rw [law,one_mul] at u
  simpa [centered,sub_eq_add_neg,add_assoc] using u

theorem unit_total : (∑ r, seedWeight r) = 1 := total density law

theorem sum_second (x : Age → ℝ) :
    ∑ r, seedWeight r * (∑ i, centered (x i) (r i))^2 ≤ 786/4 := by
  have s := variance density (fun i => centered (x i))
    (fun _ _ => by norm_num [density]) law (fun i y => one _ _ _) univ
  simpa [seedWeight,Age] using s

def delta (u : Age → ℝ) (r : Age → Age) :=
  ∑ i, centered (v u i) (r i)

theorem bias (x : ℝ) (r : Age) :
    |((Exposure.round r x:ℝ) - x) - centered x r| ≤ 1/786 := by
  have a : 0 ≤ frac x := sub_nonneg.mpr (Int.floor_le _)
  have b : frac x ≤ 1 := by unfold frac; linarith [Int.lt_floor_add_one x]
  have d := (finite_coin a b (show (0:ℝ) < 786 by norm_num)).2.2
  change |prob x - frac x| ≤ 1/786 at d
  have t : (Exposure.round r x:ℝ) = (⌊x⌋:ℝ) + bit (coin x r) := by
    unfold Exposure.round bit coin cutoff frac
    simp only [Int.cast_add,decide_eq_true_eq]
    split <;> norm_num
  rw [t]
  change |(⌊x⌋:ℝ) + bit (coin x r) - x - (bit (coin x r) - prob x)| ≤ _
  unfold frac at d
  exact le_trans (le_of_eq (congrArg abs (show
    (⌊x⌋:ℝ) + bit (coin x r) - x - (bit (coin x r) - prob x) =
      prob x - (x - ⌊x⌋) by ring))) d

theorem total_bias (u : Age → ℝ) (r : Age → Age) :
    |((sumUnits r u:ℝ)-targetUnits u) - delta u r| ≤ 1 := by
  unfold sumUnits targetUnits delta
  rw [Int.cast_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have t := sum_le_card_nsmul (univ : Finset Age)
    (fun i => |((Exposure.round (r i) (v u i):ℝ) - v u i) - centered (v u i) (r i)|)
    (1/786) (fun i _ => bias _ _)
  simpa [nsmul_eq_mul,Age] using t

theorem noise_range {ξ : ℝ} (h : 786*ξ^2 ≤ 1) : |ξ| ≤ 220361*mesh := by
  have a : (220361*mesh)^2 * 786 > 1 := by norm_num [mesh]
  have b : 0 < 220361 * mesh := by norm_num [mesh]
  by_contra! c
  have d := pow_lt_pow_left₀ c b.le (show 2 ≠ 0 by decide)
  rw [sq_abs] at d
  linarith

def reading (u : Age → ℝ) (r : Age → Age) (ξ : ℝ) :=
  Quantizer.lift mesh 441282 (sumUnits r u % 441282) (actual u + ξ)

theorem robust (u : Age → ℝ) (r : Age → Age) (h : |delta u r| ≤ 270)
    (ξ : ℝ) (hn : 786*ξ^2 ≤ 1) :
    786^3 * (reading u r ξ - actual u)^2 ≤ 1 := by
  have hm : 0 < mesh := by norm_num [mesh]
  have a : |mesh*(sumUnits r u:ℝ) - actual u| ≤ 271*mesh := by
    rw [actual,← mul_sub,abs_mul,abs_of_pos hm,mul_comm 271]
    apply mul_le_mul_of_nonneg_left _ hm.le
    have t := total_bias u r
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp t,abs_le.mp h]
  have q := Quantizer.decode (h := mesh) (σ := 220361*mesh) (ε := 271*mesh)
      (z := actual u) (ξ := ξ) 441282 (sumUnits r u)
      (by norm_num [mesh]) (by norm_num [mesh]) (noise_range hn) a
  unfold reading
  rw [q,← sq_abs]
  calc
    _ ≤ 786^3 * (271*mesh)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) a 2) (by norm_num)
    _ ≤ _ := by norm_num [mesh]

theorem high_set {Ω : Type} [Fintype Ω] (P D : Ω → ℝ) (pos : ∀ r, 0 ≤ P r)
    (lawD : ∑ r, P r = 1) (varD : ∑ r, P r * (D r)^2 ≤ 786/4) :
    ∃ G : Finset Ω, 199/200 < (∑ r ∈ G, P r) ∧ ∀ r ∈ G, |D r| ≤ 270 := by
  let small := fun r => |D r| ≤ 270
  let bad := univ.filter (fun r => ¬ small r)
  have b : (∑ r ∈ bad, P r)*270^2 ≤ 786/4 := by
    rw [sum_mul]
    calc
      _ ≤ ∑ r ∈ bad, P r * (D r)^2 := by
        apply sum_le_sum
        intro r hr
        have x : 270 < |D r| := lt_of_not_ge (mem_filter.mp hr).2
        have y := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 270) x.le 2
        rw [sq_abs] at y
        exact mul_le_mul_of_nonneg_left y (pos _)
      _ ≤ ∑ r, P r * (D r)^2 :=
        sum_le_univ_sum_of_nonneg (fun r => mul_nonneg (pos r) (sq_nonneg (D r)))
      _ ≤ 786/4 := varD
  refine ⟨univ.filter small,?_,fun _ hr => (mem_filter.mp hr).2⟩
  have t := sum_filter_add_sum_filter_not univ small P
  rw [lawD] at t
  unfold bad at b
  linarith

theorem fixed_history (u : Age → ℝ) :
    ∃ good : Finset (Age → Age),
       199/200 < (∑ r ∈ good, seedWeight r) ∧
       ∀ r ∈ good, ∀ ξ : ℝ, 786*ξ^2 ≤ 1 →
         786^3 * (reading u r ξ - actual u)^2 ≤ 1 := by
  have pos : ∀ r, 0 ≤ seedWeight r := fun r =>
    prod_nonneg (s := univ) (f := fun i => density i (r i)) (fun i _ => by norm_num [density])
  obtain ⟨S,w,test⟩ := high_set seedWeight (delta u) pos unit_total (sum_second (v u))
  exact ⟨S,w,fun r hr => robust u r (test r hr)⟩

theorem read_zero (u : Age → ℝ) (r : Age → Age) : reading u r 0 = answer r u :=
  congrArg (Quantizer.lift mesh 441282 (sumUnits r u % 441282)) (add_zero (actual u))

theorem pointwise_vs_exposed :
    (∀ u : Age → ℝ, ∃ good : Finset (Age → Age),
       199/200 < (∑ r ∈ good, seedWeight r) ∧
       ∀ r ∈ good, ∀ ξ : ℝ, 786*ξ^2 ≤ 1 →
         786^3 * (reading u r ξ - actual u)^2 ≤ 1) ∧
    (∀ r : Age → Age, ∃ u : Age → ℝ, (∀ i, u i ∈ Set.Icc (0:ℝ) 1) ∧
       1 < 786^3 * (answer r u - actual u)^2) :=
  ⟨fixed_history,exposed_seed⟩

end RandomClock.FiniteSeed

#print axioms RandomClock.FiniteSeed.total
#print axioms RandomClock.FiniteSeed.variance
#print axioms RandomClock.FiniteSeed.law
#print axioms RandomClock.FiniteSeed.range_cutoff
#print axioms RandomClock.FiniteSeed.count
#print axioms RandomClock.FiniteSeed.one
#print axioms RandomClock.FiniteSeed.unit_total
#print axioms RandomClock.FiniteSeed.sum_second
#print axioms RandomClock.FiniteSeed.bias
#print axioms RandomClock.FiniteSeed.total_bias
#print axioms RandomClock.FiniteSeed.noise_range
#print axioms RandomClock.FiniteSeed.robust
#print axioms RandomClock.FiniteSeed.high_set
#print axioms RandomClock.FiniteSeed.fixed_history
#print axioms RandomClock.FiniteSeed.read_zero
#print axioms RandomClock.FiniteSeed.pointwise_vs_exposed
