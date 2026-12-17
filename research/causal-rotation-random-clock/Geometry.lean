import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace RandomClock

/-! Closed receipts with one scalar noise fixed independently of the
chosen probe, including exact grid boundaries. -/
namespace Geometry

def edge (σ x : ℝ) : ℝ := (⌊x/(2*σ)⌋:ℝ) * (2*σ)
def center (σ : ℝ) (b : Bool) (x : ℝ) : ℝ :=
  if b then edge σ (x-σ) + 2*σ else edge σ x + σ

theorem edge_bounds {σ : ℝ} (pos : 0 < σ) (x : ℝ) :
    edge σ x ≤ x ∧ x < edge σ x + 2*σ := by
  have d : 0 < 2*σ := by positivity
  have a := (le_div_iff₀ d).mp (Int.floor_le (x/(2*σ)))
  have b := (div_lt_iff₀ d).mp (Int.lt_floor_add_one (x/(2*σ)))
  unfold edge
  constructor <;> linarith

theorem legal {σ : ℝ} (pos : 0 < σ) (b : Bool) (x : ℝ) :
    |center σ b x - x| ≤ σ := by
  have := edge_bounds pos x
  have := edge_bounds pos (x-σ)
  cases b <;> simp [center,abs_le] <;> constructor <;> linarith

theorem same_edge {σ x y : ℝ} (pos : 0 < σ)
    (l : edge σ x ≤ y) (r : y < edge σ x + 2*σ) :
    edge σ y = edge σ x := by
  have d : 0 < 2*σ := by positivity
  have e : ⌊y/(2*σ)⌋ = ⌊x/(2*σ)⌋ :=
    Int.floor_eq_iff.mpr ⟨(le_div_iff₀ d).mpr l, (div_lt_iff₀ d).mpr (by
      unfold edge at r
      linarith)⟩
  simp only [edge,e]

theorem common_ordered {σ x y : ℝ} (pos : 0 < σ)
    (ord : x ≤ y) (h : y-x ≤ σ) :
    ∃ b, center σ b x = center σ b y := by
  have a := edge_bounds pos x
  by_cases h0 : y < edge σ x + 2*σ
  · refine ⟨false,?_⟩
    simp [center, same_edge pos (a.1.trans ord) h0]
  · have b : edge σ (x-σ) = edge σ x := same_edge pos (by linarith) (by linarith)
    have c : edge σ (y-σ) = edge σ x := same_edge pos (by linarith) (by linarith)
    exact ⟨true, by simp [center,b,c]⟩

theorem common {σ x y : ℝ} (pos : 0 < σ) (h : |x-y| ≤ σ) :
    ∃ b, center σ b x = center σ b y := by
  rcases le_total x y with xy | yx
  · exact common_ordered pos xy (by linarith [abs_le.mp h])
  · obtain ⟨b,t⟩ := common_ordered pos yx (abs_le.mp h).2
    exact ⟨b,t.symm⟩

def Tests (σ ε : ℝ) (a : Bool → Bool) (reply : Bool → ℝ → ℝ)
    (x : Bool → ℝ) :=
  ∀ j i b, |reply j (x (a j) + (center σ b (x i) - x i)) - x j| ≤ ε

theorem gap {σ ε : ℝ} {a : Bool → Bool} {reply : Bool → ℝ → ℝ}
    {x y : Bool → ℝ} (pos : 0 < σ) (xs : Tests σ ε a reply x)
    (ys : Tests σ ε a reply y) (j : Bool)
    (near : |x (a j) - y (a j)| ≤ σ) : |x j - y j| ≤ 2*ε := by
  obtain ⟨b,hb⟩ := common pos near
  have h := xs j (a j) b
  have k := ys j (a j) b
  rw [hb,show x (a j) + (center σ b (y (a j)) - x (a j)) = center σ b (y (a j)) by ring] at h
  rw [show y (a j) + (center σ b (y (a j)) - y (a j)) = center σ b (y (a j)) by ring] at k
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h,abs_le.mp k]

theorem cross {σ ε : ℝ} {a : Bool → Bool} {reply : Bool → ℝ → ℝ}
    {x y : Bool → ℝ} (pos : 0 < σ) (he : 2*ε ≤ σ)
    (xs : Tests σ ε a reply x) (ys : Tests σ ε a reply y)
    (j : Bool) (switch : a j ≠ j) (near : |x (a j) - y (a j)| ≤ σ) :
    ∀ i, |x i - y i| ≤ 2*ε := by
  have s := (gap pos xs ys j near).trans he
  intro i
  apply gap pos xs ys
  by_cases h : a i = j
  · rw [h]; exact s
  · have eq : a i = a j := by
      have b : ∀ u v w : Bool, u ≠ w → v ≠ w → u = v := by decide
      exact b _ _ _ h switch
    rwa [eq]

/-- Two direct queries in the first frame and the first query in
a second frame suppress the number of vertical aliases. -/
theorem strip {σ ε c s x y : ℝ}
    (hc : |c| ≤ 1) (hs : 6*ε < σ*|s|)
    (hx : |x| ≤ 2*ε) (hy : σ < |y|)
    (test : |c*x-s*y| ≤ σ → |c*x-s*y| ≤ 2*ε) :
    σ/2 < |s| * |y| := by
  have a : |c*x| ≤ 2*ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hx
  have b : 6*ε < |s*y| := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hy.le (abs_nonneg s)]
  have t : |s*y| ≤ |c*x-s*y| + |c*x| := by
    simpa [abs_sub_comm,add_comm] using (abs_sub_le (s*y) (c*x) 0)
  have far : σ < |c*x-s*y| := by
    by_contra! q
    linarith [test q,abs_nonneg x]
  have final := abs_sub_le (c*x) 0 (s*y)
  rw [sub_zero,zero_sub,abs_neg,abs_mul s y] at final
  linarith

theorem same_nat_bin {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (same : ⌊x/w⌋₊ = ⌊y/w⌋₊) : |x-y| ≤ w := by
  have a := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg hx hw.le))
  have b := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg hy hw.le))
  have c := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (x/w))
  have d := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (y/w))
  rw [same] at a c
  rw [abs_le]
  constructor <;> linarith

/-- Finite rectangular count. A zero point is allowed on the strip boundary. -/
theorem count {A : Type} (P : Finset A) (x y : A → ℝ) {w u L : ℝ}
    (hw : 0 < w) (hu : 0 < u)
    (domain : ∀ a ∈ P, x a ∈ Set.Icc 0 L ∧ y a ∈ Set.Icc 0 L)
    (separate : ∀ a ∈ P, ∀ b ∈ P, |x a - x b| ≤ w → |y a - y b| ≤ u → a = b) :
    P.card ≤ (⌊L/w⌋₊+1) * (⌊L/u⌋₊+1) := by
  let code := fun z => (⌊x z / w⌋₊, ⌊y z / u⌋₊)
  let bins := (range (⌊L/w⌋₊+1)) ×ˢ (range (⌊L/u⌋₊+1))
  have c : P.card ≤ bins.card := by
    apply card_le_card_of_injOn code
    · intro a ha
      obtain ⟨h1,h2⟩ := domain a ha
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.floor_mono (div_le_div_of_nonneg_right h1.2 hw.le))),
        mem_range.mpr (Nat.lt_succ_of_le
        (Nat.floor_mono (div_le_div_of_nonneg_right h2.2 hu.le)))⟩
    · intro a ha b hb eq
      exact separate a ha b hb
        (same_nat_bin hw (domain a ha).1.1 (domain b hb).1.1 (congrArg Prod.fst eq))
        (same_nat_bin hu (domain a ha).2.1 (domain b hb).2.1 (congrArg Prod.snd eq))
  simpa [bins] using c

theorem two_direct_count {A : Type} (P : Finset A) (x y : A → ℝ) {σ ε c s u L : ℝ}
    (hp : 0 < σ) (hu : 0 < u)
    (hc : |c| ≤ 1) (hs : 6*ε < σ*|s|) (lean : |s| * u ≤ σ/2)
    (domain : ∀ a ∈ P, x a ∈ Set.Icc 0 L ∧ y a ∈ Set.Icc 0 L)
    (apart : ∀ a ∈ P, ∀ b ∈ P, |x a - x b| ≤ σ → |y a - y b| ≤ σ → a = b)
    (first : ∀ a ∈ P, ∀ b ∈ P, |x a - x b| ≤ σ → |x a - x b| ≤ 2*ε)
    (second : ∀ a ∈ P, ∀ b ∈ P, |c*(x a-x b)-s*(y a-y b)| ≤ σ →
      |c*(x a-x b)-s*(y a-y b)| ≤ 2*ε) :
    P.card ≤ (⌊L/σ⌋₊+1) * (⌊L/u⌋₊+1) := by
  apply count P x y hp hu domain
  intro a ha b hb h1 h2
  by_contra ne
  have far : σ < |y a - y b| := lt_of_not_ge (fun h => ne (apart a ha b hb h1 h))
  have wide := strip hc hs (first a ha b hb h1) far (second a ha b hb)
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans lean)) wide

theorem heavy_rows {A : Type} [Fintype A] (p score : A → ℝ)
    (pos : ∀ a, 0 ≤ p a) (law : ∑ a, p a = 1)
    (upper : ∀ a, score a ≤ 1)
    (mean : 2/3 ≤ ∑ a, p a * score a) :
    1/6 ≤ ∑ a with (3/5 : ℝ) < score a, p a := by
  have h : (∑ a, p a * score a) ≤
      ∑ a, (3/5*p a + 2/5 * (if 3/5 < score a then p a else 0)) := by
    apply sum_le_sum
    intro a _
    split
    · nlinarith [mul_le_mul_of_nonneg_left (upper a) (pos a)]
    · rename_i q
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp q) (pos a)]
  rw [sum_add_distrib,← mul_sum,law,← mul_sum] at h
  rw [sum_filter]
  linarith

theorem many_lengths {A D : Type} [Fintype A] [DecidableEq D]
    (p : A → ℝ) (len : A → D) (H : Finset A) {r : ℝ}
    (pos : ∀ a, 0 ≤ p a) (hr : 0 ≤ r) (mass : 1/6 ≤ ∑ a ∈ H, p a)
    (atom : ∀ d, (∑ a with len a = d, p a) * r ≤ 1) :
    r/6 ≤ ((H.image len).card:ℝ) := by
  have h : (∑ a ∈ H, p a)*r ≤ ((H.image len).card:ℝ) := by
    rw [← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem len ha : ∀ a ∈ H,
      len a ∈ H.image len) p, sum_mul]
    have b := sum_le_card_nsmul (H.image len)
      (fun d => (∑ a ∈ H with len a = d, p a)*r) 1 (by
        intro d _
        have sub : H.filter (fun a => len a = d) ⊆ univ.filter (fun a => len a = d) :=
          filter_subset_filter _ (subset_univ _)
        exact (mul_le_mul_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => pos a)) hr).trans (atom d))
    simpa using b
  nlinarith [mul_le_mul_of_nonneg_right mass hr]

theorem common_mass {A : Type} [Fintype A] [DecidableEq A]
    (p : A → ℝ) (F G : Finset A)
    (pos : ∀ a, 0 ≤ p a) (law : ∑ a, p a = 1)
    (hf : 3/5 < ∑ a ∈ F, p a) (hg : 3/5 < ∑ a ∈ G, p a) :
    1/5 < ∑ a ∈ F ∩ G, p a := by
  have u := sum_le_univ_sum_of_nonneg (s := F ∪ G) pos
  linarith [sum_union_inter (s₁ := F) (s₂ := G) (f := p)]

/-- Any record pair obeys this arithmetic implication with E and F
the two approximation errors and z the integral cross-difference. -/
theorem record_gap {q d E F z : ℝ} (hq : 0 < q) (hd : 0 < d)
    (order : d < q) (better : |F| < |E|) (det : z = q*E-d*F)
    (integer_gap : 1 ≤ |z|) :
    1 < 2*q*|E| := by
  have h := abs_sub_le (q*E) 0 (d*F)
  rw [← det,sub_zero,zero_sub,abs_neg,abs_mul,abs_mul,
    abs_of_pos hq,abs_of_pos hd] at h
  nlinarith [mul_lt_mul_of_pos_left better hd,
    mul_le_mul_of_nonneg_right order.le (abs_nonneg E)]

end Geometry
end RandomClock

#print axioms RandomClock.Geometry.edge_bounds
#print axioms RandomClock.Geometry.legal
#print axioms RandomClock.Geometry.same_edge
#print axioms RandomClock.Geometry.common_ordered
#print axioms RandomClock.Geometry.common
#print axioms RandomClock.Geometry.gap
#print axioms RandomClock.Geometry.cross
#print axioms RandomClock.Geometry.strip
#print axioms RandomClock.Geometry.same_nat_bin
#print axioms RandomClock.Geometry.count
#print axioms RandomClock.Geometry.two_direct_count
#print axioms RandomClock.Geometry.heavy_rows
#print axioms RandomClock.Geometry.many_lengths
#print axioms RandomClock.Geometry.common_mass
#print axioms RandomClock.Geometry.record_gap
