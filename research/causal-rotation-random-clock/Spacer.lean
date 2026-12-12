import Geometry

/-! Conditioning on branch draws leaves independent spacers.  A fresh
copy of one coordinate has the same product law.  The two large-tail
candidates may depend on all branch draws, but not on spacers. -/
noncomputable section
open Finset Function
namespace RandomClock.Spacer

variable {I A : Type} [Fintype I] [DecidableEq I]

def weight (p : I → A → ℝ) (x : I → A) := ∏ i, p i (x i)

def exchange (j : I) (z : (I → A) × A) : (I → A) × A :=
  (update z.1 j z.2, z.1 j)

omit [Fintype I] in
theorem undo (j : I) (z : (I → A) × A) : exchange j (exchange j z) = z := by
  simp [exchange, update_idem, update_eq_self]

theorem exchange_weight (p : I → A → ℝ) (x : I → A) (j : I) (a : A) :
    weight p x * p j a = weight p (update x j a) * p j (x j) := by
  have e : (∏ i ∈ univ.erase j, p i ((update x j a) i)) =
           ∏ i ∈ univ.erase j, p i (x i) := by
    apply prod_congr rfl
    intro i hi
    rw [update_of_ne (mem_erase.mp hi).1]
  unfold weight
  rw [← prod_erase_mul _ (fun i => p i (x i)) (mem_univ j),
    ← prod_erase_mul _ (fun i => p i ((update x j a) i)) (mem_univ j),e,update_self]
  ring

variable [Fintype A]

theorem refresh (p : I → A → ℝ) (f : (I → A) → ℝ) (j : I)
    (row : ∑ a, p j a = 1) :
    (∑ x, weight p x * (∑ a, p j a * f (update x j a))) = ∑ x, weight p x * f x := by
  let e : ((I → A) × A) ≃ ((I → A) × A) :=
    ⟨exchange j, exchange j, undo j, undo j⟩
  have h := Fintype.sum_equiv e
    (fun z => weight p z.1 * p j z.2 * f (update z.1 j z.2))
    (fun z => weight p z.1 * p j z.2 * f z.1)
    (by
      rintro ⟨x,a⟩
      change weight p x * p j a * f (update x j a) =
        weight p (update x j a) * p j (x j) * f (update x j a)
      rw [exchange_weight])
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only at h
  have hr : (∑ x, ∑ a, weight p x * p j a * f x) = ∑ x, weight p x * f x := by
    apply sum_congr rfl
    intro x _
    rw [← sum_mul,← mul_sum,row,mul_one]
  rw [← hr,← h]
  simp only [mul_sum,mul_assoc]

theorem row_average (p : I → A → ℝ) (f : (I → A) → ℝ) (j : I)
    (nonneg : ∀ i a, 0 ≤ p i a) (law : ∀ i, ∑ a, p i a = 1)
    {b : ℝ} (bound : ∀ x, ∑ a, p j a * f (update x j a) ≤ b) :
    (∑ x, weight p x * f x) ≤ b := by
  rw [← refresh p f j (law j)]
  have t : ∑ x, weight p x = 1 := by
    unfold weight
    rw [← Fintype.prod_sum (κ := fun _ => A) p]
    simp [law]
  calc
    _ ≤ ∑ x, weight p x * b := sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_left (bound x) (prod_nonneg (fun i _ => nonneg i (x i))))
    _ = _ := by rw [← sum_mul,t,one_mul]

abbrev Point := ℝ × ℝ
def Near (e : ℝ) (v : Point) := |v.1| ≤ 3*e ∧ |v.2| ≤ 3*e
def d2 (v w : Point) := (v.1-w.1)^2 + (v.2-w.2)^2
def index (e x : ℝ) := ⌊(x+3*e)/e⌋₊

theorem in_range {e x : ℝ} (he : 0 < e) (hx : |x| ≤ 3*e) :
    index e x ∈ range 7 := by
  have b : (x + 3*e)/e ≤ 6 := (div_le_iff₀ he).mpr (by linarith [abs_le.mp hx])
  have h := Nat.floor_mono b
  norm_num at h
  exact mem_range.mpr (Nat.lt_succ_of_le h)

theorem in_bin {e x y : ℝ} (he : 0 < e) (hx : |x| ≤ 3*e) (hy : |y| ≤ 3*e)
    (same : index e x = index e y) : (x-y)^2 ≤ e^2 := by
  have t := Geometry.same_nat_bin (x := x+3*e) (y := y+3*e) he
    (by linarith [abs_le.mp hx]) (by linarith [abs_le.mp hy]) same
  rw [add_sub_add_right_eq_sub] at t
  simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) t 2)

variable {D : Type} [DecidableEq D]

/-- One distinct length per small square. Multiple spacer words
of that length can still share it. -/
theorem local_cap (p : A → ℝ) (f : A → Point) (len : A → D)
    (G : Finset A) {e b : ℝ} (he : 0 < e) (hb : 0 ≤ b)
    (pos : ∀ a, 0 ≤ p a) (atom : ∀ d, (∑ a with len a = d, p a) ≤ b)
    (inside : ∀ a ∈ G, Near e (f a))
    (apart : ∀ a ∈ G, ∀ a' ∈ G, len a ≠ len a' → 2*e^2 < d2 (f a) (f a')) :
    (∑ a ∈ G, p a) ≤ 49*b := by
  let code := fun a => (index e (f a).1, index e (f a).2)
  let grid := range 7 ×ˢ range 7
  have land : ∀ a ∈ G, code a ∈ grid := fun a ha =>
    mem_product.mpr ⟨in_range he (inside a ha).1,in_range he (inside a ha).2⟩
  have cap : ∀ c ∈ grid, ∑ a ∈ G with code a = c, p a ≤ b := by
    intro c _
    let F := G.filter (fun a => code a = c)
    by_cases h : F.Nonempty
    · obtain ⟨a,ha⟩ := h
      obtain ⟨ha1,ha2⟩ := mem_filter.mp ha
      have sub : F ⊆ univ.filter (fun a' => len a' = len a) := by
        intro a' ha'
        obtain ⟨ha'1,ha'2⟩ := mem_filter.mp ha'
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        by_contra neq
        have gap := apart a' ha'1 a ha1 neq
        have eq := ha'2.trans ha2.symm
        have x := in_bin he (inside a' ha'1).1 (inside a ha1).1 (congrArg Prod.fst eq)
        have y := in_bin he (inside a' ha'1).2 (inside a ha1).2 (congrArg Prod.snd eq)
        unfold d2 at gap
        linarith
      exact (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => pos x)).trans (atom _)
    · change ∑ a ∈ F, p a ≤ b
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
      exact hb
  rw [← sum_fiberwise_of_maps_to land p]
  have t := sum_le_card_nsmul grid _ _ cap
  norm_num [grid,nsmul_eq_mul] at t
  exact t

def Separated (len : A → D) (out : (I → A) → Point) (j : I)
    (large : (I → A) → Prop) (e : ℝ) :=
  ∀ x a a', large (update x j a) → large (update x j a') → len a ≠ len a' →
    2*e^2 < d2 (out (update x j a)) (out (update x j a'))

theorem candidate (p : I → A → ℝ) (len : A → D) (out : (I → A) → Point)
    (j : I) (large : (I → A) → Prop) [DecidablePred large]
    {e b : ℝ} (he : 0 < e) (hb : 0 ≤ b)
    (pos : ∀ i a, 0 ≤ p i a) (law : ∀ i, ∑ a, p i a = 1)
    (atom : ∀ d, (∑ a with len a = d, p j a) ≤ b)
    (apart : Separated len out j large e)
    [∀ x, Decidable (Near e (out x))] :
    (∑ x, weight p x * (if Near e (out x) ∧ large x then 1 else 0)) ≤ 49*b := by
  apply row_average p _ j pos law
  intro x
  let G := univ.filter fun a => Near e (out (update x j a)) ∧ large (update x j a)
  have t := local_cap (p j) (fun a => out (update x j a)) len G he hb (pos j) atom
    (fun a ha => (mem_filter.mp ha).2.1)
    (fun a ha a' ha' => apart x a a' (mem_filter.mp ha).2.2 (mem_filter.mp ha').2.2)
  simpa [G, sum_filter, mul_ite] using t

/-- Times i and i+1 suffice after choosing a large branch gap.
We estimate intersections with a large tail, not probabilities
conditioned on which tail happens to be large. -/
theorem two_candidates (p : I → A → ℝ) (len : A → D) (out : (I → A) → Point)
    (j k : I) (G H : (I → A) → Prop)
    {e b : ℝ} (he : 0 < e) (hb : 0 ≤ b)
    (pos : ∀ i a, 0 ≤ p i a) (law : ∀ i, ∑ a, p i a = 1)
    (atom : ∀ i d, (∑ a with len a = d, p i a) ≤ b)
    (tails : ∀ x, G x ∨ H x)
    (ga : Separated len out j G e) (ha : Separated len out k H e)
    [∀ x, Decidable (Near e (out x))] :
    (∑ x, weight p x * (if Near e (out x) then 1 else 0)) ≤ 98*b := by
  classical
  have a := candidate p len out j G he hb pos law (atom j) ga
  have c := candidate p len out k H he hb pos law (atom k) ha
  have t := add_le_add a c
  rw [← sum_add_distrib] at t
  refine le_trans ?_ (t.trans (by linarith))
  apply sum_le_sum
  intro x _
  have z : 0 ≤ weight p x := prod_nonneg (fun i _ => pos i (x i))
  rcases tails x with h|h
  · by_cases near : Near e (out x) <;> by_cases h' : H x <;>
      simp [near,h,h',z]
  · by_cases near : Near e (out x) <;> by_cases h' : G x <;>
      simp [near,h,h',z]

def q2 (x : Point) := x.1^2 + x.2^2

theorem large_tail (a b : Point) {σ : ℝ}
    (large : σ^2 < d2 a b) :
    (σ/2)^2 < q2 a ∨ (σ/2)^2 < q2 b := by
  unfold d2 at large
  unfold q2
  by_contra! h
  nlinarith [sq_nonneg (a.1+b.1),sq_nonneg (a.2+b.2)]

/-- Chord separation greater than 2 sqrt(2)/T on a tail whose
norm is greater than σ/2 puts distinct dates in different small bins. -/
theorem scale_rotation {T e σ v dist : ℝ}
    (ht : 0 < T) (link : T*e = σ) (tail : (σ/2)^2 < v)
    (rotation : 8*v ≤ T^2*dist) :
    2*e^2 < dist := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ T^2 by positivity)
  rw [← link] at tail
  nlinarith


def moved (offset : Point) (c s : ℝ) (v : Point) : Point :=
  (offset.1 + c*v.1 - s*v.2, offset.2 + s*v.1 + c*v.2)

theorem chord (offset v : Point) (c s u w : ℝ) :
    d2 (moved offset c s v) (moved offset u w v) =
      ((c-u)^2+(s-w)^2)*q2 v := by
  unfold d2 moved q2
  simp only
  ring

theorem spacer_chord (offset v : Point) {c s u w T e σ : ℝ}
    (ht : 0 < T) (link : T*e = σ) (tail : (σ/2)^2 < q2 v)
    (record : 8 ≤ T^2*((c-u)^2+(s-w)^2)) :
    2*e^2 < d2 (moved offset c s v) (moved offset u w v) := by
  rw [chord]
  apply scale_rotation ht link tail
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right record (by unfold q2; positivity)

end RandomClock.Spacer

#print axioms RandomClock.Spacer.undo
#print axioms RandomClock.Spacer.exchange_weight
#print axioms RandomClock.Spacer.refresh
#print axioms RandomClock.Spacer.row_average
#print axioms RandomClock.Spacer.in_range
#print axioms RandomClock.Spacer.in_bin
#print axioms RandomClock.Spacer.local_cap
#print axioms RandomClock.Spacer.candidate
#print axioms RandomClock.Spacer.two_candidates
#print axioms RandomClock.Spacer.large_tail
#print axioms RandomClock.Spacer.scale_rotation
#print axioms RandomClock.Spacer.chord
#print axioms RandomClock.Spacer.spacer_chord
