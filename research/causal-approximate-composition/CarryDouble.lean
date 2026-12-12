import CarryPairCost
import CarryPath
import CarryOrdered

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [LinearOrder I] [Fintype M]
variable {p q : Law I} {h : M → I} {c u : I → ℝ} {b d x : ℝ}

theorem capacity_nn (q : Law I) (c : I → ℝ) (b : ℝ) (h : M → I) (i : I) :
    0 ≤ capacity q c b h i := le_max' _ _ (mem_insert_self _ _)

theorem cap_member (q : Law I) {i : I} (m : M) (w : c (h m) ≤ c i+b) :
    cdf q (h m) ≤ capacity q c b h i :=
  le_max' (available q c b h i) _ (mem_insert_of_mem (mem_image.mpr
    ⟨m,mem_filter.mpr ⟨mem_univ _,w⟩,rfl⟩))

theorem cap_levels (p0 : beneath p (capacity q c b h)) :
    ∃ f : M → ℝ, ∀ i, capacity q c b h i < 1 → ∃ m, f m = capacity q c b h i := by
  have k := p0 (topI q)
  rw [cdf_top] at k
  rcases cap_source q c b h (topI q) with w|⟨m,_,u⟩
  · linarith
  refine ⟨fun r => if r=m then 0 else cdf q (h r),fun i g => ?_⟩
  rcases cap_source q c b h i with e|⟨r,_,e⟩
  · exact ⟨m,by simp [e]⟩
  have t : r ≠ m := by rintro rfl; linarith
  exact ⟨r,by simp [t,e]⟩

/-- Keep all old thresholds. For each level below one install at most
one extra threshold, the first record whose prefix exceeds that level + d. -/
theorem double_capacity (p0 : beneath p (capacity q c b h))
    (o : Monotone c) (s : 0 ≤ b) (e : 0 ≤ d) :
    ∃ t : M ⊕ M → I, ∀ i, capacity q c b h i ≤ capacity q c b t i ∧
      (capacity q c b h i + d < cdf q i → capacity q c b h i + d ≤ capacity q c b t i) := by
  obtain ⟨f,g⟩ := cap_levels p0
  let R (m : M) := univ.filter fun j => f m + d < cdf q j
  let t (m : M) := if v : (R m).Nonempty then (R m).min' v else topI q
  let y := Sum.elim h t
  refine ⟨y,fun i => ⟨?_,?_⟩⟩
  · rcases cap_source q c b h i with u|⟨m,k,z⟩
    · rw [u]; exact capacity_nn _ _ _ _ _
    rw [z]
    exact cap_member q (Sum.inl m) k
  intro w
  obtain ⟨m,k⟩ := g i (by linarith [cdf_le q i])
  have a : i ∈ R m := mem_filter.mpr ⟨mem_univ _,by rw [k];exact w⟩
  have r : (R m).Nonempty := ⟨i,a⟩
  have l : t m ≤ i := by rw [show t m = (R m).min' r from dite_eq_left r]; exact min'_le _ _ a
  have z : t m ∈ R m := by rw [show t m = (R m).min' r from dite_eq_left r]; exact min'_mem _ _
  rw [← k]
  exact (mem_filter.mp z).2.le.trans
    (cap_member (h := y) q (Sum.inr m) ((o l).trans (le_add_of_nonneg_right s)))

omit [Fintype M] in
theorem low_cost (p q : Law I) (x : ℝ) (i : I) :
    x*cdf q i - cdf p i ≤ deficit (⟨p,q⟩ : Pair I) x := by
  have a := reward_le (⟨q,p⟩ : Pair I) x 1 (low i) (low_range i)
  change x*value q (low i) - 1*value p (low i) ≤ _ at a
  rw [low_value,low_value,one_mul] at a
  exact a

omit [Fintype M] in
theorem high_cost (p q : Law I) (x : ℝ) (i : I) :
    x*(1-cdf p i)-(1-cdf q i) ≤ deficit (flipPair (⟨p,q⟩ : Pair I)) x := by
  have a := reward_le (⟨p,q⟩ : Pair I) x 1 (high i) (high_range i)
  change x*value p (high i) - 1*value q (high i) ≤ _ at a
  rw [high_value,high_value,one_mul] at a
  exact a

omit [Fintype M] in
theorem short_ends (g : Minimal q p u) (full : ∀ i, 0 < q.p i)
    (a : 0 < x) (r : x < 1) (e : 0 ≤ d)
    (cuts : ∀ i, x*cdf q i-u i ≤ d ∧ x*(1-u i)-(1-cdf q i) ≤ d) :
    deficit (⟨p,q⟩ : Pair I) x ≤ d ∧ deficit (flipPair (⟨p,q⟩ : Pair I)) x ≤ d := by
  rw [deficit_price,reverse_price _ a,sub_le_iff_le_add,price_formula g full,
    ← le_div_iff₀' a,price_formula g full]
  refine ⟨⟨by linarith,by linarith,fun i => by linarith [(cuts i).1]⟩,div_nonneg e a.le,?_,?_⟩
  · apply (le_div_iff₀ a).mpr
    rw [sub_mul,div_mul_cancel₀ _ a.ne']; linarith
  intro i
  apply (le_div_iff₀ a).mpr
  rw [sub_mul,mul_right_comm (1/x),div_mul_cancel₀ _ a.ne']
  linarith [(cuts i).2]

omit [Fintype M] [LinearOrder I] in
theorem lower_cost {r : Law I} (k : Weaker (⟨p,q⟩ : Pair I) (⟨r,q⟩ : Pair I))
    (a : 0 < x) :
    deficit (⟨p,q⟩ : Pair I) x + deficit (flipPair (⟨p,q⟩ : Pair I)) x ≤
    deficit (⟨r,q⟩ : Pair I) x + deficit (flipPair (⟨r,q⟩ : Pair I)) x := by
  rw [deficit_price,reverse_price _ a,deficit_price,reverse_price _ a]
  exact add_le_add (sub_le_sub (k _ a.le) le_rfl)
    (mul_le_mul_of_nonneg_left (k _ (by positivity)) a.le)

omit [Fintype M] in
theorem shorten_ends {p : Law I} {v : I → ℝ}
    (old : beneath p u) (up : ∀ i, u i ≤ v i ∧ (u i+d < cdf q i → u i+d ≤ v i))
    (a : 0 < x) (r : x < 1) (e : 0 ≤ d)
    (z : deficit (⟨p,q⟩ : Pair I) x + deficit (flipPair (⟨p,q⟩ : Pair I)) x ≤ (1+x)*d)
    (i : I) : x*cdf q i-v i ≤ d ∧ x*(1-v i)-(1-cdf q i) ≤ d := by
  have w := old i
  have t := (up i).1
  rcases le_or_gt (cdf q i) (u i+d) with f|f
  · constructor
    · linarith [mul_le_mul_of_nonneg_right r.le (cdf_nn q i)]
    · linarith [mul_le_mul_of_nonneg_right r.le (sub_nonneg.mpr (cdf_le q i)),
        mul_le_mul_of_nonneg_left (show cdf q i-v i ≤ d by linarith) a.le,
        mul_le_mul_of_nonneg_right r.le e]
  have g := (up i).2 f
  constructor
  · linarith [low_cost p q x i,deficit_nonneg (flipPair (⟨p,q⟩ : Pair I)) x,
      mul_le_mul_of_nonneg_right r.le e]
  · have j := mul_le_mul_of_nonneg_left
      (show cdf p i+d ≤ v i by linarith) a.le
    linarith [high_cost p q x i,deficit_nonneg (⟨p,q⟩ : Pair I) x]

/-- No uniformity, cost spacing, or integrality assumption. One
additional name per old name protects against every finite context. -/
theorem double_suffices (a : 0 < x) (r : x < 1) (e : 0 ≤ d)
    (o : Monotone c) (s : 0 ≤ b) (full : ∀ i, 0 < q.p i)
    (old : Feasible q c b (fun p => premium (⟨p,q⟩ : Pair I) (mirror a) ≤ d) M) :
    ∃ (f : I → M ⊕ M) (G : Channel (M ⊕ M) I), Protected c b (pureLaw ∘ f) G ∧
      ContextBound (fun _ : Unit => (⟨outputLaw q (pureLaw ∘ f) G,q⟩ : Pair I)) (mirror a) d := by
  obtain ⟨F,K,z,k⟩ := old
  let p := outputLaw q F K
  obtain ⟨h,l⟩ := names_needed (p := p) (q := q) o z (fun _ => le_rfl)
  have w := capacity_iff.mpr l
  obtain ⟨t,g⟩ := double_capacity w o s e
  have y : Hits q p c b t := capacity_iff.mp (fun i => (w i).trans (g i).1)
  obtain ⟨f,G,_,u,m,v⟩ := best_thresholds o full ⟨p,y⟩
  refine ⟨f,G,(spend_test _ _).mpr u,?_⟩
  rw [mirror_premium _ _ r.le,div_le_iff₀ (by positivity),mul_comm d] at k
  have j := short_ends m full a r e (shorten_ends w g a r e k)
  exact (mirror_margin _ a r (fun i _ => full i) e).mpr
    ⟨j.1,j.2,(lower_cost (v p y) a).trans k⟩

end Carry

#print axioms Carry.capacity_nn
#print axioms Carry.cap_member
#print axioms Carry.cap_levels
#print axioms Carry.double_capacity
#print axioms Carry.low_cost
#print axioms Carry.high_cost
#print axioms Carry.short_ends
#print axioms Carry.lower_cost
#print axioms Carry.shorten_ends
#print axioms Carry.double_suffices
