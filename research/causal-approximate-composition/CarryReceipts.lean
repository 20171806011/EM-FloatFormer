import CarryJumps

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n k : ℕ} [NeZero n] {M : Type} [Fintype M]

theorem exact_half_box : symmetricBox (le_refl 2) = halfMirror := by
  unfold symmetricBox halfMirror
  norm_num

omit [NeZero n] in
theorem uneven_split (a : 0 < k) (v : n = 4*(2^k-1)) (g : ℕ) :
    ¬ FitsAt n 2 1 3 g 0 (2*k) := by
  intro fit
  have bound := fit (k+1) 0 (k-1) (by omega)
  have t := two_stretch (k+1)
  have u := two_stretch (k-1)
  have h : 2*2^(k-1:ℕ) = 2^k := by
    rw [← pow_succ',Nat.sub_add_cancel a]
  rw [stretch_linear 2 3,zero_mul] at bound
  rw [pow_succ] at t
  have w : 0 < 2^(k-1:ℕ) := by positivity
  omega

theorem two_uniform_lower (a : 0 < k) (v : n = 4*(2^k-1)) :
    let d := 1/(3*(n:ℝ))
    OneLimit (uniform n) fare 0 twoOffers halfMirror d M → 2*k+1 ≤ Fintype.card M := by
  intro d test
  obtain ⟨e,u,w⟩ := small_tolerance n
  obtain ⟨p,h,i,m,r⟩ := two_offer_lower uniform_full e test
  obtain ⟨f,G,y,t⟩ := names_suffice fare_mono uniform_full i
  let A : Pair (Fin n) := ⟨p,uniform n⟩
  have left : leftCost 2 A ≤ 2*d := by
    simp only [leftCost, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left m (by norm_num)
  rw [← exact_half_box,symmetric_gap] at r
  have z : 0 ≤ leftCost 2 A := mul_nonneg (Nat.cast_nonneg _) (deficit_nonneg _ _)
  have right : rightCost 2 A ≤ (2+1:ℝ)*d := by
    push_cast at r
    exact le_trans (le_add_of_nonneg_left z) r
  have met : TestsMet (priceTests 2 (tv A) (2*d) ((2+1:ℝ)*d)) (uniform n)
      (outputLaw (uniform n) (pureLaw ∘ f) G) := by
    rw [t]
    exact (price_met (by decide : 1 ≤ (2:ℕ)) p _).mpr ⟨le_rfl,left,right⟩
  have l : 0 ≤ d := e
  have b := (price_width (M := M) (by decide : 1 ≤ (2:ℕ)) (tv_nonneg A)
    (show 0 ≤ 2*d by positivity) (show 0 ≤ (2+1:ℝ)*d by positivity)).mp ⟨_,_,y,met⟩
  rw [show ⌊(n:ℝ)*(2*d)⌋₊ = 0 from w,show ⌊(n:ℝ)*((2+1:ℝ)*d)⌋₊ = 1 from u] at b
  unfold Reaches at b
  by_contra! bad
  exact uneven_split a v _ (fits_extend (by decide) b (by omega))

/-- The very same two offered challenges also witness the additive
one-name gap for uniform sources. All scores have one absolute cap. -/
theorem priced_uniform (a : 0 < k) (v : n = 4*(2^k-1)) (M : Type) [Fintype M] :
    let d := 1/(3*(n:ℝ))
    (OneLimit (uniform n) fare 0 (fun C => C = halfMirror) halfMirror d M ↔
      2*k ≤ Fintype.card M) ∧
    (OneLimit (uniform n) fare 0 twoOffers halfMirror d M ↔
      2*k+1 ≤ Fintype.card M) := by
  intro d
  have w : 0 ≤ d := (small_tolerance n).1
  obtain ⟨l,r⟩ := extra_is_sharp a v M
  unfold ForOne at l
  unfold ForEvery at r
  rw [exact_half_box] at l r
  exact ⟨(one_offer uniform_full w).trans l,
    two_uniform_lower a v,fun z => two_offer_upper uniform_full w (r.mpr z)⟩

end Carry

#print axioms Carry.exact_half_box
#print axioms Carry.uneven_split
#print axioms Carry.two_uniform_lower
#print axioms Carry.priced_uniform
