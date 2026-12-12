import CarryPremium

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J : Type} [Fintype I] [Fintype J]

def edgeRatios (B : Pair J) := insert (0:ℝ)
  ((univ.filter fun i => B.right.p i < B.left.p i).image fun i => B.right.p i / B.left.p i)

def nearest (B : Pair J) := (edgeRatios B).max' (insert_nonempty _ _)

theorem near_zero (B : Pair J) : 0 ≤ nearest B :=
  le_max' (edgeRatios B) _ (mem_insert_self _ _)

theorem near_member (B : Pair J) :
    nearest B = 0 ∨ ∃ i, B.right.p i < B.left.p i ∧ nearest B = B.right.p i / B.left.p i := by
  have v : nearest B ∈ edgeRatios B := max'_mem _ _
  rcases mem_insert.mp v with w|w
  · exact Or.inl w
  obtain ⟨i,k,d⟩ := mem_image.mp w
  exact Or.inr ⟨i,(mem_filter.mp k).2,d.symm⟩

theorem near_below_one (B : Pair J) : nearest B < 1 := by
  rcases near_member B with e|⟨i,w,d⟩
  · rw [e]; norm_num
  · rw [d]; exact (div_lt_one ((B.right.nn _).trans_lt w)).mpr w

theorem near_contains (B : Pair J) (i : J) (h : B.right.p i < B.left.p i) :
    B.right.p i / B.left.p i ≤ nearest B :=
  le_max' (edgeRatios B) _ (mem_insert_of_mem (mem_image.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))

theorem near_positive (B : Pair J) (s : Shared B) (d : tieMass B < 1) :
    0 < nearest B := by
  have w : ∃ i, B.right.p i < B.left.p i := by
    by_contra! r
    have g := (sum_eq_sum_iff_of_le (s := univ) (f := B.left.p) (g := B.right.p)
      (fun i _ => r i)).mp (B.left.total.trans B.right.total.symm)
    have e : tieMass B = 1 := by
      exact (sum_congr rfl (fun i u => by simp [tie,g i u] :
        ∀ i ∈ univ, tie (B.left.p i) (B.right.p i) = B.left.p i)).trans B.left.total
    exact d.ne e
  obtain ⟨i,e⟩ := w
  have k := (B.right.nn _).trans_lt e
  exact (div_pos (s _ k) k).trans_le (near_contains B _ e)

theorem sweep_upper (A : Pair I) (B : Pair J) :
    sweep A B ≤ deficit A (nearest B) := by
  have d (j : J) : branchFee A (B.left.p j) (B.right.p j) ≤
      B.left.p j * deficit A (nearest B) := by
    unfold branchFee
    split
    · rename_i w
      exact mul_le_mul_of_nonneg_left (deficit_mono _ (near_contains _ _ w)) (B.left.nn _)
    · exact mul_nonneg (B.left.nn _) (deficit_nonneg _ _)
  exact (sum_le_sum (s := univ) fun j _ => d j).trans_eq (by rw [← sum_mul,B.left.total,one_mul])

theorem sweep_lower (B : Pair J) :
    ∃ w : ℝ, 0 < w ∧ ∀ (I : Type) [Fintype I] (A : Pair I),
      w*deficit A (nearest B) ≤ sweep A B := by
  rcases near_member B with e|⟨i,v,e⟩
  · exact ⟨1,zero_lt_one,fun _ _ A => by
      rw [e,deficit_zero,mul_zero]; exact sweep_pos _ _⟩
  · refine ⟨B.left.p i,(B.right.nn _).trans_lt v,fun I _ A => ?_⟩
    have u : branchFee A (B.left.p i) (B.right.p i) ≤ sweep A B :=
      single_le_sum (f := fun j => branchFee A (B.left.p j) (B.right.p j))
        (fun _ _ => fee_pos _ (B.left.nn _) _) (mem_univ i)
    simpa [branchFee,e,v] using u

theorem premium_floor (A : Pair I) (B : Pair J) :
    tieMass B*tv A ≤ premium A B := by
  rw [premium_split]
  linarith [sweep_pos A B,sweep_pos (flipPair A) (flipPair B)]

theorem premium_upper (A : Pair I) (B : Pair J) :
    premium A B ≤ tieMass B*tv A + deficit A (nearest B) +
      deficit (flipPair A) (nearest (flipPair B)) := by
  rw [premium_split]
  exact add_le_add (add_le_add le_rfl (sweep_upper _ _)) (sweep_upper _ _)

theorem premium_sides (B : Pair J) :
    ∃ w : ℝ, 0 < w ∧ ∀ (I : Type) [Fintype I] (A : Pair I),
      w*(deficit A (nearest B)+deficit (flipPair A) (nearest (flipPair B))) ≤
        premium A B - tieMass B*tv A := by
  obtain ⟨u,a,h⟩ := sweep_lower B
  obtain ⟨v,b,k⟩ := sweep_lower (flipPair B)
  refine ⟨min u v,lt_min a b,fun I _ A => ?_⟩
  rw [mul_add,premium_split]
  have x := (mul_le_mul_of_nonneg_right (min_le_left u v)
      (deficit_nonneg _ _)).trans (h _ A)
  have y := (mul_le_mul_of_nonneg_right (min_le_right u v)
      (deficit_nonneg _ _)).trans (k _ (flipPair A))
  linarith

theorem zero_premium (A : Pair I) (B : Pair J) :
    premium A B ≤ 0 ↔
      (0 < tieMass B → tv A = 0) ∧
      (∀ i, nearest B*A.right.p i ≤ A.left.p i) ∧
      (∀ i, nearest (flipPair B)*A.left.p i ≤ A.right.p i) := by
  rw [show (∀ i, nearest B*A.right.p i ≤ A.left.p i) ↔
       deficit A (nearest B) = 0 from (deficit_iff _ _).symm,
      show (∀ i, nearest (flipPair B)*A.left.p i ≤ A.right.p i) ↔
       deficit (flipPair A) (nearest (flipPair B)) = 0 from
       (deficit_iff (flipPair A) _).symm]
  constructor
  · intro h
    have l := (premium_floor A B).trans h
    have g := mul_nonneg (root_pos B) (tv_nonneg A)
    obtain ⟨w,p,r⟩ := premium_sides B
    have d := r _ A
    have e := deficit_nonneg A (nearest B)
    have f := deficit_nonneg (flipPair A) (nearest (flipPair B))
    have k : deficit A (nearest B)+deficit (flipPair A) (nearest (flipPair B)) ≤ 0 :=
      le_of_mul_le_mul_left (by rw [mul_zero]; linarith) p
    refine ⟨fun u => ?_,by linarith,by linarith⟩
    exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; exact l) u) (tv_nonneg _)
  · rintro ⟨a,l,r⟩
    have k : tieMass B*tv A = 0 := by
      rcases eq_or_lt_of_le (root_pos B) with e|e
      · rw [← e,zero_mul]
      · rw [a e,mul_zero]
    linarith [premium_upper A B]

theorem tail_ratio_bound (A : Pair I) {x : ℝ} (l : 0 ≤ x) (y : ℝ) :
    tail A x y ≤ pp (x-y)+x*tv A := by
  have h (i : I) : pp (x*A.left.p i-y*A.right.p i) ≤
      A.right.p i*pp (x-y)+x*pp (1*A.left.p i-1*A.right.p i) := by
    rw [← pp_mul (A.right.nn i),← pp_mul l]
    exact le_trans (le_of_eq (congrArg pp (by ring :
      x*A.left.p i-y*A.right.p i =
        A.right.p i*(x-y)+x*(1*A.left.p i-1*A.right.p i)))) (pp_add _ _)
  exact (sum_le_sum (s := univ) fun i _ => h i).trans_eq
    (by rw [sum_add_distrib,← sum_mul,← mul_sum,A.right.total,one_mul];rfl)

theorem premium_tv (A : Pair I) (B : Pair J) : premium A B ≤ tv A := by
  rw [premium,sub_le_iff_le_add,add_comm,fixed_swap,fixed]
  exact (sum_le_sum fun j _ => tail_ratio_bound A (B.left.nn j) (B.right.p j)).trans_eq
    (by simp [sum_add_distrib,← sum_mul,tv,tail,B.left.total])

theorem price_ties (A : Pair I) (B : Pair J) (e : 0 < tieMass B) :
    premium A B ≤ 0 ↔ tv A ≤ 0 :=
  ⟨fun h => ((zero_premium _ _).mp h |>.1 e).le,fun h => (premium_tv _ _).trans h⟩

end Carry

#print axioms Carry.near_zero
#print axioms Carry.near_member
#print axioms Carry.near_below_one
#print axioms Carry.near_contains
#print axioms Carry.near_positive
#print axioms Carry.sweep_upper
#print axioms Carry.sweep_lower
#print axioms Carry.premium_floor
#print axioms Carry.premium_upper
#print axioms Carry.premium_sides
#print axioms Carry.zero_premium
#print axioms Carry.tail_ratio_bound
#print axioms Carry.premium_tv
#print axioms Carry.price_ties
