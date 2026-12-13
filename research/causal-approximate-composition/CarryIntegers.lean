import CarryInteger

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [Fintype M] {n b : ℕ} [NeZero n] {x y z : ℝ}

def priceTests (b : ℕ) (x y z : ℝ) : Tests :=
  [(1,x),(1/b,1-1/b+y/b),(b,z)]

def leftCost (b : ℕ) (A : Pair I) := b*deficit A (1/b)
def rightCost (b : ℕ) (A : Pair I) := b*deficit (flipPair A) (1/b)

theorem price_clean (a : 1 ≤ b) (l : 0 ≤ x) (m : 0 ≤ y) (r : 0 ≤ z) :
    Clean (priceTests b x y z) := by
  have t : (1:ℝ) ≤ b := by exact_mod_cast a
  have f := zero_lt_one.trans_le t
  have g := (div_le_iff₀ f).mpr (show (1:ℝ) ≤ 1*b by simpa)
  have j := div_nonneg zero_le_one f.le
  have h := div_nonneg m f.le
  intro u v
  simp only [priceTests,List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl|rfl <;> simp only <;> constructor <;>
    first | linarith | constructor <;> linarith

theorem price_met (a : 1 ≤ b) (p q : Law I) :
    TestsMet (priceTests b x y z) q p ↔
    let A := (⟨p,q⟩ : Pair I)
    tv A ≤ x ∧ leftCost b A ≤ y ∧ rightCost b A ≤ z := by
  have t : (1:ℝ) ≤ b := by exact_mod_cast a
  have f := zero_lt_one.trans_le t
  let A := (⟨p,q⟩ : Pair I)
  have h : profile A (1/b) ≤ 1-1/b+y/b ↔ leftCost b A ≤ y := by
    rw [leftCost,deficit_price,mul_comm,← le_div_iff₀ f]
    constructor <;> intro u <;> linarith
  have r : rightCost b A = profile A b := by
    rw [rightCost,reverse_price A (by positivity),one_div,one_div,inv_inv,
      ← mul_assoc,mul_inv_cancel₀ f.ne',one_mul]
  simp only [priceTests,TestsMet,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  change profile A 1 ≤ x ∧ _ ↔ tv A ≤ x ∧ leftCost b A ≤ y ∧ rightCost b A ≤ z
  rw [r,← h]
  rfl

theorem floor_gap (h : 0 ≤ x) (i j : ℕ) :
    (i:ℝ) ≤ j+x ↔ i ≤ j+⌊x⌋₊ := by
  constructor
  · intro g
    by_contra! u
    have t : (j:ℝ)+↑⌊x⌋₊+1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt u)
    linarith [Nat.lt_floor_add_one x]
  · intro g
    have u : (i:ℝ) ≤ j+↑⌊x⌋₊ := by exact_mod_cast g
    linarith [Nat.floor_le h]

theorem price_rank (a : 1 ≤ b) (l : 0 ≤ x) (m : 0 ≤ y) (r : 0 ≤ z)
    (h : ℕ) (i : Fin n) :
    UpTo n b ⌊n*x⌋₊ ⌊n*y⌋₊ ⌊n*z⌋₊ h (rank i) ↔
    cdf (increments (uniform n) (hull_rising (n_large n) (price_clean a l m r))) i ≤
      (h:ℝ)/n := by
  have f : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have g := n_real n
  have q : ramp 1 x ((rank i:ℝ)/n) ≤ (h:ℝ)/n ↔ rank i ≤ h+⌊n*x⌋₊ := by
    rw [← floor_gap (by positivity)]
    unfold ramp
    field_simp
    constructor <;> intro e <;> linarith
  have s : ramp (1/b) (1-1/b+y/b) ((rank i:ℝ)/n) ≤ (h:ℝ)/n ↔ rank i ≤ b*h+⌊n*y⌋₊ := by
    rw [← floor_gap (by positivity),Nat.cast_mul]
    unfold ramp
    field_simp
    constructor <;> intro e <;> linarith
  have v : ramp b z ((rank i:ℝ)/n) ≤ (h:ℝ)/n ↔ n-h ≤ b*(n-rank i)+⌊n*z⌋₊ := by
    have e := floor_gap (show 0 ≤ n*z by positivity) n (h+b*(n-rank i))
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (rank_cap i)] at e
    rw [show n-h ≤ b*(n-rank i)+⌊n*z⌋₊ ↔ n ≤ h+b*(n-rank i)+⌊n*z⌋₊ by omega,← e]
    unfold ramp
    field_simp
    constructor <;> intro k <;> linarith
  rw [UpTo,increments_below,uniform_rank,hull_le,end_ramp,
      and_iff_right (div_nonneg (Nat.cast_nonneg _) g.le)]
  simp only [priceTests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,q,s,v]

theorem price_width (a : 1 ≤ b) (l : 0 ≤ x) (m : 0 ≤ y) (r : 0 ≤ z) :
    Feasible (uniform n) fare 0 (TestsMet (priceTests b x y z) (uniform n)) M ↔
      Reaches n b ⌊n*x⌋₊ ⌊n*y⌋₊ ⌊n*z⌋₊ (Fintype.card M) := by
  obtain ⟨k,s,W⟩ := up_walk n b ⌊n*x⌋₊ ⌊n*y⌋₊ ⌊n*z⌋₊
  have e := test_floor (price_clean a l m r) (n_large n) (peak_line n)
  have h := walk_keys W (e.least _ e.kept) (price_rank a l m r)
  rw [key_count fare_mono uniform_full e h,Fintype.card_fin,← reaches_width W a]

end Carry

#print axioms Carry.price_clean
#print axioms Carry.price_met
#print axioms Carry.floor_gap
#print axioms Carry.price_rank
#print axioms Carry.price_width
