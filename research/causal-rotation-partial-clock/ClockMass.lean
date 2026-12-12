import RotatingLower
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
  Round 4. Short-block mass and collision accounting.
  The finite potential and common-receipt lemmas in RotatingLower are the
  unchanged, pinned Round 3 A source; see replay.sh.
-/
noncomputable section
open Finset RotatingLower
namespace ClockMass

/-- These are *actual* bins inferred from the legal sensor on a zero-padded
    continuation; in particular ≤, not <, is the incidence test. -/
theorem closed_gap {F : Set P} {a : Bool → Bool} {d : Bool → ℝ → ℝ}
    {σ ε : ℝ} {x y : P} (ok : ReadOK F a d σ ε)
    (hx : x ∈ F) (hy : y ∈ F) (h : Near (2*σ) x y) (_he : 0 ≤ ε) :
    (x.1-y.1)^2 + (x.2-y.2)^2 ≤ 8 * ε^2 := by
  obtain ⟨p,q⟩ := read_sparse ok x hx y hy h
  have h1 := pow_le_pow_left₀ (abs_nonneg _) p 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs] at h1 h2
  nlinarith

/-- Within one x-strip of two direct frames, any distinct alias has
    y-gap greater than σ / |s|.  s is the relative sine. -/
theorem strip {x y c s ε σ : ℝ}
    (_hσ : 0 < σ) (hε : 2*ε ≤ σ) (hs : 2*ε < σ*|s|)
    (hx : |x| ≤ 2*ε) (hc : |c| ≤ 1) (hy : 2*σ < |y|)
    (test : |c*x - s*y| ≤ 2*σ → |c*x-s*y| ≤ 2*ε) :
    σ < |s| * |y| := by
  have hc' : |c*x| ≤ 2*ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hx
  have lo : 4*ε < |s*y| := by
    rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left hy.le (abs_nonneg s)]
  have hi : 2*σ < |c*x-s*y| := by
    by_contra! h
    have aux := abs_sub_le (s*y) (c*x) 0
    rw [sub_zero,sub_zero,abs_sub_comm (s*y) (c*x)] at aux
    linarith [test h]
  have aux := abs_sub_le (c*x) 0 (s*y)
  rw [sub_zero,zero_sub,abs_neg,abs_mul s y] at aux
  linarith

/-- The same angular separation serves the two-branch cancellation test.
    Squared Euclidean distances avoid a square-root endpoint convention. -/
theorem one_collision {x y a b c d ε : ℝ}
    (first : (x+a)^2 + (y+b)^2 ≤ 8*ε^2)
    (second : (x+c)^2 + (y+d)^2 ≤ 8*ε^2)
    (sep : 32*ε^2 < (a-c)^2 + (b-d)^2) : False := by
  linarith [sq_nonneg (2*x+a+c),sq_nonneg (2*y+b+d)]

theorem rotated_gap {x y a b c d : ℝ} :
    ((a*x-b*y)-(c*x-d*y))^2 + ((b*x+a*y)-(d*x+c*y))^2 =
    ((a-c)^2+(b-d)^2)*(x^2+y^2) := by ring

theorem strict_gap {x y a b c d σ ε : ℝ}
    (_spos : 0 < σ) (h :
      8*ε^2 < ((a-c)^2+(b-d)^2)*σ^2)
    (hxy : 4*σ^2 < x^2+y^2) :
    32*ε^2 < ((a*x-b*y)-(c*x-d*y))^2 + ((b*x+a*y)-(d*x+c*y))^2 := by
  rw [rotated_gap]
  nlinarith [mul_le_mul_of_nonneg_left hxy.le
    (show 0 ≤ (a-c)^2+(b-d)^2 by positivity)]

/-- K x K test on the n cuts [n,2n), gain 32ε/n. No regularity of
    the input-dependent controller is a premise. -/
theorem block_mass {L : ℕ → Type} [∀ t, Fintype (L t)]
    (S : ∀ t, L t → Set P) (n K : ℕ) {T ε : ℝ}
    (ini : ∃ j, (0,0) ∈ S 0 j)
    (st : ∀ t < 2*n, Step (S t) (S (t+1)) (block T))
    (endok : ∀ j, Small (S (2*n) j) ε)
    (hn : 0 < (n:ℝ)) (hk : 0 < K) (hT : 0 < T) (he : 0 < ε)
    (budget : 128*T*ε ≤ (n:ℝ))
    (gridmax : 512*T*ε*(K:ℝ) ≤ (n:ℝ)^2) :
    (n:ℝ)*(K:ℝ)^2 ≤
      4 * ∑ j ∈ Finset.range (2*n), (Fintype.card (L j):ℝ) := by
  classical
  let I := Finset.Ico n (2*n)
  let Q := I.filter fun j => (Fintype.card (L j):ℝ) ≤ (1/2:ℝ)*(K*K:ℝ)
  let C := I.filter fun j => ¬ (Fintype.card (L j):ℝ) ≤ (1/2:ℝ)*(K*K:ℝ)
  have sb : I ⊆ Finset.range (2*n) := fun _ hj =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have p : 0 ≤ (block T).1 ∧ 0 ≤ (block T).2 := by
    unfold block; dsimp; constructor <;> positivity
  have room : 32*ε / (n:ℝ) ≤ (1-(1/2:ℝ))*(9/(16*T)) := by
    field_simp; linarith
  have ok (j : ℕ) (hj : j ∈ Q) :
      (K:ℝ) * (32*ε / (n:ℝ)) ≤ (j:ℝ)*(9/(16*T))*(1/2) := by
    have a : (n:ℝ) ≤ j := by
      exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left a hn.le]
  have thin := selected_cuts S (2*n) K K (β:=1/2) (h:=32*ε/(n:ℝ)) (δ:=1/2)
    Q (Finset.Subset.trans (Finset.filter_subset _ I) sb)
    ini st endok hk hk p (by norm_num) (by positivity) room room ok ok
    (fun _ hj => (Finset.mem_filter.mp hj).2)
  have limit : 4 * (Q.card:ℝ) ≤ (n:ℝ) := by
    field_simp at thin
    linarith
  have size : (Q.card:ℝ) + C.card = (n:ℝ) := by
    have z : Q.card + C.card = n := by
      dsimp [Q,C,I]
      rw [Finset.card_filter_add_card_filter_not,Nat.card_Ico]
      omega
    exact_mod_cast z
  have low : (C.card:ℝ)*((1/2:ℝ)*(K*K:ℝ)) ≤
      ∑ j ∈ Finset.range (2*n), (Fintype.card (L j):ℝ) := by
    calc
      _ = ∑ _j ∈ C, ((1/2:ℝ)*(K*K:ℝ)) := by simp
      _ ≤ ∑ j ∈ C, (Fintype.card (L j):ℝ) :=
        Finset.sum_le_sum fun j hj => (not_le.mp (Finset.mem_filter.mp hj).2).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Subset.trans (Finset.filter_subset _ I) sb)
        (fun _ _ _ => Nat.cast_nonneg _)
  have c : (n:ℝ) ≤ 2 * C.card := by linarith
  nlinarith [mul_le_mul_of_nonneg_right c (sq_nonneg (K:ℝ))]

theorem mass_constant {n K T W ε : ℝ}
    (gridmin : n^2 ≤ 1024*T*ε*K)
    (hn : 0 < n) (ht : 0 < T) (seq : T^3*ε^2 = 1)
    (bound : n*K^2 ≤ 4*W) :
    n^5*T ≤ 2^22 * W := by
  have t := pow_le_pow_left₀ (sq_nonneg n) gridmin 2
  have u := mul_le_mul_of_nonneg_right t (show 0 ≤ n*T by positivity)
  have id : (1024*T*ε*K)^2*(n*T) = 2^20*(T^3*ε^2)*(n*K^2) := by ring
  rw [id,seq] at u
  linarith

/-- p old classes; append the same d-spacer and choose one of two
    branches. Different lengths cannot cancel the same ordered pair. -/
theorem union_growth (S D : Finset ℕ) (f g : ℕ → ℕ → ℕ)
    (hd : D.Nonempty) (many : 2*S.card ≤ D.card)
    (left : ∀ d ∈ D, Set.InjOn (f d) S)
    (right : ∀ d ∈ D, Set.InjOn (g d) S)
    (uniq : ∀ i ∈ S, ∀ j ∈ S, ∀ d ∈ D, ∀ e ∈ D,
      f d i = g d j → f e i = g e j → d = e) :
    ∃ d ∈ D, 3*S.card ≤ 2*(S.image (f d) ∪ S.image (g d)).card := by
  let B (d : ℕ) := (S ×ˢ S).filter (fun ij => f d ij.1 = g d ij.2)
  have dis : (↑D : Set ℕ).PairwiseDisjoint B := by
    intro d hd' e he hne
    apply Finset.disjoint_left.mpr
    intro ij h1 h2
    obtain ⟨hx,h⟩ := Finset.mem_filter.mp h1
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hx
    exact hne (uniq _ hi _ hj d hd' e he h (Finset.mem_filter.mp h2).2)
  have total : (∑ d ∈ D, (B d).card) ≤ S.card*S.card := by
    rw [← Finset.card_biUnion dis, ← Finset.card_product]
    exact Finset.card_le_card fun _ h => by
      obtain ⟨d,_,h'⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp h').1
  have av : (∑ d ∈ D, 2*(B d).card) ≤ ∑ _d ∈ D, S.card := by
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right S.card many]
  obtain ⟨d,hD,hb⟩ := Finset.exists_le_of_sum_le hd av
  have emb : S.image (f d) ∩ S.image (g d) ⊆ (B d).image (fun ij => f d ij.1) := by
    intro x hx
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hx
    obtain ⟨i,hii,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,hjj,e⟩ := Finset.mem_image.mp hj
    exact Finset.mem_image.mpr ⟨(i,j),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hii,hjj⟩,e.symm⟩,rfl⟩
  have z := (Finset.card_le_card emb).trans Finset.card_image_le
  have q := Finset.card_union_add_card_inter (S.image (f d)) (S.image (g d))
  rw [Finset.card_image_of_injOn (left d hD), Finset.card_image_of_injOn (right d hD)] at q
  exact ⟨d,hD,by omega⟩

end ClockMass
#print axioms ClockMass.closed_gap
#print axioms ClockMass.strip
#print axioms ClockMass.one_collision
#print axioms ClockMass.rotated_gap
#print axioms ClockMass.strict_gap
#print axioms ClockMass.block_mass
#print axioms ClockMass.mass_constant
#print axioms ClockMass.union_growth

