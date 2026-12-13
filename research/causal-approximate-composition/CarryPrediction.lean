import CarryPace
import CarrySplit
import CarryMiddle

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n G g k s u : ℕ} [NeZero n] {a : ℕ → ℕ} {l r t d κ e w : ℝ}

omit [NeZero n] in
theorem matching_count (p : Paid n κ e G) (f : 0 ≤ κ) (b : w ≤ 1)
    (l₀ : 0 ≤ l) (r₀ : 0 ≤ r) (l₁ : l < 1) (r₁ : r < 1)
    (hl : Offset l w s) (hr : Offset r w u)
    (W : Walk n (WaitAt n l r t d) a 0 k) (S : Split n G κ e g t d) :
    (k:ℝ) ≤ estimate n G κ e l r + s + u + 3 := by
  have c := zero_lt_one.trans_le (paid_cushion f p)
  have x := split_offset l₀ l₁ b hl c S
  have y := split_offset r₀ r₁ b hr c S
  have y' : r^(shrinking r G (cushion n κ e G)+u)*g ≤ (1-r)*(1+n*d) := by
    have z := mul_nonneg (pow_nonneg r₀ (shrinking r G (cushion n κ e G)+u))
      (Nat.cast_nonneg (α := ℝ) g)
    linarith
  have v := pace_upper W l₀ r₀ l₁.le r₁ S.side S.main S.step x y'
  push_cast at v
  unfold estimate
  linarith [S.extra]

variable {J M : Type} [Fintype J] [Fintype M] {B : Pair J}

def Weight (B : Pair J) (w : ℝ) :=
  0 < w ∧ w ≤ 1 ∧ ∀ (I : Type) [Fintype I] (A : Pair I),
    tieMass B * tv A + w*(deficit A (nearest B)+deficit (flipPair A) (nearest (flipPair B))) ≤
    premium A B

theorem weight_exists (B : Pair J) : ∃ w, Weight B w := by
  obtain ⟨w,v,h⟩ := premium_sides B
  refine ⟨min w 1,lt_min v zero_lt_one,min_le_right _ _,fun I _ A => ?_⟩
  have a := mul_le_mul_of_nonneg_right (min_le_left w 1) (add_nonneg
    (deficit_nonneg A (nearest B)) (deficit_nonneg (flipPair A) (nearest (flipPair B))))
  linarith [h _ A]

def prediction (n : ℕ) (B : Pair J) (e : ℝ) :=
  estimate n (allowance n (tieMass B) e) (tieMass B) e (nearest B) (nearest (flipPair B))

theorem lower_prediction (b : Weight B w) (hl : Offset (nearest B) w s)
    (hr : Offset (nearest (flipPair B)) w u) (v : 0 ≤ e) (z : Affordable n B e M) :
    prediction n B e ≤ (Fintype.card M:ℝ)+s+u+5 := by
  let q := uniform n
  obtain ⟨F,K,x,y⟩ := z
  let P := outputLaw q F K
  let A := (⟨P,q⟩ : Pair (Fin n))
  let t := tv A
  let d := deficit A (nearest B)+deficit (flipPair A) (nearest (flipPair B))
  have f := deficit_nonneg A (nearest B)
  have j := deficit_nonneg (flipPair A) (nearest (flipPair B))
  have d₀ := add_nonneg f j
  have p := paid_allowance n (root_pos B) v
  have l' := lattice_of p (root_pos B) b.2.1 (tv_nonneg A) d₀ b.1 ((b.2.2 _ A).trans y)
  obtain ⟨k,a,W⟩ := wait_walk n (nearest B) (nearest (flipPair B)) t d
  have key := walk_width (M := M) (near_zero _) d₀ (priced_clean B (tv_nonneg A) d₀) W
  have m : k ≤ Fintype.card M := by
    apply key.mp
    refine ⟨F,K,x,?_⟩
    exact (met_budget q P _ _ _ _ (near_zero _) d₀).mpr
      ⟨le_rfl,le_add_of_nonneg_right j,le_add_of_nonneg_left f⟩
  have h := lattice_count p (root_pos B) b.1 (near_zero _) (near_zero _) (near_below_one _)
    (near_below_one _) hl hr W (tv_nonneg A) d₀ l'
  unfold prediction
  linarith [Nat.cast_le (α := ℝ) |>.mpr m]

def selectedTV (n : ℕ) (B : Pair J) (e : ℝ) :=
  mainFee n (pickGap n (allowance n (tieMass B) e))

def selectedSide (n : ℕ) (B : Pair J) (e : ℝ) :=
  sideFee (tieMass B) e (selectedTV n B e)

def Schedule (n : ℕ) (B : Pair J) (e : ℝ) (a : ℕ → ℕ) (k : ℕ) :=
  Walk n (WaitAt n (nearest B) (nearest (flipPair B))
    (selectedTV n B e) (selectedSide n B e)) a 0 k

theorem schedule_exists (n : ℕ) (B : Pair J) (e : ℝ) :
    ∃ k a, Schedule n B e a k := wait_walk _ _ _ _ _

theorem upper_prediction (b : Weight B w) (hl : Offset (nearest B) w s)
    (hr : Offset (nearest (flipPair B)) w u) (v : 0 ≤ e) (W : Schedule n B e a k) :
    (k:ℝ) ≤ prediction n B e + s + u + 3 ∧
    ∀ (M : Type) [Fintype M], k ≤ Fintype.card M → Affordable n B e M := by
  have p := paid_allowance n (root_pos B) v
  have S := split_budget p (root_pos B) (root_le B)
  refine ⟨matching_count p (root_pos B) b.2.1 (near_zero _) (near_zero _) (near_below_one _)
    (near_below_one _) hl hr W S,?_⟩
  intro M _ y
  have z := walk_width (M := M) (near_zero _) S.side (priced_clean B S.main S.side) W
  obtain ⟨F,K,r,h⟩ := z.mpr y
  exact ⟨F,K,r,priced_sufficient _ _ B S.side S.cost h⟩

theorem matching_memory (B : Pair J) :
    ∃ C : ℕ, ∀ (n : ℕ) [NeZero n] (e : ℝ), 0 ≤ e →
      ∃ k a, Schedule n B e a k ∧
        (k:ℝ) ≤ prediction n B e + C + 3 ∧
        ∀ (M : Type) [Fintype M],
          (k ≤ Fintype.card M → Affordable n B e M) ∧
          (Affordable n B e M → prediction n B e ≤ (Fintype.card M:ℝ)+C+5) ∧
          (Affordable n B e M → k ≤ Fintype.card M+2*C+8) := by
  obtain ⟨w,b⟩ := weight_exists B
  obtain ⟨s,l⟩ := offset_exists (near_below_one B) b.1
  obtain ⟨u,r⟩ := offset_exists (near_below_one (flipPair B)) b.1
  refine ⟨s+u,?_⟩
  intro n _ e v
  obtain ⟨k,a,W⟩ := schedule_exists n B e
  obtain ⟨h,t⟩ := upper_prediction b l r v W
  refine ⟨k,a,W,by push_cast;linarith,fun M _ => ⟨t M,?_,?_⟩⟩
  · intro m
    push_cast
    linarith [lower_prediction b l r v m]
  · intro m
    have q : (k:ℝ) ≤ Fintype.card M+2*((s:ℝ)+u)+8 := by
      linarith [lower_prediction b l r v m]
    exact_mod_cast q

end Carry

#print axioms Carry.matching_count
#print axioms Carry.weight_exists
#print axioms Carry.lower_prediction
#print axioms Carry.schedule_exists
#print axioms Carry.upper_prediction
#print axioms Carry.matching_memory
