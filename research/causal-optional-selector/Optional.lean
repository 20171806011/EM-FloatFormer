import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Optional
open Finset
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

-- A receipt decoder is a function of the terminal name. Distinct ordered
-- aliases for the same unordered key still use distinct physical names.
theorem name_budget {I J : Type} [DecidableEq J] (live : Finset I) (keys : Finset J)
    (decode : I → J) {C : ℕ} (cap : live.card ≤ C) :
    (∑ j ∈ keys, (live.filter (fun i => decode i = j)).card) ≤ C := by
  rw [sum_card_fiberwise_eq_card_filter]
  exact le_trans (card_filter_le _ _) cap

-- A fibre inside which one action is fixed can carry at most eight
-- full cells, even when a cell was split by the policy.
theorem row_fibre {I : Type} (live : Finset I) (freeAction : I → Fin 8)
    {bound : ℕ} (each : ∀ j, (live.filter (fun i => freeAction i = j)).card ≤ bound) :
    live.card ≤ 8*bound := by
  have h := sum_le_sum (s:=univ) (fun j _ => each j)
  rw [sum_card_fiberwise_eq_card_filter] at h
  simpa using h

inductive Mark where
  | neither | lead | other | both
  deriving DecidableEq
open Mark

def loss (H L : R) : Mark → R
  | neither => H+L
  | lead => L
  | other => H
  | both => 0

-- Real-valued n, not an integer number of chosen action cells: the policy
-- may split a cell by the old calibration.  n counts pre-selection mass
-- in units of 1/512 or 1/64 of the full calibration population.
def Valid (m : Mark) (n : R) : Prop :=
  match m with
  | both => n ≤ 1
  | lead | other => n ≤ 8
  | neither => True

theorem fractional_cell {H L b : R} (lo : 0 ≤ L) (hi : L ≤ H)
    (low : L ≤ b) (high : b ≤ 7*H) {m : Mark} {n : R}
    (nn : 0 ≤ n) (cap : Valid m n) :
    (n-8)*b ≤ 7*n*(loss H L m-L) := by
  have non := le_trans lo low
  have z := mul_nonneg nn non
  cases m with
  | both =>
    have t : n ≤ 1 := cap
    have w := mul_le_mul_of_nonneg_left low nn
    have u := mul_le_mul_of_nonneg_right t non
    simp only [loss]
    linarith
  | lead =>
    have t : n ≤ 8 := cap
    have w := mul_le_mul_of_nonneg_right t non
    simp only [loss]
    linarith
  | other =>
    have t : n ≤ 8 := cap
    have w := mul_le_mul_of_nonneg_right t non
    have d := mul_le_mul_of_nonneg_left hi nn
    simp only [loss]
    linarith
  | neither =>
    have w := mul_le_mul_of_nonneg_left high nn
    simp only [loss]
    linarith

theorem fractional_sum {I : Type} (S : Finset I) (m : I → Mark) (n : I → R)
    {H L b : R} (lo : 0 ≤ L) (hi : L ≤ H) (low : L ≤ b) (high : b ≤ 7*H)
    (nn : ∀ i ∈ S, 0 ≤ n i) (cap : ∀ i ∈ S, Valid (m i) (n i)) :
    ((∑ i ∈ S, n i)-8*S.card)*b ≤
      7*((∑ i ∈ S, n i*loss H L (m i))-(∑ i ∈ S, n i)*L) := by
  have w := sum_le_sum (fun i hi' => fractional_cell lo hi low high (nn i hi') (cap i hi'))
  simp only [mul_assoc,mul_sub,← mul_sum,←sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul] at w
  linarith

theorem ordinary {k L b q r : R}
    (a : (512*q-8*k)*b ≤ 7*(512*r-512*q*L)) :
    L*q+(64*q-k)*b/448 ≤ r := by linarith

theorem plane {k L q r : R} (a : (64*q-8*k)*L ≤ 7*(64*r-64*q*L)) :
    (64*q-k)*L/56 ≤ r := by linarith

theorem lower_price {k L b q r : R} (lo : 0 ≤ b) (hi : b ≤ 8*L)
    (nn : 0 ≤ r) (h : (64*q-k)*L/56 ≤ r) :
    (64*q-k)*b/448 ≤ r := by
  rcases le_total k (64*q) with v|v
  · have t := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr v)
    linarith
  have t := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr v) lo
  linarith

-- Each type uses the *same* mean request q on all four unobserved outcomes.
theorem class_zero {q m a x r d : R}
    (skip : (64*(1-q)-m)/28 ≤ x)
    (opposite : 3*q+(64*q-a)/28 ≤ r) (rest : 0 ≤ d) :
    3*q+(64-(m+a+d))/28 ≤ x+r := by linarith

theorem class_one {q m a c x r s : R}
    (skip : 16*(1-q)+(64*(1-q)-m)/28 ≤ x)
    (same : 7*q+(192*q-a)/28 ≤ r)
    (opposite : (64*q-c)/28 ≤ s) :
    16-15*q/7+(64-(m+a+c))/28 ≤ x+r+s := by linarith

theorem class_two {q m a x r : R}
    (skip : 16*(1-q)+(64*(1-q)-m)/28 ≤ x)
    (act : 10*q+(256*q-a)/28 ≤ r) :
    16+6*q/7+(64-(m+a))/28 ≤ x+r := by linarith

theorem total_price {I : Type} (S : Finset I) (W P K : I → R)
    (fee : ∀ i ∈ S, P i + (64-K i)/28 ≤ W i)
    (size : S.card = 524288) (cap : ∑ i ∈ S, K i ≤ 134217728) :
    (∑ i ∈ S, P i) - 192*524288/28 ≤ ∑ i ∈ S, W i := by
  have h := sum_le_sum fee
  rw [sum_add_distrib,←sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,size] at h
  norm_cast at h
  linarith

theorem signed_bound {w Q0 Q1 Q2 : R}
    (base : 16*15*32768 - 15*Q1/7 + 6*Q2/7 + 3*Q0 - 192*524288/28 ≤ w) :
    15*(32768-Q1)/7+6*Q2/7+3*Q0 ≤ w - 29392896/7 := by linarith

theorem remainder {w : R} :
    w ≤ 134367525/32 ↔ w-29392896/7 ≤ 3/224 := by
  constructor <;> intro <;> linarith

-- Positive support outside the selected coset costs at least one discrete
-- entry on the opposite outcome, and often much more.
theorem no_zero {q k : R} (lo : 0 ≤ q) (used : 1 ≤ k)
    (h : 3*q+13*(k-64*q)/448 ≤ 3/224) : False := by linarith

theorem tight_two {q k : R} (used : 1 ≤ k)
    (h : 6*q/7+13*(k-64*q)/448 ≤ 3/224) (a : 6*q/7 ≤ 3/224) :
    q = 1/64 ∧ k = 1 := by
  constructor <;> linarith

theorem tight_two_lead {H L : R} (pos : 0 < L) (lt : L < H) (m : Mark)
    (cap : Valid m (8:R)) (fee : loss H L m ≤ L) : m = lead := by
  cases m with
  | neither => simp only [loss] at fee; linarith
  | other => simp only [loss] at fee; linarith
  | lead => rfl
  | both => have t : (8:R) ≤ 1 := cap; linarith

-- The first and last of these branches both have one name.  Their
-- simultaneous lead responsibilities force T,D,E, not just T,D.
theorem tight_two_impossible {U X : Type} (active : Finset U)
    (t d e : U → X) (large : active.card = 4096)
    (uniform : ∀ S : Finset U,
       (∀ i ∈ S, ∀ j ∈ S, t i = t j ∧ d i = d j ∧ e i = e j) → S.card ≤ 512)
    (first : ∀ i ∈ active, ∀ j ∈ active, t i = t j ∧ d i = d j)
    (second : ∀ i ∈ active, ∀ j ∈ active, e i = e j) : False := by
  have h := uniform active fun i hi j hj =>
    ⟨(first i hi j hj).1,(first i hi j hj).2,second i hi j hj⟩
  omega

theorem keep_sixtyfour {q k d : R} (lo : 0 ≤ d) (miss : 1-q ≤ d)
    (h : 15*d/7+(64*q-k)/56 ≤ 3/224) : 63 < k := by linarith

theorem refined_one {q k m a x r : R} (same_count : a ≤ 192+k)
    (skip : 16*(1-q)-m/32 ≤ x) (read : 7*q+3*(192*q-a)/448 ≤ r) :
    7+54*(1-q)/7-3*k/448-m/32 ≤ x+r := by linarith

-- Integer fibres only on the two types where the trigger is now excluded.
theorem ordinary_integer {k b : ℤ}
    (ok : (k=1 ∧ b=1) ∨ (k≤8 ∧ b=0) ∨ (0≤k ∧ b = -1)) :
    7*k*b ≤ 8-k := by
  rcases ok with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> omega

theorem plane_integer {k good : ℤ} (a : good ≤ k) (b : good ≤ 64) :
    7*(8*(good-64)) ≤ 8*(k-64) := by omega

theorem aggregate_integer {I : Type} (S : Finset I) (g k : I → ℤ)
    (h : ∀ i ∈ S, 7*g i ≤ 8*(k i-64))
    {J : ℤ} (nn : 0 ≤ J) (cap : (∑ i ∈ S, (k i-64)) ≤ 94371840-J) :
    (∑ i ∈ S, g i) ≤ 107853531-J := by
  have w := sum_le_sum h
  rw [←mul_sum,←mul_sum] at w
  omega

theorem final_bound {d excess retained w x : R} (lo : 0 ≤ d) (pos : 0 ≤ excess)
    (a : 16*14*32768-(107853531-(excess+retained))/32 ≤ w)
    (b : 7*32768+54*d/7-3*excess/448-retained/32 ≤ x) :
    134367525/32 ≤ w+x ∧ (w+x ≤ 134367525/32 → d=0 ∧ excess=0) := by
  constructor
  · linarith
  intro t
  constructor <;> linarith

theorem immediate {Q w : R} (positive : 1 ≤ Q)
    (bound : 16*15*32768-15*(Q/16)/7+6*(14*Q/16)/7+3*(Q/16)
      -192*524288/28 ≤ w) :
    68307237/16 < w := by linarith

-- Positive-support counterfeit.  The comparison keeps the old calibration
-- fixed.  If an uninspected bit can be toggled, the request decision before
-- any extra probe cannot change on the resulting path.
def hit : List ℕ := [24,23,40,39]
def essential : List ℕ := [24,13,11,10,5,9,6,7,14,17,49,33,16,32]
theorem toggle :
    essential.length = 14 ∧
    (hit.all fun x => essential.all fun y => decide ((x ^^^ y) ∉ hit)) = true := by
  decide

-- Before the irrevocable purchase, the controller sees only mandatory
-- symbols. The clock and an arbitrary paid memory can both be inside S.
section Paths
variable {S Y : Type} (address : S → ℕ) (sense : Y → ℕ → Bool)
    (write : S → Bool → S)
def last (y : Y) : ℕ → S → S
  | 0, s => s
  | n+1, s => last y n (write s (sense y (address s)))
def avoids (y : Y) (g : ℕ) : ℕ → S → Prop
  | 0, _ => True
  | n+1, s => address s ≠ g ∧ avoids y g n (write s (sense y (address s)))

theorem indistinguishable {y z : Y} {g : ℕ}
    (toggleOnly : ∀ a, a ≠ g → sense y a = sense z a)
    (n : ℕ) (s : S) (skip : avoids address sense write y g n s) :
    last address sense write y n s = last address sense write z n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [avoids] at skip
    rw [last,last,←toggleOnly _ skip.1]
    exact ih _ skip.2
end Paths

theorem before_purchase {U Y : Type} (act : U → Y → Bool)
    (seen : U → Y → ℕ → Prop) (flip : Y → ℕ → Y) (t : Y → ℕ)
    (effect : ∀ y g, g ∈ essential → t (flip y g) = t y ^^^ g)
    (correct : ∀ u y, act u y = true ↔ t y ∈ hit)
    (causal : ∀ u y g, act u y = true → ¬seen u y g → act u (flip y g) = true)
    {u : U} {y : Y} (yes : act u y = true) {g : ℕ} (key : g ∈ essential) :
    seen u y g := by
  by_contra h
  have z := (correct u (flip y g)).mp (causal _ _ _ yes h)
  rw [effect y g key] at z
  have step := List.all_eq_true.mp toggle.2 (t y) ((correct _ _).mp yes)
  exact (of_decide_eq_true (List.all_eq_true.mp step g key)) z

theorem before_purchase_machine {U S Y : Type} (address : S → ℕ)
    (sense : Y → ℕ → Bool) (write : S → Bool → S)
    (init : U → S) (decode : S → Bool) (n : ℕ)
    (flip : Y → ℕ → Y) (t : Y → ℕ)
    (effect : ∀ y g, g ∈ essential → t (flip y g) = t y ^^^ g)
    (single : ∀ y g a, a ≠ g → sense y a = sense (flip y g) a)
    (correct : ∀ u y, decode (last address sense write y n (init u)) = true ↔ t y ∈ hit)
    {u : U} {y : Y} (yes : decode (last address sense write y n (init u)) = true)
    {g : ℕ} (key : g ∈ essential) : ¬ avoids address sense write y g n (init u) := by
  apply before_purchase (fun u y => decode (last address sense write y n (init u)))
    (fun u y g => ¬avoids address sense write y g n (init u)) flip t effect correct _ yes key
  intro u' y' g' a skip
  have eq := indistinguishable address sense write (single y' g') n (init u') (not_not.mp skip)
  exact (congrArg decode eq).symm.trans a

theorem recover_shift {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (P : AddSubgroup X) (u v : X →+ Y) (q s : X)
    (agree : ∀ x ∈ P, u x = v x) (offset : u q = v q) (hitShift : q-s ∈ P) :
    u s = v s := by
  have t := agree (q-s) hitShift
  rw [map_sub,map_sub,offset] at t
  exact sub_right_inj.mp t

def ranks := [6,6,6,6,6,5,5,5,4,4,4,4,3,3,2]
theorem prefix_cap : (List.range 15).all (fun i =>
    let h := ranks[i]!
    decide (i+3*h+(if h=6 then 0 else 3) ≤ 26)) = true := by decide

theorem occupancy :
    (2^23+2^25:ℕ) ≤ 2^27 ∧ 2^24+2^26 ≤ (2^27:ℕ) ∧
    (2^25+2^20:ℕ) ≤ 2^27 ∧ (2^26+2^21:ℕ) ≤ 2^27 ∧
    ((2^27-256*32768+7)/2+2^22 : ℕ) ≤ 2^27 ∧
    (94371840:ℕ) = 7*13481691+3 ∧ 8*13481691+3 = (107853531:ℕ) ∧
    (64*15*32768+256*32768+94371840:ℕ) = 2^27 := by decide

theorem risk_order : (134367525:ℕ)*8 < 1103251755 ∧
    (134367525:ℕ) < 2*68307237 ∧
    (15*68307237+75*1048576:ℕ) = 1103251755 ∧
    (64*(2^19):ℕ)*32 = 1073741824 := by decide
end Optional
end

#print axioms Optional.name_budget
#print axioms Optional.row_fibre
#print axioms Optional.fractional_cell
#print axioms Optional.fractional_sum
#print axioms Optional.ordinary
#print axioms Optional.plane
#print axioms Optional.lower_price
#print axioms Optional.class_zero
#print axioms Optional.class_one
#print axioms Optional.class_two
#print axioms Optional.total_price
#print axioms Optional.signed_bound
#print axioms Optional.remainder
#print axioms Optional.no_zero
#print axioms Optional.tight_two
#print axioms Optional.tight_two_lead
#print axioms Optional.tight_two_impossible
#print axioms Optional.keep_sixtyfour
#print axioms Optional.refined_one
#print axioms Optional.ordinary_integer
#print axioms Optional.plane_integer
#print axioms Optional.aggregate_integer
#print axioms Optional.final_bound
#print axioms Optional.immediate
#print axioms Optional.toggle
#print axioms Optional.indistinguishable
#print axioms Optional.before_purchase
#print axioms Optional.before_purchase_machine
#print axioms Optional.recover_shift
#print axioms Optional.prefix_cap
#print axioms Optional.occupancy
#print axioms Optional.risk_order
