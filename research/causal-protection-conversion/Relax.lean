import Coordinates
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {x y z : J → K} {S : Book J}

def gap (x y : J → K) := ∑ j, |x j-y j|
def target (w : Truth J) : J → K := fun j => signBit (w j)

omit [Fintype J] [DecidableEq J] in
theorem target_box (w : Truth J) : box (target (K:=K) w) := by
  intro j
  unfold target signBit
  split <;> constructor <;> norm_num

omit [DecidableEq J] in
theorem target_gap (ok : box x) (w : Truth J) : gap x (target w)=cost x w := by
  apply sum_congr rfl
  intro j _
  have lim := ok j
  unfold target loss signBit
  cases w j
  · simp only [Bool.false_eq_true,ite_false]
    rw [abs_of_nonneg (by linarith)]
    ring
  · simp only [ite_true]
    rw [abs_of_nonpos (by linarith)]
    ring

omit [DecidableEq J] in
theorem gap_triangle (x y z : J → K) : gap x z≤gap x y+gap y z := by
  unfold gap
  rw [←sum_add_distrib]
  exact sum_le_sum (fun j _ => abs_sub_le (x j) (y j) (z j))

/-- Collapsing a pair of fractional branch values to their signed
difference cannot increase the physical L1 movement. -/
theorem project_step (a b c d : K) : |(a-b)-(c-d)|≤|a-c|+|b-d| := by
  rw [show a-b-(c-d)=a-c+(-(b-d)) by ring]
  simpa only [abs_neg] using abs_add_le (a-c) (-(b-d))

/-- Conversely the canonical two-branch lift preserves every step exactly. -/
theorem lift_step (x y : K) :
    |max x 0 - max y 0| + |max (-x) 0 - max (-y) 0| = |x-y| := by
  have both (a b : K) (h : a≤b) :
      |max a 0 - max b 0| + |max (-a) 0 - max (-b) 0| = |a-b| := by
    rw [abs_of_nonpos (sub_nonpos.mpr (max_le_max h (le_refl 0))),
        abs_of_nonneg (sub_nonneg.mpr (max_le_max (neg_le_neg h) (le_refl 0))),
        abs_of_nonpos (sub_nonpos.mpr h)]
    simp only [max_def]
    split_ifs <;> linarith
  rcases le_total x y with h|h
  · exact both _ _ h
  rw [abs_sub_comm (max x 0),abs_sub_comm (max (-x) 0),abs_sub_comm x]
  exact both _ _ h

variable {P : Process S X O} {b T : ℕ} {q : X → ℕ → J → K}

structure SoftEnd (P : Process S X O) (b T : ℕ) (q : X → ℕ → J → K) : Prop where
  causal : ∀ t i j, same P t i j → q i t=q j t
  init : ∀ i, q i 0=0
  within : ∀ i t, t≤T → box (q i t)
  speed : ∀ i t, t<T → gap (q i t) (q i (t+1))≤b
  done : ∀ i, q i T=target (P.goal i)

omit [DecidableEq J] in
theorem soft_travel (ok : SoftEnd P b T q) (u : X) (t : ℕ) (lt : t≤T) :
    cost (q u t) (P.goal u)≤((b*(T-t) : ℕ) : K) := by
  have path (i : ℕ) (start : t≤i) (stop : i≤T) :
      gap (q u t) (q u i)≤((b*(i-t) : ℕ) : K) := by
    induction i,start using Nat.le_induction with
    | base => simp [gap]
    | succ i low ih =>
      have g := ih (by omega)
      have s := ok.speed u i stop
      have e := gap_triangle (q u t) (q u i) (q u (i+1))
      rw [show i+1-t=i-t+1 by omega,Nat.mul_succ,Nat.cast_add]
      exact e.trans (add_le_add g s)
  rw [←target_gap (ok.within _ _ lt),←ok.done u]
  exact path T lt (le_refl _)

#print axioms target_box
#print axioms target_gap
#print axioms gap_triangle
#print axioms project_step
#print axioms lift_step
#print axioms soft_travel
end Reveal
