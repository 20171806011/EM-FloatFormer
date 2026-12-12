import Tail
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Slack
noncomputable section
open Finset
abbrev Vec := S → ℕ
abbrev Mask := S → Prop

def lb (a : Vec) (z : S) :=
  min ((a z+min (a 0) (min (a 1) (a 2)))/2)
    ((a 0+a 1+a 2)/3)

def step (d : Row) (a : Bool → Vec) : Vec := fun z =>
  max (lb (a false) (d z false)) (lb (a true) (d z true))

def pull (d : Row) (a : Bool → Mask) : Mask := fun z =>
  a false (d z false) ∧ a true (d z true)

def exactSet (d : Row) (o : Out) (n : ℕ) (f : Target) : Mask :=
  fun z => test z o f (List.replicate n d)

theorem pair_lb (a : Vec) (z v : S) : 2*lb a z ≤ a z + a v := by
  have h : min (a 0) (min (a 1) (a 2)) ≤ a v := by
    fin_cases v
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  exact (Nat.mul_le_mul_left 2 (min_le_left _ _)).trans
    ((Nat.mul_div_le _ _).trans (Nat.add_le_add_left h _))

theorem tri_lb (a : Vec) (z : S) : 3*lb a z ≤ a 0+a 1+a 2 :=
  (Nat.mul_le_mul_left 3 (min_le_right _ _)).trans (Nat.mul_div_le _ _)

theorem sorted_mix {L a b c p q r : ℝ} (pos : 0≤r) (rq : r≤q) (qp : q≤p)
    (one : p+q+r=1) (single : L≤a) (pair : 2*L≤a+b) (tri : 3*L≤a+b+c) :
    L≤p*a+q*b+r*c := by
  have i := mul_nonneg (sub_nonneg.mpr qp) (sub_nonneg.mpr single)
  have j := mul_nonneg (sub_nonneg.mpr rq) (sub_nonneg.mpr pair)
  have k := mul_nonneg pos (sub_nonneg.mpr tri)
  linarith only [i,j,k,congrArg (fun x => x*L) one]

theorem mix {L a b c p q r : ℝ} (nq : 0≤q) (nr : 0≤r) (qp : q≤p) (rp : r≤p)
    (one : p+q+r=1) (single : L≤a) (pair : 2*L≤a+b) (other : 2*L≤a+c)
    (tri : 3*L≤a+b+c) : L≤p*a+q*b+r*c := by
  rcases le_total r q with h|h
  · exact sorted_mix nr h qp one single pair tri
  · rw [add_right_comm]
    exact sorted_mix nq h rp (by linarith) single other (by linarith)

theorem modal_lower (p : S → ℝ) (z : S) (a : Vec)
    (nn : ∀ i, 0≤p i) (one : ∑ i, p i=1) (mode : ∀ i, p i ≤ p z) :
    (lb a z:ℝ) ≤ ∑ i, p i * (a i:ℝ) := by
  rw [Fin.sum_univ_three] at one ⊢
  have h (i : S) : 2*(lb a z:ℝ) ≤ (a z:ℝ) + (a i:ℝ) := by exact_mod_cast pair_lb a z i
  have s : (lb a z:ℝ) ≤ (a z:ℝ) := by linarith [h z]
  have t : 3*(lb a z:ℝ) ≤ (a 0:ℝ)+(a 1:ℝ)+(a 2:ℝ) := by exact_mod_cast tri_lb a z
  fin_cases z
  · exact mix (nn 1) (nn 2) (mode 1) (mode 2) one s (h 1) (h 2) t
  · rw [add_comm (p 0 * _)]
    exact mix (nn 0) (nn 2) (mode 0) (mode 2) (by linarith) s (h 0) (h 2)
      (by simpa only [add_comm (a 0:ℝ) (a 1:ℝ)] using t)
  · rw [add_comm _ (p 2 * _),←add_assoc]
    exact mix (nn 0) (nn 1) (mode 0) (mode 1) (by linarith) s (h 0) (h 1)
      (by simpa only [add_comm _ (a 2:ℝ),←add_assoc] using t)

variable {D : Type} [Fintype D] {μ : Model D} {o : Out} {d : Row} {n : ℕ} {f : Target}

theorem propagate (h : modal μ d) (a : Bool → Vec)
    (good : ∀ x z, (a x z:ℝ) ≤ err μ o n (child f x) z) (s : S) :
    (step d a s:ℝ) ≤ err μ o (n+1) f s := by
  have bound (x : Bool) : (lb (a x) (d s x):ℝ) ≤ err μ o (n+1) f s :=
    le_trans (modal_lower _ _ _ (nonnegative μ s x) (total μ s x) (h s x))
      (le_trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (good x z)
        (nonnegative μ s x z)) (one_step μ o n f s x))
  unfold step
  rw [Nat.cast_max]
  exact max_le (bound false) (bound true)

theorem exact_preimage (d : Row) (o : Out) (n : ℕ) (f : Target) :
    exactSet d o (n+1) f = pull d (fun b => exactSet d o n (child f b)) := by
  funext z
  apply propext
  change test z o f _ ↔ _
  rw [List.replicate_succ]
  constructor
  · intro good
    constructor <;> intro w l
    · exact good (false::w) (by simp [l])
    · exact good (true::w) (by simp [l])
  · rintro ⟨h,k⟩ w l
    cases w with
    | nil => simp at l
    | cons b w =>
      cases b
      · exact h w (Nat.succ.inj l)
      · exact k w (Nat.succ.inj l)

#print axioms pair_lb
#print axioms tri_lb
#print axioms sorted_mix
#print axioms mix
#print axioms modal_lower
#print axioms propagate
#print axioms exact_preimage
end
end Slack
