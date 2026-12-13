import Fresh
namespace Separation
noncomputable section
open Dimension

def law (p : ℝ) (lo : 0≤p) (hi : p≤1) : Law Bool where
  p b := if b then p else 1-p
  ok := by intro b; cases b <;> simp <;> linarith
  total := by simp

theorem none_seen (μ : Law Bool) (n : ℕ) :
    mass μ n (fun t => true∉t) = μ.p false ^ n := by
  unfold mass
  induction n with
  | zero => simp [E,bit]
  | succ n ih =>
    rw [E,Fintype.sum_bool]
    simp only [List.mem_cons,not_true_eq_false,true_or,Bool.true_eq_false,false_or]
    rw [constant,ih,pow_succ]
    simp [bit,mul_comm]

theorem any_seen (μ : Law Bool) (n : ℕ) :
    mass μ n (fun t => true∈t) = 1-μ.p false ^ n := by
  rw [←none_seen]
  unfold mass
  rw [←constant μ n 1,←minus]
  apply same
  intro u _
  by_cases p : true∈u <;> simp [bit,p]

theorem exact_mass {L : ℕ} (h : 4≤L) (f : Fin L → Bool) (n : ℕ) (μ : Law Bool) :
    mass μ (L+n) (global h f)=(1-μ.p false^(L-1))*μ.p false^n := by
  have factor (b : Bool) :
      E μ ((L-1)+n) (fun t => bit (global h f (b::t))) =
        (1-μ.p false^(L-1))*μ.p false^n := by
    rw [combine,←any_seen,←none_seen,←prod]
    apply same
    intro t l
    apply same
    intro u _
    exact congrArg bit (propext (exact_event h f b l))
  unfold mass
  conv_lhs => rw [show L+n=(L-1+n)+1 by omega]
  rw [E,Fintype.sum_bool,factor,factor,←add_mul]
  have z := μ.total
  rw [Fintype.sum_bool] at z
  rw [z,one_mul]

theorem probability {L : ℕ} (h : 4≤L) (f : Fin L → Bool) (n : ℕ) (p : ℝ)
    (lo : 0≤p) (hi : p≤1) :
    mass (law p lo hi) (L+n) (global h f)=(1-(1-p)^(L-1))*(1-p)^n :=
  exact_mass _ _ _ _

#print axioms none_seen
#print axioms any_seen
#print axioms exact_mass
#print axioms probability
end
end Separation
