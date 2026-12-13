import Fresh
namespace TapeGap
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
  apply Dimension.same
  intro u _
  by_cases p : true∈u <;> simp [bit,p]

theorem exact_mass {m L : ℕ} (h : Layout m L) (f : Colors m L) (n : ℕ) (μ : Law Bool) :
    mass μ (m+L+n) (global h f)=(1-μ.p false^L)*μ.p false^n := by
  have factor (a : List Bool) (p : a.length=m) :
      E μ (L+n) (fun t => bit (global h f (a++t))) =
      (1-μ.p false^L)*μ.p false^n := by
    rw [combine,←any_seen,←none_seen,←prod]
    apply Dimension.same
    intro t l
    apply Dimension.same
    intro u _
    rw [←List.append_assoc]
    exact congrArg bit (propext (exact_event h f p l))
  unfold mass
  rw [Nat.add_assoc,combine]
  calc
    _ = E μ m (fun _ => (1-μ.p false^L)*μ.p false^n) := Dimension.same factor
    _ = _ := constant ..

theorem probability {m L : ℕ} (h : Layout m L) (f : Colors m L) (n : ℕ)
    (p : ℝ) (lo : 0≤p) (hi : p≤1) :
    mass (law p lo hi) (m+L+n) (global h f)=(1-(1-p)^L)*(1-p)^n :=
  exact_mass _ _ _ _

#print axioms none_seen
#print axioms any_seen
#print axioms exact_mass
#print axioms probability
end
end TapeGap
