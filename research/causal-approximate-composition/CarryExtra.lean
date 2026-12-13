import CarrySide

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n m b F W A C : ℕ} {d : ℝ}

theorem one_left (v : 2 ≤ b) (a : 1 ≤ A) (r : FitsAt n b (A+1) C n 0 m) :
    FitsAt n b A C n 0 (m+1) := by
  rintro (_|i) p j k
  · have z := fits_more (show 1 ≤ b by omega) r 0 p j k
    simpa only [stretch] using z
  have e := r i p j (by omega)
  have q := Nat.mul_le_mul_right A v
  have t := Nat.mul_le_mul_right (stretch b 1 0 i)
    (show A+1 ≤ b*A by omega)
  rw [stretch_linear b (A+1)] at e
  rw [stretch,stretch_linear b A,← Nat.mul_assoc]
  omega

theorem cap_exception (v : 2 ≤ b) (g : b*F < (b+1)*(W+1)) :
    (firstPart b F ≤ W+1 ∧ lastPart b F ≤ b+W) ∨
    (firstPart b F = W+2 ∧ lastPart b F = b ∧ F = W+1) := by
  let A := firstPart b F
  have t : 2*A ≤ b+1+F := by unfold A firstPart; omega
  by_cases u : A ≤ W+1
  · left
    unfold A firstPart at u
    unfold lastPart firstPart
    omega
  have h : F ≤ b := by
    by_contra! k
    have f := Nat.mul_le_mul_left (b+1) (show 2*(W+1)+2 ≤ b+1+F by omega)
    have x := Nat.mul_le_mul_left (b-1) (show b+1 ≤ F by omega)
    rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul] at x
    have l := Nat.mul_le_mul_right F (show 1 ≤ b by omega)
    have r := Nat.mul_le_mul_right (b+1) (show 1 ≤ b by omega)
    rw [Nat.one_mul] at l r
    have y : b*F+2 ≤ b*b+F := by nlinarith only [f,g]
    rw [Nat.mul_succ] at x r
    omega
  have l : F ≤ W+1 := by
    by_contra! k
    nlinarith only [h,g,Nat.mul_le_mul_left (b+1) (show W+2 ≤ F by omega)]
  right
  unfold A firstPart at u
  unfold lastPart firstPart
  omega

theorem allowance_fit (v : 2 ≤ b) (g : b*F < (b+1)*(W+1))
    (r : FitsAt n b (firstPart b F) (lastPart b F) n 0 m) :
    SidePlan n b F W (m+1) := by
  have t : 1 ≤ b := by omega
  rcases cap_exception v g with ⟨u,f⟩|⟨u,f,j⟩
  · obtain ⟨a,c,_,k⟩ := parts t F
    refine ⟨firstPart b F-1,lastPart b F-b,by omega,by omega,by omega,?_⟩
    rw [Nat.sub_add_cancel a,Nat.add_sub_of_le c]
    exact fits_more t r
  rw [u,f] at r
  exact ⟨W,0,le_rfl,Nat.zero_le _,by omega,one_left v (by omega) r⟩

theorem cap_round (n b : ℕ) (e : 0 ≤ d) :
    b*⌊n*((b+1:ℝ)*d)⌋₊ < (b+1)*(⌊n*(b*d)⌋₊+1) := by
  have l := Nat.floor_le (show (0:ℝ) ≤ n*((b+1:ℝ)*d) by positivity)
  have h := Nat.lt_floor_add_one ((n:ℝ)*(b*d))
  have u := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg b)
  have v := mul_lt_mul_of_pos_left h (show 0 < (b:ℝ)+1 by positivity)
  exact_mod_cast (show (b:ℝ)*(⌊(n:ℝ)*((b+1:ℝ)*d)⌋₊:ℝ) <
    (b+1:ℝ)*(↑⌊(n:ℝ)*(b*d)⌋₊+1) by linarith only [u,v])

variable [NeZero n]

def ForOne (n : ℕ) [NeZero n] (h : 2 ≤ b) (d : ℝ) (M : Type) [Fintype M] :=
  Feasible (uniform n) fare 0
    (fun s => premium (⟨s,uniform n⟩ : Pair _) (symmetricBox h) ≤ d) M

def ForEvery (n : ℕ) [NeZero n] (h : 2 ≤ b) (d : ℝ) (M : Type) [Fintype M] :=
  Feasible (uniform n) fare 0 (fun s =>
    ContextBound (fun _ : Unit => (⟨s,uniform n⟩ : Pair _)) (symmetricBox h) d) M

theorem one_needed (v : 2 ≤ b) (e : 0 ≤ d) (M : Type) [Fintype M] :
    ForEvery n v d M → ForOne n v d M := by
  rintro ⟨f,G,t,y⟩
  exact ⟨f,G,t,(symmetric_gap _ v).mpr
    ((symmetric_margin _ v (fun _ _ => uniform_full _) e).mp y).2.2⟩

/-- On uniform ranks with strict bills, the least width for all
finite comparisons is at most one more than for the single mirror test. -/
theorem one_extra (v : 2 ≤ b) (e : 0 ≤ d) (M N : Type) [Fintype M] [Fintype N]
    (k : Fintype.card M + 1 ≤ Fintype.card N) :
    ForOne n v d M → ForEvery n v d N := by
  intro f
  have u := (fixed_budget (n := n) (M := M) v e).mp f
  obtain ⟨x,y,s,t,w,r⟩ := allowance_fit v (cap_round n b e) u
  exact (context_budget (n := n) (M := N) v e).mpr
    ⟨x,y,s,t,w,fits_extend (by omega) r k⟩

end Carry

#print axioms Carry.one_left
#print axioms Carry.cap_exception
#print axioms Carry.allowance_fit
#print axioms Carry.cap_round
#print axioms Carry.one_needed
#print axioms Carry.one_extra
