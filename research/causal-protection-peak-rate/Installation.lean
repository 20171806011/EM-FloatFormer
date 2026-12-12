import Masks
import Blend
namespace Reveal
open Finset
variable {k : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def firstMark (k : ℕ) (s : Bool) : Rows k → K
  | .inl _ => signBit s/2
  | .inr _ => 0
def secondMark (k : ℕ) (s c : Bool) : Rows k → K
  | .inl _ => signBit s/2
  | .inr _ => signBit c

theorem first_box (k : ℕ) (s : Bool) : box (firstMark (K:=K) k s) := by
  intro j
  cases j <;> cases s <;> norm_num [firstMark,signBit]

theorem second_box (k : ℕ) (s c : Bool) : box (secondMark (K:=K) k s c) := by
  intro j
  cases j <;> cases s <;> cases c <;> norm_num [secondMark,signBit]

theorem first_paid (k : ℕ) (s : Bool) :
    gap 0 (firstMark (K:=K) k s)=((2*k : ℕ) : K) := by
  have a : |(signBit s : K)/2|=1/2 := by cases s <;> norm_num [signBit]
  rw [gap,Fintype.sum_sum_type]
  simp [firstMark,a]
  ring

theorem second_paid (k : ℕ) (s c : Bool) :
    gap (firstMark (K:=K) k s) (secondMark k s c)=((4*k+1 : ℕ) : K) := by
  have a : |(signBit c : K)|=1 := by cases c <;> norm_num [signBit]
  rw [gap,Fintype.sum_sum_type]
  simp [firstMark,secondMark,Aux,a]

theorem third_paid (e : Case k) :
    gap (secondMark (K:=K) k e.major e.spare) (target (direction e))≤((3*k : ℕ) : K) := by
  have h (j : Main k) :
      |secondMark (K:=K) k e.major e.spare (.inl j)-target (direction e) (.inl j)| =
        1/2+((if j∈e.err then 1 else 0 : ℕ) : K) := by
    by_cases a : j∈e.err <;> cases c : e.major <;>
      norm_num [secondMark,target,direction,c,signBit,a]
  have left : (∑ j : Main k,
      |secondMark (K:=K) k e.major e.spare (.inl j)-target (direction e) (.inl j)|)=
        ((4*k:ℕ) : K)*(1/2)+e.err.card := by
    have n : (∑ j, if j∈e.err then 1 else 0)=e.err.card := by
      rw [←card_filter,filter_mem_eq_inter,univ_inter]
    simp only [h,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,main_size,←Nat.cast_sum,n]
  have bound := Nat.cast_le (α:=K) |>.mpr e.few
  rw [gap,Fintype.sum_sum_type,left]
  simp [secondMark,target,direction]
  linarith

theorem soft_on_time (kpos : 0<k) (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ∃ q : Case k → ℕ → Rows k → F, SoftEnd (stream k) 1 (10*k+1) q := by
  let A := fun e : Case k => firstMark (K:=F) k e.major
  let B := fun e : Case k => secondMark (K:=F) k e.major e.spare
  let C := fun e : Case k => target (K:=F) (direction e)
  let q := fun (e : Case k) (t : ℕ) =>
    if t≤3*k then blend 0 (A e) (2*k) (t-k) else
    if t≤7*k+1 then blend (A e) (B e) (4*k+1) (t-3*k)
    else blend (B e) (C e) (3*k) (t-(7*k+1))
  have first (e : Case k) (t : ℕ) (lo : t≤3*k) :
      q e t=blend 0 (A e) (2*k) (t-k) := by simp [q,lo]
  have idle (e : Case k) (t : ℕ) (lo : t≤k) : q e t=0 := by
    rw [first e t (by omega),Nat.sub_eq_zero_of_le lo,blend_begin _ _ (by omega)]
  have mid (e : Case k) (t : ℕ) (start : 3*k≤t) (stop : t≤7*k+1) :
      q e t=blend (A e) (B e) (4*k+1) (t-3*k) := by
    by_cases m : t=3*k
    · subst t
      rw [first e _ (le_refl _),show 3*k-k=2*k by omega,blend_end _ _ (by omega),
        Nat.sub_self,blend_begin _ _ (by omega)]
    simp [q,show ¬t≤3*k by omega,stop]
  have last (e : Case k) (t : ℕ) (start : 7*k+1≤t) :
      q e t=blend (B e) (C e) (3*k) (t-(7*k+1)) := by
    by_cases m : t=7*k+1
    · subst t
      rw [mid e _ (by omega) (le_refl _),show 7*k+1-3*k=4*k+1 by omega,
        blend_end _ _ (by omega),Nat.sub_self,blend_begin _ _ (by omega)]
    simp [q,show ¬t≤3*k by omega,show ¬t≤7*k+1 by omega]
  refine ⟨q,?_⟩
  constructor
  · intro t e f s
    by_cases early : t≤k
    · rw [idle e t early,idle f t early]
    have u := got_major s (by omega)
    by_cases a : t≤3*k
    · rw [first e t a,first f t a]
      simp only [A,u]
    by_cases c : t≤7*k+1
    · rw [mid e t (by omega) c,mid f t (by omega) c]
      simp only [A,B,u,got_spare kpos s (by omega)]
    rw [got_all kpos s (by omega)]
  · exact fun e => idle e 0 (by omega)
  · intro e t time
    by_cases a : t≤3*k
    · rw [first _ _ a]
      exact blend_box (by omega) (fun _ => by simp) (first_box _ _) (by omega)
    by_cases c : t≤7*k+1
    · rw [mid _ _ (by omega) c]
      exact blend_box (by omega) (first_box _ _) (second_box _ _ _) (by omega)
    rw [last _ _ (by omega)]
    exact blend_box (by omega) (second_box _ _ _) (target_box _) (by omega)
  · intro e t time
    by_cases early : t<k
    · rw [idle _ _ early.le,idle _ _ early]
      simp [gap]
    by_cases a : t<3*k
    · rw [first _ _ a.le,first _ _ a,show t+1-k=t-k+1 by omega]
      apply blend_cost (by omega)
      rw [Nat.one_mul]
      exact (first_paid _ _).le
    by_cases c : t<7*k+1
    · rw [mid _ _ (by omega) c.le,mid _ _ (by omega) c,show t+1-3*k=t-3*k+1 by omega]
      apply blend_cost (by omega)
      rw [Nat.one_mul]
      exact (second_paid _ _ _).le
    rw [last _ t (by omega),last _ (t+1) (by omega),show t+1-(7*k+1)=t-(7*k+1)+1 by omega]
    apply blend_cost (by omega)
    rw [Nat.one_mul]
    exact third_paid e
  · intro e
    rw [last _ _ (by omega),show 10*k+1-(7*k+1)=3*k by omega,blend_end _ _ (by omega)]
    rfl

#print axioms first_box
#print axioms second_box
#print axioms first_paid
#print axioms second_paid
#print axioms third_paid
#print axioms soft_on_time
end Reveal
