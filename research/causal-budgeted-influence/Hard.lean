import Expand
import Dichotomy
noncomputable section
namespace Tilt

def size : {n : ℕ} → Event n → ℕ
  | 0,.leaf b => if b then 1 else 0
  | _+1,.split L R => size L + size R

def segment : (n : ℕ) → ℕ → Event n
  | 0,m => .leaf (decide (m≠0))
  | n+1,m => .split (segment n (low n m)) (segment n (high n m))

variable {n m : ℕ}

theorem size_density (A : Event n) : mass A=density n (size A) := by
  induction A with
  | leaf b => cases b <;> simp [mass,size,density]
  | split L R p q => rw [mass,size,p,q,density_split]

theorem size_cap (A : Event n) : size A ≤ 2^n := by
  induction A with
  | leaf b => cases b <;> simp [size]
  | split L R p q => rw [size,pow_succ]; omega

theorem segment_size (g : m ≤ 2^n) : size (segment n m)=m := by
  induction n generalizing m with
  | zero =>
    rcases (show m=0 ∨ m=1 by norm_num at g; omega) with rfl|rfl <;> simp [size,segment]
  | succ n ih =>
    rw [segment,size,ih (low_capacity g),ih (high_capacity g),low_high]

theorem trial_full (x y : ℝ) : aim 1 x y=x := by simp [aim]

theorem full_compare (L R : Event n) (x y : ℕ)
    (a : ∀ r s, cascade n r s x ≤ value 1 r s L)
    (b : ∀ r s, cascade n r s y ≤ value 1 r s R) (r s : ℕ) :
    stage n r s x y ≤ value 1 r s (.split L R) := by
  have e : (1+1)/2=(1:ℝ) := by norm_num
  cases r <;> cases s <;>
    simp only [stage,seeing,arm,value,choosePre,after,e,trial_full,Nat.succ_pos,ite_true,
      not_lt_of_ge (le_refl (0:ℕ)),ite_false,Nat.succ_sub_one] <;>
    repeat' first | apply avg_mono | apply max_le_max | exact a _ _ | exact b _ _

theorem full_identical (L R : Event n) (x y : ℕ)
    (a : ∀ r s, value 1 r s L=cascade n r s x)
    (b : ∀ r s, value 1 r s R=cascade n r s y) (r s : ℕ) :
    value 1 r s (.split L R)=stage n r s x y := by
  have e : (1+1)/2=(1:ℝ) := by norm_num
  cases r <;> cases s <;>
    simp only [stage,seeing,arm,value,choosePre,after,e,trial_full,Nat.succ_pos,ite_true,
      not_lt_of_ge (le_refl (0:ℕ)),ite_false,Nat.succ_sub_one,a,b]

theorem hard_lower (A : Event n) (r s : ℕ) : cascade n r s (size A) ≤ value 1 r s A := by
  induction A generalizing r s with
  | leaf b => cases b <;> simp [size,value,cascade_zero]
  | @split n L R a b =>
    rw [size]
    exact (stage_lower n r s _ _).trans (full_compare L R _ _ a b _ _)

theorem hard_segment (g : m ≤ 2^n) (r s : ℕ) :
    value 1 r s (segment n m)=cascade n r s m := by
  induction n generalizing m r s with
  | zero =>
    rcases (show m=0 ∨ m=1 by norm_num at g;omega) with rfl|rfl <;>
      simp [segment,value,cascade_zero]
  | succ n ih =>
    rw [segment,full_identical _ _ _ _ (ih (low_capacity g)) (ih (high_capacity g)),stage_exact]

theorem hard_simultaneous (g : m ≤ 2^n) :
    ∃ B : Event n, size B=m ∧ ∀ r s, value 1 r s B=cascade n r s m ∧
      ∀ A : Event n, size A=m → value 1 r s B ≤ value 1 r s A := by
  refine ⟨segment n m,segment_size g,fun r s => ⟨hard_segment g r s,?_⟩⟩
  intro A h
  rw [hard_segment g,← h]
  exact hard_lower A r s

theorem hard_launch (A : Event (n+1)) :
    2^(n+1) * (value 1 1 0 (segment (n+1) (size A))-mass A) =
      (ibill (n+1) (size A):ℝ) := by
  rw [hard_segment (size_cap A),cascade_pre,size_density]
  have h : 2*low n (size A)=ibill (n+1) (size A)+size A := by
    have i := high_fit n (size A)
    have j := low_high n (size A)
    omega
  have e : 2*(low n (size A):ℝ)=(ibill (n+1) (size A):ℝ)+size A := by exact_mod_cast h
  simp only [cascade,projected,density,pow_succ]
  field_simp
  linarith only [e]

end Tilt
end

#print axioms Tilt.size_density
#print axioms Tilt.size_cap
#print axioms Tilt.segment_size
#print axioms Tilt.trial_full
#print axioms Tilt.full_compare
#print axioms Tilt.full_identical
#print axioms Tilt.hard_lower
#print axioms Tilt.hard_segment
#print axioms Tilt.hard_simultaneous
#print axioms Tilt.hard_launch
