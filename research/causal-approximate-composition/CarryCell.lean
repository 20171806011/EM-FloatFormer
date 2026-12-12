import CarryReflect

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [Fintype M]

theorem disintegrate (W : Law M) (D : Channel M I) (f : I → M)
    (g : ∀ m x, 0 < (D m).p x → f x = m) (x : I) (m : M) :
    (mix W D).p x * (pureLaw (f x)).p m = W.p m * (D m).p x := by
  by_cases e : f x = m
  · have h : (mix W D).p x = W.p m * (D m).p x := by
      apply sum_eq_single m
      · intro i _ w
        have k : (D i).p x = 0 := le_antisymm (le_of_not_gt fun d =>
          w ((g i x d).symm.trans e)) ((D i).nn _)
        rw [k,mul_zero]
      · intro w
        exact False.elim (w (mem_univ _))
    simp [pureLaw,e,h]
  · have h : (D m).p x = 0 := le_antisymm (le_of_not_gt fun d => e (g m x d)) ((D m).nn _)
    simp [pureLaw,e,h]

theorem forward_again (W : Law M) (D : Channel M I) (f : I → M)
    (g : ∀ m x, 0 < (D m).p x → f x = m) :
    mix (mix W D) (pureLaw ∘ f) = W := by
  apply law_ext
  intro m
  change ∑ x, (mix W D).p x * (pureLaw (f x)).p m = W.p m
  simp only [disintegrate W D f g,← mul_sum,Law.total,mul_one]

theorem invert_again (W : Law M) (p : ∀ m, 0 < W.p m) (D : Channel M I) (f : I → M)
    (g : ∀ m x, 0 < (D m).p x → f x = m) :
    inverse (mix W D) (pureLaw ∘ f) = D := by
  funext m
  apply law_ext
  intro x
  apply mul_left_cancel₀ (p m).ne'
  have h := inverse_joint (mix W D) (pureLaw ∘ f) m x
  rw [forward_again W D f g] at h
  exact h.trans (disintegrate W D f g x m)

variable {n : ℕ} [NeZero n]

def source (n : ℕ) [NeZero n] := mix (uniform n) (priorFiber n)

theorem flat_fan (e : Cell n → Cell n) (f : Cell n → ℝ) :
    value (mix (uniform n) (fan e)) f = ((n:ℝ)⁻¹ * (1/2)) * ∑ x, f (e x) := by
  rw [mix_test,value,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [fan_pair,Fintype.sum_bool]
  simp only [uniform]
  ring

theorem same_cells (n : ℕ) [NeZero n] :
    source n = mix (uniform n) (own n) := by
  apply test_ext
  intro f
  rw [source,priorFiber,own,flat_fan,flat_fan]
  exact congrArg _ ((swing n).sum_comp f)

theorem source_full (x : Cell n) : 0 < (source n).p x := by
  rw [same_cells]
  refine (mix_pos _ _ _).mpr ⟨x.1,?_,(push_pos _ _ _).mpr ⟨x.2,?_,rfl⟩⟩
  · exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  · cases x.2 <;> norm_num [fair,toss]

def encoder (n : ℕ) : Channel (Cell n) (Fin n) := pureLaw ∘ sendCell

theorem old_fiber (n : ℕ) [NeZero n] :
    mix (source n) (encoder n) = uniform n ∧
    inverse (source n) (encoder n) = priorFiber n := by
  have h (x : Fin n) : 0 < (uniform n).p x :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  exact ⟨forward_again _ _ sendCell assigned_cell,invert_again (uniform n) h _ sendCell assigned_cell⟩

def codeError (n : ℕ) [NeZero n] (G : Channel (Fin n) (Cell n)) :=
  tv (reconstruction (rowBelief n) (source n) (encoder n) G)

theorem code_as_exp (G : Channel (Fin n) (Cell n)) :
    codeError n G = tv (experiment (rowBelief n) (uniform n) (priorFiber n) G) := by
  rw [codeError,bayes_swap,(old_fiber _).1,(old_fiber _).2]

end Carry

#print axioms Carry.disintegrate
#print axioms Carry.forward_again
#print axioms Carry.invert_again
#print axioms Carry.flat_fan
#print axioms Carry.same_cells
#print axioms Carry.source_full
#print axioms Carry.old_fiber
#print axioms Carry.code_as_exp
