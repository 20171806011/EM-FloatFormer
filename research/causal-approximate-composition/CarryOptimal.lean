import CarryEndpoint
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n : ℕ} [NeZero n]

def linePair (G : Channel (Fin n) (Cell n)) :=
  experiment (rowBelief n) (uniform n) (priorFiber n) G

theorem line_old (G : Channel (Fin n) (Cell n)) (f : Cell n × Bool → ℝ) :
    value (linePair G).right f =
      value (uniform n) (fun i => value (own n i) (observe (center i) f)) := by
  rw [linePair,experiment_right]
  let g (x : Cell n) := observe ((rowBelief n).t x) f x
  have e := congrArg (fun p => value p g) (same_cells n)
  change value (mix (uniform n) (priorFiber n)) g = value (mix (uniform n) (own n)) g at e
  rw [mix_test,mix_test] at e
  refine e.trans (congrArg _ (funext fun i => ?_))
  rw [own,fan_pair,fan_pair]
  rfl

theorem line_test (G : Channel (Fin n) (Cell n)) (h : 2 ≤ n) :
    value (linePair G).right auditCell = margin n - off n/n := by
  rw [line_old]
  have k (i : Fin n) : value (own n i) (observe (center i) auditCell) = margin n-rebate i := by
    apply val_on
    intro x p
    obtain ⟨j,_,rfl⟩ := (push_pos _ _ _).mp p
    exact audit_old h (i,j)
  simp only [k,val_sub,val_const,average_rebate h]

theorem code_lower (h : 2 ≤ n) (G : Channel (Fin n) (Cell n)) :
    off n/n ≤ codeError n G := by
  have g : margin n ≤ value (linePair G).left auditCell := by
    rw [linePair,experiment_left]
    refine le_trans (val_const (uniform n) (margin n)).symm.le (val_mono _ fun m => ?_)
    exact le_trans (val_const (G m) _).symm.le (val_mono _ (audit_new h m))
  have a := reward_le (linePair G) 1 1 auditCell (audit_range h)
  rw [line_test G h,one_mul,one_mul] at a
  rw [code_as_exp]
  exact le_trans (by linarith : off n / n ≤
    value (linePair G).left auditCell - (margin n - off n/n)) a

theorem code_opt (h : 2 ≤ n) : codeError n (own n) = off n/n := by
  refine le_antisymm ?_ (code_lower h _)
  let T := linePair (own n)
  let f := reject T 1 1
  have e : codeError n (own n) = value T.left f - value T.right f := by
    rw [code_as_exp]
    simpa only [tv,f,T,linePair,one_mul] using (reward_eq T 1 1).symm
  rw [e]
  change value (linePair (own n)).left f - value (linePair (own n)).right f ≤ _
  rw [line_old,linePair,experiment_left,← val_sub,← average_rebate h]
  apply val_mono
  intro i
  rw [← val_sub,← val_const (own n i) (rebate i)]
  exact val_mono _ fun x => (observe_bound (reject_range T 1 1) (moved i) (center i) x).trans_eq
    (movement h i)

theorem code_canonical (h : 2 ≤ n) :
    codeError n (inverse (source n) (encoder n)) = off n - off n/n := by
  rw [(old_fiber _).2,code_as_exp,canonical_exact _ _ _ sendCell assigned_cell]
  unfold deviation
  have t (i : Fin n) := inside_move h i
  change value (uniform n) (fun m => value (priorFiber n m)
    (fun x => |moved m - (rowBelief n).t x|)) = _
  simp only [t,val_sub,val_const,average_rebate h]

theorem line_exact (h : 2 ≤ n) :
    (∀ G, 1/((n:ℝ)*(n+1)) ≤ codeError n G) ∧
    codeError n (own n) = 1/((n:ℝ)*(n+1)) ∧
    codeError n (inverse (source n) (encoder n)) = ((n:ℝ)-1)/(n*(n+1)) := by
  have d : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have a : off n/n = 1/((n:ℝ)*(n+1)) := by unfold off; field_simp
  refine ⟨fun G => a.symm.le.trans (code_lower h G),(code_opt h).trans a,?_⟩
  rw [code_canonical h,off]
  field_simp

/-- No smaller squared-error factor works even along arbitrarily small
positive defects. Both decoders preserve the marginal record distribution. -/
theorem sharp_factor {c ε : ℝ} (h : c < 1) (a : 0 < ε) :
    ∃ (n : ℕ) (_ : NeZero n), 2 ≤ n ∧
      codeError n (own n) < ε ∧
      c*codeError n (own n) < codeError n (inverse (source n) (encoder n))^2 := by
  obtain ⟨k,b⟩ := exists_nat_gt (max 2 (max (1/ε) (3/(1-c))))
  obtain ⟨r,t,d⟩ := (max_lt_iff.mp b).imp_right max_lt_iff.mp
  have i : 2 < k := by exact_mod_cast r
  let _ : NeZero k := ⟨by omega⟩
  have y : 0 < (k:ℝ) := by linarith
  have z : 0 < (k:ℝ)+1 := by linarith
  obtain ⟨_,e,f⟩ := line_exact (n := k) i.le
  refine ⟨k,inferInstance,i.le,?_,?_⟩
  · rw [e,div_lt_iff₀ (mul_pos y z)]
    nlinarith [(div_lt_iff₀ a).mp t,mul_pos a (sq_pos_of_pos y)]
  · rw [e,f]
    field_simp
    have v := (div_lt_iff₀ (sub_pos.mpr h)).mp d
    linarith [mul_lt_mul_of_pos_right v z]

theorem exact_marginals (n : ℕ) [NeZero n] :
    outputLaw (source n) (encoder n) (own n) = source n ∧
    outputLaw (source n) (encoder n) (inverse (source n) (encoder n)) = source n := by
  simp only [outputLaw,← mix_assoc,(old_fiber _).1,(old_fiber _).2]
  exact ⟨(same_cells n).symm,rfl⟩

theorem full_right (G : Channel (Fin n) (Cell n)) :
    ∀ z, 0 < (reconstruction (rowBelief n) (source n) (encoder n) G).right.p z := by
  rintro ⟨x,y⟩
  refine (mix_pos _ _ _).mpr ⟨x,source_full x,(push_pos _ _ _).mpr ⟨y,?_,rfl⟩⟩
  cases y
  · exact sub_pos.mpr (open_cell x).2
  · exact (open_cell x).1

end Carry

#print axioms Carry.line_old
#print axioms Carry.line_test
#print axioms Carry.code_lower
#print axioms Carry.code_opt
#print axioms Carry.code_canonical
#print axioms Carry.line_exact
#print axioms Carry.sharp_factor
#print axioms Carry.exact_marginals
#print axioms Carry.full_right
