import CoinSymPrice
import CoinFrontier

noncomputable section
namespace Needle

variable {T w : ℕ} {ε : ℝ}

def saturate {w : ℕ} (v : 0 < w) : Device (Fin w) where
  start := liftName v 0
  write _ s b := liftName v (s.val + bit b)
  read t s := if s.val = w-1 then (curve t + curve (2*(w:ℤ)-2-t))/2
              else curve (2*(s.val:ℤ)-t)
  valid t s := by
    split
    · have a := curve_valid t
      have b := curve_valid (2*(w:ℤ)-2-t)
      constructor <;> linarith
    exact curve_valid _

theorem saturated (v : 0 < w) (x : Word) :
    (state (saturate v) x).val = min (heads x) (w-1) := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x b ih =>
    rw [one_write,heads_append]
    change min ((state (saturate v) x).val + bit b) (w-1) = _
    rw [ih,heads,heads,Nat.add_zero]
    omega

theorem saturation_symmetric (v : 0 < w) (T : ℕ) : ByCount (saturate v) T := by
  intro x y l k f
  have e : state (saturate v) x = state (saturate v) y :=
    Fin.ext (by rw [saturated,saturated,f])
  rw [out,out,l,k,e]

theorem saturation_upper (v : 0 < w) (p : 0 ≤ ε) (k : symmetricCost T w ≤ ε) :
    Uniform (saturate v) truth T ε := by
  intro x l
  rw [out,truth]
  change |(if (state (saturate v) x).val = w-1 then
      (curve x.length+curve (2*(w:ℤ)-2-x.length))/2 else
      curve (2*((state (saturate v) x).val:ℤ)-x.length)) - curve (score x)| ≤ ε
  rw [saturated]
  split
  next h =>
    have e := heads_le x
    have a := curve_mono (show 2*(w:ℤ)-2-x.length ≤ score x by unfold score;omega)
    have b := curve_mono (score_bounds x).2
    have u := curve_mono (show (x.length:ℤ) ≤ T by omega)
    have z := curve_mono (show 2*(w:ℤ)-2-T ≤ 2*(w:ℤ)-2-x.length by omega)
    unfold symmetricCost at k
    apply abs_le.mpr
    constructor <;> linarith only [a,b,u,z,k]
  next h =>
    rw [show min (heads x) (w-1) = heads x by omega,score,sub_self,abs_zero]
    exact p

def SymRoom (w T : ℕ) (ε : ℝ) :=
  ∃ (S : Type) (_ : Fintype S) (D : Device S),
    Fintype.card S ≤ w ∧ Uniform D truth T ε ∧ ByCount D T

/-- The lower bound uses just terminal accuracy and terminal report invariance.
The upper bound gives permutation invariant states, at every cut. -/
theorem symmetric_frontier (p : 0 ≤ ε) :
    SymRoom w T ε ↔ 0 < w ∧ symmetricCost T w ≤ ε := by
  constructor
  · rintro ⟨S,s,D,n,q,c⟩
    have : Nonempty S := ⟨D.start⟩
    refine ⟨Fintype.card_pos.trans_le n,?_⟩
    rcases le_or_gt w T with v|v
    · exact symmetric_lower c v n (fun x l => q x l.le)
    have m := curve_mono (show (T:ℤ) ≤ 2*(w:ℤ)-2-T by omega)
    unfold symmetricCost
    linarith
  rintro ⟨v,k⟩
  exact ⟨Fin w,inferInstance,saturate v,by simp,saturation_upper v p k,saturation_symmetric v T⟩

/-- One small accuracy change forces a report to depend on order, even for
this exchangeable source. -/
theorem split_price :
    UniformRoom 4 truth 5 (3/56) ∧ ¬ SymRoom 4 5 (3/56) ∧ SymRoom 5 5 (3/56) := by
  rw [stable_width le_rfl (by norm_num),symmetric_frontier (by norm_num),
      symmetric_frontier (by norm_num)]
  norm_num [width,symmetricCost,curve,posterior,odds]

end Needle

#print axioms Needle.saturated
#print axioms Needle.saturation_symmetric
#print axioms Needle.saturation_upper
#print axioms Needle.symmetric_frontier
#print axioms Needle.split_price
