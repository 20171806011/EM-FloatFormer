import CoinResonance
import CoinWindows
import CoinSaturate

noncomputable section
namespace Needle

variable {T t w : ℕ}

def cutoff (T : ℕ) := T/4 + 2*scale T + 37

/-- This counter keeps only enough counts to distinguish the low typical
window. A single shared counter works for all earlier cuts. -/
def typical (T : ℕ) : Device (Fin (cutoff T)) where
  start := liftName (by unfold cutoff;omega) 0
  write _ s b := liftName (by unfold cutoff;omega) (s.val + bit b)
  read t s := if t < 36 then curve (2*(s.val:ℤ)-t)
              else if 4*s.val < t+5*scale t then 1/4 else 3/4
  valid t s := by
    split
    · exact curve_valid _
    split <;> norm_num

theorem typical_state (T : ℕ) (x : Word) :
    (state (typical T) x).val = min (heads x) (cutoff T - 1) := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x b ih =>
    rw [one_write,heads_append]
    change min ((state (typical T) x).val + bit b) (cutoff T-1) = _
    rw [ih,heads,heads,Nat.add_zero]
    omega

theorem typical_symmetric (T t : ℕ) : ByCount (typical T) t := by
  intro x y l k f
  have e : state (typical T) x = state (typical T) y :=
    Fin.ext (by rw [typical_state,typical_state,f])
  rw [out,out,l,k,e]

theorem typical_out (T : ℕ) (x : Word) (l : x.length = t) :
    out (typical T) x = if t < 36
      then curve (2*((min (heads x) (cutoff T-1):ℕ):ℤ)-t)
      else if 4*min (heads x) (cutoff T-1) < t+5*scale t then 1/4 else 3/4 := by
  rw [← typical_state,← l]
  rfl

theorem typical_mean (T : ℕ) : Mean (typical T) mix truth T (1/16) := by
  intro t h
  rcases lt_or_ge t 36 with e|e
  · have y (x : Word) (l : x.length = t) : out (typical T) x = truth x := by
      have q := heads_le x
      rw [typical_out T _ l,ite_eq_left e,min_eq_left (by unfold cutoff;omega),truth,score,l]
    rw [exact_risk y]
    norm_num
  have k : scale t ≤ scale T := Nat.succ_le_succ (Nat.sqrt_le_sqrt h)
  have u : 5*scale t ≤ t := by
    have q := scale_bounds t
    have a : 7 ≤ scale t := by
      by_contra! v
      nlinarith
    have g : scale t - 1+1 = scale t := by omega
    nlinarith [show (scale t-1+1)^2 = (scale t)^2 by rw [g]]
  apply windows_ok
  apply windows
  intro x l
  rw [typical_out T _ l,ite_eq_right (not_lt.mpr e)]
  split
  next s =>
    left
    refine ⟨rfl,?_⟩
    norm_num [Near,center]
    unfold cutoff at s
    omega
  next s =>
    right
    refine ⟨rfl,?_⟩
    norm_num [Near,center]
    omega

theorem symmetric_mean_sufficient (T : ℕ) : CountRoom (cutoff T) T :=
  ⟨Fin (cutoff T),inferInstance,typical T,by simp,typical_mean T,
      fun t _ => typical_symmetric T t⟩

theorem symmetric_mean_band (T : ℕ) : CountRoom (T/4 + 2*scale T + 37) T ∧
    ∀ w, CountRoom w T → T < 4*(w + (4*scale T + 1024)) := by
  refine ⟨symmetric_mean_sufficient T,fun w q => ?_⟩
  change T < 4*(w+allowance T)
  rcases le_or_gt w T with e|e
  · have k : scale w ≤ scale T := Nat.succ_le_succ (Nat.sqrt_le_sqrt e)
    have u := symmetric_mean_necessary q
    exact u.trans_le (Nat.mul_le_mul_left 4 (Nat.add_le_add_left
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 k) 1024) w))
  omega

end Needle

#print axioms Needle.typical_state
#print axioms Needle.typical_symmetric
#print axioms Needle.typical_out
#print axioms Needle.typical_mean
#print axioms Needle.symmetric_mean_sufficient
#print axioms Needle.symmetric_mean_band
