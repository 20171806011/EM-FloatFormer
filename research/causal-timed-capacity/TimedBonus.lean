import TimedPrice
namespace Reveal
variable {k T L : ℕ} {V : Supply}

def UnitBase (V : Supply) (T : ℕ) := ∀ i, i<T → 1≤slots V i
def bonus (V : Supply) (T s : ℕ) := (V T-V s)-(T-s)

theorem at_least_elapsed (base : UnitBase V T) {s t : ℕ} (le : s≤t) (stop : t≤T) :
    V s+t≤V t+s := by
  induction t,le using Nat.le_induction with
  | base => omega
  | succ t _ ih =>
    have a := ih (by omega)
    have b := base t stop
    have c := add_slots V t
    omega

theorem base_tail (base : UnitBase V T) (time : 10*k+1≤T) : TailReady k V T := by
  have a := at_least_elapsed base (show 5*k≤T by omega) (le_refl _)
  have b := at_least_elapsed base (show 7*k≤T by omega) (le_refl _)
  unfold TailReady
  omega

theorem bonus_price (pos : 0<k) (base : UnitBase V T) (time : 10*k+1≤T) :
    Limited (stream k) V T L ↔
    11*k+1-T≤bonus V T k ∧ (k≤L ∨ 11*k+1-T≤bonus V T (3*k)) := by
  have a := at_least_elapsed base (show k≤3*k by omega) (by omega)
  have b := at_least_elapsed base (show 3*k≤T by omega) (le_refl _)
  rw [exact_price pos (base_tail base time),TimedPrice,bonus,bonus]
  omega

theorem bonus_terminal (pos : 0<k) (base : UnitBase V T) (time : 10*k+1≤T) :
    Hard (stream k) V T ↔ 11*k+1-T≤bonus V T k := by
  have a := at_least_elapsed base (show k≤3*k by omega) (by omega)
  have b := at_least_elapsed base (show 3*k≤T by omega) (le_refl _)
  rw [price_terminal pos (base_tail base time),bonus]
  omega

theorem bonus_protection (pos : 0<k) (base : UnitBase V T) (time : 10*k+1≤T) :
    Limited (stream k) V T 0 ↔ 11*k+1-T≤bonus V T (3*k) := by
  have b := at_least_elapsed base (show 3*k≤T by omega) (le_refl _)
  rw [price_protected pos (base_tail base time),bonus]
  omega

/-- One extra slot on each tick s+1,...,s+k. -/
def pulse (s k : ℕ) : Supply where
  atTime t := t+min k (t-s)
  zero := by simp
  mono := by intro i j h;dsimp only;omega

theorem pulse_slots (s k i : ℕ) :
    slots (pulse s k) i=if s≤i ∧ i<s+k then 2 else 1 := by
  unfold slots
  change i+1+min k (i+1-s)-(i+min k (i-s))=_
  split <;> omega

theorem pulse_base (s k T : ℕ) : UnitBase (pulse s k) T := by
  intro i _
  rw [pulse_slots]
  split <;> omega

theorem equal_volume (k : ℕ) :
    (pulse 0 k) (10*k+1)=11*k+1 ∧
    (pulse k k) (10*k+1)=11*k+1 ∧ (pulse (3*k) k) (10*k+1)=11*k+1 := by
  simp only [pulse]
  omega

theorem three_windows (pos : 0<k) :
    ¬Hard (stream k) (pulse 0 k) (10*k+1) ∧
    Hard (stream k) (pulse k k) (10*k+1) ∧
    (∀ L, Limited (stream k) (pulse k k) (10*k+1) L ↔ k≤L) ∧
    Limited (stream k) (pulse (3*k) k) (10*k+1) 0 := by
  refine ⟨?_,?_,fun L => ?_,?_⟩
  · rw [bonus_terminal pos (pulse_base _ _ _) (le_refl _),bonus]
    simp only [pulse]
    omega
  · rw [bonus_terminal pos (pulse_base _ _ _) (le_refl _),bonus]
    simp only [pulse]
    omega
  · rw [bonus_price pos (pulse_base _ _ _) (le_refl _),bonus,bonus]
    simp only [pulse]
    omega
  rw [bonus_protection pos (pulse_base _ _ _) (le_refl _),bonus]
  simp only [pulse]
  omega

#print axioms at_least_elapsed
#print axioms base_tail
#print axioms bonus_price
#print axioms bonus_terminal
#print axioms bonus_protection
#print axioms pulse_slots
#print axioms pulse_base
#print axioms equal_volume
#print axioms three_windows
end Reveal
