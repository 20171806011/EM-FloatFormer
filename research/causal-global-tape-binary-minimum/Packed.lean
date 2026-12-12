import Width
import ShortData

set_option exponentiation.threshold 20000
namespace Separation
open Letter Name Dimension ShortData
noncomputable section

theorem sound {k i : ℕ} (p : ShortData.segment k i=true) (j : ℕ) (lo : i≤j) (hi : j < i+2^k) :
    checked j=true := by
  induction k generalizing i with
  | zero =>
    have eq : j=i := by simp at hi;omega
    subst j
    exact p
  | succ k ih =>
    rw [ShortData.segment,Bool.and_eq_true] at p
    rw [Nat.pow_succ] at hi
    by_cases le : j < i+2^k
    · exact ih p.1 lo le
    · exact ih p.2 (by omega) (by omega)

theorem cells (i : Fin 11393) :
    (0 < ShortData.code i.val ∧ ShortData.code i.val < 16383) ∧ lookup (ShortData.code i.val)=i.val := by
  have bound : i.val < 11393 := i.isLt
  have ok := sound certified i.val (by omega) (by norm_num;omega)
  unfold checked at ok
  simpa only [decide_eq_false (Nat.not_le.mpr bound), Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using ok

def shorter (i : Fin 11393) : Bool := ink.testBit i.val

theorem short_mark : Marked (by decide : 4≤11393) shorter := by
  exact ⟨starts.1,starts.2⟩

theorem read_cell (i : Fin 11393) (k : ℕ) (l : k<14) :
    (ShortData.code i.val).testBit k=shorter (rot i k) := by
  unfold ShortData.code shorter
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_shiftRight,
      doubled,Nat.testBit_or,Nat.testBit_shiftLeft]
  change (_ || _) = ink.testBit ((i.val+k)%11393)
  by_cases e : i.val+k<11393
  · rw [Nat.mod_eq_of_lt e,decide_eq_false (Nat.not_le.mpr e),Bool.false_and,Bool.or_false]
  · have ge := Nat.le_of_not_gt e
    have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bounded
      (Nat.pow_le_pow_right (by decide) ge))
    rw [z,decide_eq_true ge,Bool.true_and,Bool.false_or,Nat.mod_eq_sub_mod ge,
      Nat.mod_eq_of_lt (by omega : i.val+k-11393 < 11393)]

theorem high_zero (i : Fin 11393) (k : ℕ) (ge : 14≤k) :
    (ShortData.code i.val).testBit k=false := by
  rw [ShortData.code,Nat.testBit_mod_two_pow,decide_eq_false (Nat.not_lt.mpr ge),Bool.false_and]

theorem short_windows : Windows shorter 13 := by
  constructor
  · intro i j ne
    by_contra! bad
    have e : ShortData.code i.val=ShortData.code j.val := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases l : k<14
      · rw [read_cell i k l,read_cell j k l,bad k (by omega)]
      · rw [high_zero _ k (by omega),high_zero _ k (by omega)]
    apply ne
    apply Fin.ext
    rw [←(cells i).2,e,(cells j).2]
  · intro i b
    obtain ⟨⟨pos,top⟩,_⟩ := cells i
    by_contra! bad
    cases b with
    | false =>
      have e : ShortData.code i.val=2^14-1 := by
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.testBit_two_pow_sub_one]
        by_cases l : k<14
        · rw [read_cell i k l,decide_eq_true l]
          exact Bool.eq_true_of_not_eq_false (bad k (by omega))
        · rw [high_zero _ k (by omega),decide_eq_false l]
      omega
    | true =>
      have e : ShortData.code i.val=0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.zero_testBit]
        by_cases l : k<14
        · rw [read_cell i k l]
          exact Bool.eq_false_iff.mpr (bad k (by omega))
        · exact high_zero _ k (by omega)
      omega

#print axioms sound
#print axioms cells
#print axioms short_mark
#print axioms read_cell
#print axioms high_zero
#print axioms short_windows
end
end Separation
