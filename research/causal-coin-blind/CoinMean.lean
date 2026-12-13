import CoinThree
import CoinThird

noncomputable section
namespace Needle

/-- A two-state optimizer through cut three. The third price is too high. -/
def pairPlan : Device Bool where
  start := false
  write t i b := if t = 0 then b else if t = 1 then (i && b) else (i || b)
  read t i := if t = 0 then 1/2 else
    if t = 1 then (if i then 5/8 else 3/8) else
    if t = 2 then (if i then 7/10 else 1/2) else (if i then 5/8 else 15/56)
  valid t i := by split_ifs <;> norm_num

theorem binary_prices :
    risk pairPlan mix truth 0 = 0 ∧ risk pairPlan mix truth 1 = 0 ∧
    risk pairPlan mix truth 2 = 1/16 ∧ risk pairPlan mix truth 3 = 15/224 := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals norm_num [risk,nodes,loss_eq,out,state,walk,pairPlan,mix,iid,pbit]

def startOnly : Device Unit :=
  ⟨(),fun _ _ _ => (),fun _ _ => 1/2,fun _ _ => by norm_num⟩

theorem one_bad {S : Type} [Fintype S] (D : Device S) (g : Fintype.card S ≤ 1) :
    1/8 ≤ risk D mix truth 1 := by
  have e := small_equal (D := D) g [false] [true] rfl
  have a := le_abs_self (out D [true]-3/8)
  have b := neg_le_abs (out D [true]-5/8)
  norm_num [risk,nodes,loss,mix,iid,pbit,truth,curve,posterior,odds,score,heads,bit,e]
  linarith only [a,b]

def expectedWidth (T : ℕ) := if T = 0 then 1 else if T ≤ 2 then 2 else 3

theorem mean_width (w T : ℕ) :
    MeanRoom w mix truth T (1/16) ↔ expectedWidth T ≤ w := by
  constructor
  · rintro ⟨S,s,D,k,f⟩
    by_cases a : T = 0
    · rw [expectedWidth,ite_eq_left a]
      exact (nonempty_device D).trans k
    have u : 2 ≤ w := by
      by_contra! v
      linarith only [one_bad D (by omega),f 1 (by omega)]
    rw [expectedWidth,ite_eq_right a]
    split_ifs with h
    · exact u
    by_contra! v
    linarith only [third_lower (by omega) D,f 3 (by omega)]
  intro d
  unfold expectedWidth at d
  split_ifs at d with a b
  · subst T
    refine ⟨Unit,inferInstance,startOnly,by simpa using d,fun t h => ?_⟩
    have u : t = 0 := by omega
    rw [u]
    norm_num [risk,nodes,loss_eq,out,startOnly,mix,iid,pbit]
  · refine ⟨Bool,inferInstance,pairPlan,by simpa using d,fun t h => ?_⟩
    obtain ⟨i,j,k,_⟩ := binary_prices
    have z : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases z with z|z|z <;> rw [z] <;> linarith
  exact ⟨Tag,inferInstance,short,tag_size.trans_le d,
    fun n _ => (mean_forever n).trans (by norm_num)⟩

end Needle

#print axioms Needle.binary_prices
#print axioms Needle.one_bad
#print axioms Needle.mean_width
