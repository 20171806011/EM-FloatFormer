import ReadBound
namespace Reveal.Acquire
open Finset
open scoped Classical
variable {k R : ℕ} {M : Calendar k}

def waitPlan (M : Calendar k) := plan M (fun _ => idle k) true

theorem wait_legal (room : k+2≤R) :
    Legal (apparatus M) (waitPlan M) univ 0 (deadline M+1) R := by
  have orig : Legal (apparatus M) (waitPlan M) univ 0 (deadline M) R :=
    plan_legal (by simp [selectable,idle]) (by simp [idle_cost,room])
  have unused (x : World k) : waitPlan M x (deadline M)=none := by
    have a := close_time M
    simp [waitPlan,plan,deadline,show ¬close M+3<k by omega]
  apply fixed_legal (constant_plan _ _ _)
  · intro x i e
    by_cases stop : i=deadline M
    · subst i
      change permit (apparatus M) _ (waitPlan M x (deadline M))
      rw [unused];trivial
    exact orig.allowed _ (mem_univ _) _ (by omega) (by omega)
  intro x
  have g := orig.reads x (mem_univ _)
  change bill (waitPlan M) x 0 (deadline M+1)≤R
  unfold bill at g ⊢
  rw [sum_range_succ,Nat.zero_add (deadline M),unused]
  exact g

theorem wait_protected (M : Calendar k) :
    Limited (induced (apparatus M) (waitPlan M)) (flatSupply 1) (deadline M+1) 0 := by
  let u : Routes k := fun _ => idle k
  apply schedule_achieved
  constructor
  · simp only [wire_count,flatSupply,one_mul,deadline,close];omega
  intro x t le
  simp only [flatSupply,one_mul]
  change width (cell (stream M u true) x t)+t≤_
  by_cases before : t≤close M
  · have g := card_le_card (segment_flat M u true x t)
    rw [segment_size] at g
    rw [width,wire_count]
    unfold deadline close
    unfold close at before
    omega
  have a := close_time M
  have first : ∀ y, same (stream M u true) t x y → x.2.1=y.2.1 :=
    fun _ h => late_first h (by omega)
  by_cases part : t≤close M+1
  · have g := first_half x (by omega) first
    unfold deadline;omega
  have g := all_seen x (M:=M) (u:=u) (late:=true) (t:=t)
    (fun y h => Prod.ext (address_seen h (by omega))
      (Prod.ext (first y h) (second h (by omega))))
  rwa [g,zero_add]

theorem extra_tick_fixed (M : Calendar k) (R : ℕ) :
    Prechosen (apparatus M) (flatSupply 1) (deadline M+1) R 0 ↔ k+2≤R := by
  constructor
  · rintro ⟨p,_,ok⟩
    exact apparatus_floor ⟨p,ok⟩
  intro room
  exact ⟨waitPlan M,constant_plan _ _ _,wait_legal room,wait_protected M⟩

theorem extra_tick_adaptive (M : Calendar k) (R : ℕ) :
    Adaptive (apparatus M) (flatSupply 1) (deadline M+1) R 0 ↔ k+2≤R := by
  constructor
  · exact apparatus_floor
  intro room
  obtain ⟨p,_,ok⟩ := (extra_tick_fixed M R).mpr room
  exact ⟨p,ok⟩

theorem time_or_selection (two : 2≤k) :
    let all := singles k (2^k) (2^k)
    let clash := singles k (2^k) 1
    Active all (k+2) 0 ∧ Switched all (k+2) 0 ∧
    (∀ R, FixedRead all R 0 ↔ k+2^k+1≤R) ∧ FixedRead all (k+2) 1 ∧
    Active clash (k+2) 0 ∧ (∀ R, ¬Switched clash R 0) ∧
    (∀ R, ¬FixedRead clash R 0) ∧ FixedRead clash (k+2) 1 ∧
    Prechosen (apparatus clash) (flatSupply 1) (deadline clash+1) (k+2) 0 := by
  have big : 4≤2^k := Nat.pow_le_pow_right (by decide : 0<2) two
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [adaptive_protected,single_access];omega
  · rw [switched_protected,single_install];omega
  · intro R
    rw [fixed_protected,single_cover];omega
  · exact repair_achieved (show 3≤2^k by omega) le_rfl le_rfl
  · rw [adaptive_protected,single_access];omega
  · intro R
    rw [switched_protected,single_install];omega
  · intro R
    rw [fixed_protected,single_cover];omega
  · exact repair_achieved (show 3≤2^k by omega) le_rfl le_rfl
  exact (extra_tick_fixed _ _).mpr le_rfl

#print axioms wait_legal
#print axioms wait_protected
#print axioms extra_tick_fixed
#print axioms extra_tick_adaptive
#print axioms time_or_selection
end Reveal.Acquire
