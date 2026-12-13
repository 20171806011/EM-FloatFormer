import Transition
noncomputable section
namespace Tri

def secondB (m : ℕ) := [0,6,12,15,18,21,24,24,24,30,33,36,36,39,39,
    42,42,45,45,48,48,51,51,54,54,54,54,54].getD m 0
def secondC (m : ℕ) := [0,9,18,18,18,18,18,18,18,27,27,27,27,27,27,
    27,27,27,27,27,27,27,27,27,27,27,27,27].getD m 0

abbrev SecondThree (v : Letter → ℕ) :=
  (secondB (total v) ≤ tally v middle ∧ secondC (total v) ≤ tally v last) ∨
  (secondB (total v) ≤ tally v (pa 2)+3*top v ∧ secondC (total v) ≤ 3*pa 2 (top v))

abbrev SecondFour (v : Letter → ℕ) :=
  ((84 ≤ tally v secondB ∧ 63 ≤ tally v secondC) ∨
   (84 ≤ tally v (pa 3)+3*top v ∧ 63 ≤ 3*pa 3 (top v))) ∧
  (tally v (fun i => max (pb 3 i) (top v)) ≤ 60 →
    93 ≤ tally v (pa 3)+3*top v ∧ 72 ≤ 3*pa 3 (top v))

set_option maxHeartbeats 3000000

theorem second_grid3 : ∀ i j k : Fin 10, SecondThree (three i.val j.val k.val) := by
  decide +kernel

theorem second_grid4 : ∀ i j : Fin 28, i.val+j.val ≤ 27 →
    SecondFour (three i.val j.val (27-i.val-j.val)) := by
  decide +kernel

theorem second_three (v : Letter → ℕ) (e : ∀ i, v i ≤ 9) : SecondThree v := by
  have f : v=three (v .a) (v .b) (v .c) := by funext i;cases i <;> rfl
  rw [f]
  exact second_grid3 ⟨_,Nat.lt_succ_of_le (e .a)⟩ ⟨_,Nat.lt_succ_of_le (e .b)⟩
    ⟨_,Nat.lt_succ_of_le (e .c)⟩

theorem second_four (v : Letter → ℕ) (e : total v=27) : SecondFour v := by
  unfold total at e
  have f : v=three (v .a) (v .b) (27-v .a-v .b) := by
    funext i
    cases i <;> simp only [three];omega
  rw [f]
  exact second_grid4 ⟨v .a,by omega⟩ ⟨v .b,by omega⟩ (by simp only;omega)

variable {u : ℝ}

theorem second_child (p : 0 ≤ u) (q : u ≤ 1) (A : Event 3) :
    quad u (size A) (secondB (size A)) (secondC (size A)) ≤ value u 2 0 A := by
  cases A with
  | fork K =>
    rcases second_three (counts K) (fun i => size_limit (K i)) with ⟨l,t⟩|⟨l,t⟩
    · exact (quad_mono p q l t).trans (hold_two p q K 2 0 (by omega))
    exact (quad_mono p q l t).trans ((aim_two p q K).trans (pre_le _ 1 0 _))

theorem pre_child (p : 0 ≤ u) (A : Event 3) :
    trial u (size A) (pa 3 (size A)) ≤ value u 1 0 A := by
  rw [single_pre p]
  have e := (three_lower le_rfl A).1
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast e) p)

theorem second_root (p : 0 ≤ u) (q : u ≤ 1) (A : Event 4) (e : size A=27) :
    quad u 27 84 63 ≤ value u 2 0 A ∧
    (post A ≤ 60 → quad u 27 93 72 ≤ value u 2 0 A) := by
  cases A with
  | fork K =>
    let m (i : Letter) := size (K i)
    have h : total m=27 := e
    obtain ⟨i,g⟩ := top_mem m
    have v := route_one p q m (fun j => pa 3 (m j))
      (fun j => value u 1 0 (K j)) i (fun j => pre_child p (K j))
    rw [g,h] at v
    have d := v.trans (pre_le u 1 0 K)
    obtain ⟨a,b⟩ := second_four m h
    constructor
    · rcases a with ⟨l,t⟩|⟨l,t⟩
      · have z := total_mono (fun j => second_child p q (K j))
        rw [quad_sum,show total (fun j => size (K j))=27 from h] at z
        exact (quad_mono p q l t).trans (z.trans (stay _ _ _ _))
      exact (quad_mono p q l t).trans d
    intro s
    have r : tally m (fun j => max (pb 3 j) (top m)) ≤ post (.fork K) :=
      (lift_pair K (fun j => three_lower le_rfl (K j))).2
    obtain ⟨l,t⟩ := b (r.trans s)
    exact (quad_mono p q l t).trans d

end Tri
end

#print axioms Tri.second_grid3
#print axioms Tri.second_grid4
#print axioms Tri.second_three
#print axioms Tri.second_four
#print axioms Tri.second_child
#print axioms Tri.pre_child
#print axioms Tri.second_root
