import Transition
noncomputable section
namespace Tri

def thirdB (m : ℕ) := [0,9,15,21,24,30,33,36,36,42,45,48,48,54,57,60,
    60,63,63,69,72,75,75,78,78,81,81,81].getD m 0
def thirdC (m : ℕ) := [0,27,36,45,45,54,54,54,54,63,63,63,63,72,72,
    72,72,72,72,81,81,81,81,81,81,81,81,81].getD m 0
def thirdD (m : ℕ) := if m=0 then 0 else 27

abbrev LayerThree (v : Letter → ℕ) :=
  thirdB (total v) ≤ tally v middle + 3*top v ∧
  thirdC (total v) ≤ tally v last + 3*middle (top v) ∧
  thirdD (total v) ≤ 3*last (top v)

abbrev LayerFour (v : Letter → ℕ) :=
  153 ≤ tally v thirdB + 3*top v ∧
  315 ≤ tally v thirdC + 3*thirdB (top v) ∧
  270 ≤ tally v thirdD + 3*thirdC (top v) ∧
  81 ≤ 3*thirdD (top v)

set_option maxHeartbeats 3000000

theorem third_grid : ∀ i j k : Fin 10, LayerThree (three i.val j.val k.val) := by
  decide +kernel

theorem fourth_grid : ∀ i j : Fin 28, i.val+j.val ≤ 27 →
    LayerFour (three i.val j.val (27-i.val-j.val)) := by
  decide +kernel

theorem layer_three (v : Letter → ℕ) (e : ∀ i, v i ≤ 9) : LayerThree v := by
  have f : v=three (v .a) (v .b) (v .c) := by funext i;cases i <;> rfl
  rw [f]
  exact third_grid ⟨_,Nat.lt_succ_of_le (e .a)⟩ ⟨_,Nat.lt_succ_of_le (e .b)⟩
    ⟨_,Nat.lt_succ_of_le (e .c)⟩

theorem layer_four (v : Letter → ℕ) (e : total v=27) : LayerFour v := by
  unfold total at e
  have f : v=three (v .a) (v .b) (27-v .a-v .b) := by
    funext i
    cases i <;> simp only [three];omega
  rw [f]
  exact fourth_grid ⟨v .a,by omega⟩ ⟨v .b,by omega⟩ (by simp only;omega)

variable {u : ℝ}

theorem cubic_floor (p : 0 ≤ u) (q : u ≤ 1) (A : Event 3) :
    cubic u (size A) (thirdB (size A)) (thirdC (size A)) (thirdD (size A)) ≤ free u A := by
  cases A with
  | fork K =>
    obtain ⟨i,e⟩ := top_mem (counts K)
    have v := route_two p q (counts K) (fun j => middle (counts K j))
      (fun j => last (counts K j)) (fun j => free u (K j)) i (fun j => child_floor p q (K j))
    rw [e] at v
    obtain ⟨l,r,s⟩ := layer_three (counts K) (fun j => size_limit (K j))
    exact (cubic_mono p q l r s).trans v

end Tri
end

#print axioms Tri.third_grid
#print axioms Tri.fourth_grid
#print axioms Tri.layer_three
#print axioms Tri.layer_four
#print axioms Tri.cubic_floor
