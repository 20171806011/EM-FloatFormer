import Cells

noncomputable section
namespace Grade
open Finset

/-- A decision to stop precedes the allocation of a persistent message.
    No elapsed-time or timing label is recorded outside the message. -/
abbrev Assignment (m : ℕ) := Fin 6 → Option (Fin m)
variable {m : ℕ}

def halt (a : Assignment m) : Mask := fun i => decide (a i=none)
def cell (a : Assignment m) (j : Fin m) : Mask := fun i => decide (a i=some j)
def units (t : Tick) (a : Assignment m) (u : Fin m → Tick) : ℕ :=
  sumMask (halt a) (now t) + ∑ j, cellRisk t (u j) (cell a j)

theorem split_credit (a : Assignment m) (f : Fin 6 → ℕ) :
    sumMask (halt a) f + ∑ j, sumMask (cell a j) f = ∑ i, f i := by
  simp only [expand_mask,halt,cell,decide_eq_true_eq]
  rw [sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases a i <;> simp

theorem rent_bound (t : Tick) (a : Assignment m) (u : Fin m → Tick)
    (h : ∀ j, fits t (u j)) (b : Bool) :
    355520 + 4*rent b ≤ units t a u + m*rent b := by
  have hc : 355520 + 4*rent b = ∑ i, credits b i := by
    cases b <;> norm_num [credits,rent,Fin.sum_univ_six]
  have hh : sumMask (halt a) (credits b) ≤ sumMask (halt a) (now t) := by
    rw [expand_mask,expand_mask]
    apply sum_le_sum
    intro i _
    split
    · exact (stop_credit b t i).1
    exact le_rfl
  have hs := sum_le_sum (s:=univ) (fun j _ => cell_credit b t (u j) (cell a j) (h j))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  rw [hc,← split_credit a,units,add_assoc]
  exact add_le_add hh hs

theorem packed_lower (t : Tick) (a : Assignment m) (u : Fin m → Tick)
    (h : ∀ j, fits t (u j)) :
    383360 ≤ units t a u + m*6960 ∧ 369020 ≤ units t a u + m*3375 := by
  exact ⟨rent_bound t a u h true,rent_bound t a u h false⟩

theorem four_necessary (t : Tick) (a : Assignment m) (u : Fin m → Tick)
    (h : ∀ j, fits t (u j)) (hp : units t a u ≤ 355520) : 4 ≤ m := by
  have he := (packed_lower t a u h).1
  omega

/-- A compact preallocated word attains the two affine pieces for 2…6.
    Each preallocation starts short; all its continuations use long. -/
def w2 : Assignment 2 := ![none,none,some 0,some 1,some 0,some 1]
def w3 : Assignment 3 := ![none,none,some 0,some 1,some 0,some 2]
def w4 : Assignment 4 := ![none,none,some 0,some 1,some 2,some 3]
def w5 : Assignment 5 := ![none,some 0,some 1,some 2,some 3,some 4]
def w6 : Assignment 6 := ![some 0,some 1,some 2,some 3,some 4,some 5]

theorem packed_attain_pre :
    units .s w2 (fun _ => .l) = 369440 ∧
    units .s w3 (fun _ => .l) = 362480 ∧
    units .s w4 (fun _ => .l) = 355520 ∧
    units .s w5 (fun _ => .l) = 352145 ∧
    units .s w6 (fun _ => .l) = 348770 := by
  simp only [units,Fin.sum_univ_two,Fin.sum_univ_three,Fin.sum_univ_four,
    Fin.sum_univ_five,Fin.sum_univ_six]
  decide +kernel

theorem packed_attain_flex :
    units .s w2 ![.l,.l] = 369440 ∧
    units .s w3 ![.l,.s,.l] = 362480 ∧
    units .s w4 ![.s,.s,.l,.l] = 355520 ∧
    units .s w5 ![.s,.s,.s,.l,.l] = 352145 ∧
    units .s w6 ![.s,.s,.s,.s,.l,.l] = 348770 := by
  simp only [units,Fin.sum_univ_two,Fin.sum_univ_three,Fin.sum_univ_four,
    Fin.sum_univ_five,Fin.sum_univ_six]
  decide +kernel

end Grade
#print axioms Grade.split_credit
#print axioms Grade.rent_bound
#print axioms Grade.packed_lower
#print axioms Grade.four_necessary
#print axioms Grade.packed_attain_pre
#print axioms Grade.packed_attain_flex
