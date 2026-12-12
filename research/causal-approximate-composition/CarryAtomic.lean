import CarryGapBound

open Finset
open scoped Classical
noncomputable section
namespace Carry

structure Atomic (c ρ : ℝ) : Prop where
  pos : 0 < c
  small : c < 1
  floor : 0 < ρ
  first : ρ ≤ 1-c
  second : ρ ≤ c/(1+c)

variable {I : Type} [Fintype I] {c ρ : ℝ} (a : Atomic c ρ)

def FloorProbe (ρ : ℝ) (C : Pair I) :=
  Shared C ∧ ∀ i, 0 < C.right.p i → ρ ≤ C.right.p i

def farPrice (c ρ : ℝ) := (1-(1-ρ)*c)/ρ

include a in
theorem atom_bounds :
    ρ ≤ c ∧ ρ ≤ 1-ρ ∧ 0 < 1-ρ ∧ 0 < 1-(1-ρ)*c ∧ 1/c ≤ farPrice c ρ := by
  have x := a.pos
  have y := a.small
  have u := a.floor
  have v := a.first
  have w := (le_div_iff₀ (by linarith : 0 < 1+c)).mp a.second
  have h : ρ ≤ c := by linarith [mul_pos x u]
  refine ⟨h,by linarith,by linarith,by linarith [mul_pos x u],?_⟩
  exact (div_le_div_iff₀ x u).mpr (by
    linarith only [mul_le_mul_of_nonneg_right w (sub_nonneg.mpr y.le)])

include a in
theorem price_eq :
    ρ*farPrice c ρ = 1-(1-ρ)*c := mul_div_cancel₀ _ a.floor.ne'

def leftProbe (a : Atomic c ρ) : Pair Bool :=
  ⟨toss 1 zero_le_one le_rfl,toss c a.pos.le a.small.le⟩

def rightProbe (a : Atomic c ρ) : Pair Bool :=
  ⟨toss ((1-ρ)*c) (mul_nonneg (atom_bounds a).2.2.1.le a.pos.le)
    (by linarith [(atom_bounds a).2.2.2.1]),
    toss (1-ρ) (atom_bounds a).2.2.1.le (sub_le_self _ a.floor.le)⟩

def sampleThree (a : Atomic c ρ) (C : Pair Bool) :=
  C = leftProbe a ∨ C = mirror a.pos ∨ C = rightProbe a

theorem probes_ready (C : Pair Bool) (h : sampleThree a C) : FloorProbe ρ C := by
  have p := a.floor
  have u := a.pos
  have b := a.small
  obtain ⟨k,j,_,_,_⟩ := atom_bounds a
  have l : ∀ i, ρ ≤ C.right.p i := by
    rcases h with rfl|rfl|rfl
    · intro i;cases i <;> simp only [leftProbe,toss_true,toss_false]
      · exact a.first
      exact k
    · intro i; cases i
      · exact a.second.trans (div_le_div_of_nonneg_right b.le (by linarith : 0 ≤ 1+c))
      exact a.second
    intro i
    cases i <;> simp only [rightProbe,toss_true,toss_false] <;> linarith
  exact ⟨fun i _ => p.trans_le (l i),fun i _ => l i⟩

end Carry

#print axioms Carry.atom_bounds
#print axioms Carry.price_eq
#print axioms Carry.probes_ready
