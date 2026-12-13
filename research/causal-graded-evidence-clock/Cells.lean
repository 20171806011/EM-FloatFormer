import Reports

noncomputable section
namespace Grade
open Finset

/-- This part works in integer risk units 1/3110400. The Boolean selects
    the low-label supporting slope (true) or the high-label slope (false). -/
abbrev Mask := Fin 6 → Bool
def sumMask (g : Mask) (f : Fin 6 → ℕ) : ℕ :=
  (if g 0 then f 0 else 0) + (if g 1 then f 1 else 0) +
  (if g 2 then f 2 else 0) + (if g 3 then f 3 else 0) +
  (if g 4 then f 4 else 0) + (if g 5 then f 5 else 0)
def rent (b : Bool) : ℕ := if b then 6960 else 3375
def credits (b : Bool) : Fin 6 → ℕ :=
  ![32400,32400,60400+rent b,60400+rent b,84960+rent b,84960+rent b]
def cellRisk (t u : Tick) (g : Mask) :=
  readCost u (sumMask g (fun i => (table t i).1)) (sumMask g (fun i => (table t i).2))

theorem expand_mask (g : Mask) (f : Fin 6 → ℕ) :
    sumMask g f = ∑ i, if g i then f i else 0 := by rw [Fin.sum_univ_six];rfl

theorem stop_credit (b : Bool) (t : Tick) (i : Fin 6) :
    credits b i ≤ now t i ∧ (credits b i = now t i ↔ i.val<2) := by
  cases b <;> cases t <;> fin_cases i <;> decide

def code (g : Mask) :=
  sumMask g ![1,2,4,8,16,32]

def compact (b : Bool) (t u : Tick) (g : Mask) : Bool :=
  let q := sumMask g (credits b)
  let y := cellRisk t u g + rent b
  decide (q ≤ y) && (decide (q < y) ||
    ((if b then [4,8,16,32,20,40].contains (code g)
      else decide (sumMask g (fun _ => 1) = 1)) &&
      (!(decide (t=Tick.s) && decide (u=Tick.s)) || (!g 4 && !g 5))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
theorem all_cell_checks :
    ∀ (b h0 h1 m0 m1 w0 w1 : Bool),
      let g : Mask := ![h0,h1,m0,m1,w0,w1]
      compact b .s .s g && compact b .s .l g && compact b .l .s g := by
  decide +kernel

theorem cell_credit (b : Bool) (t u : Tick) (g : Mask) (hu : fits t u) :
    sumMask g (credits b) ≤ cellRisk t u g + rent b := by
  have he := all_cell_checks b (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
  have hg : (![g 0,g 1,g 2,g 3,g 4,g 5] : Mask) = g := by
    funext i
    fin_cases i <;> rfl
  simp only [hg,Bool.and_eq_true] at he
  have hc : compact b t u g = true := by
    cases t <;> cases u
    · exact he.1.1
    · exact he.1.2
    · exact he.2
    exact (timing.2.2.2.2.2.1 hu).elim
  simp only [compact,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact hc.1

end Grade
#print axioms Grade.expand_mask
#print axioms Grade.stop_credit
#print axioms Grade.all_cell_checks
#print axioms Grade.cell_credit
