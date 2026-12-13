import Packed

namespace Separation
open Dimension
noncomputable section

/-- This is a minimum for the specified binary ring/reset family only.
    Colors and the reset probability may vary, and no lower bound on
    deterministic width is included as an entrance requirement. -/
def feasible (W n : ℕ) : Prop :=
  2≤n ∧ ∃ (L : ℕ) (h : 4≤L) (f : Fin L → Bool) (p : ℝ) (lo : 0≤p) (hi : p≤1),
    W=L+2 ∧ saturated (script h f) (L+1) n ∧ saturated (script h f) (L+2) (n-1) ∧
    saturated (script h f) (L+3) (n-2) ∧
    99/100 ≤ mass (law p lo hi) (L+1+n) (global h f)

theorem all_lower {W n : ℕ} (ok : feasible W n) : 11395≤W ∧ 15≤n := by
  obtain ⟨len,L,h,f,p,lo,hi,rfl,_,_,sat,pr⟩ := ok
  have g := minimum len sat pr
  rw [count_names] at g
  exact g.symm

def pShort : ℝ := 1/1719
theorem short_lo : 0≤pShort := by unfold pShort;norm_num
theorem short_hi : pShort≤1 := by unfold pShort;norm_num

theorem realize {L n r : ℕ} {h : 4≤L} {f : Fin L → Bool}
    (mark : Marked h f) (code : Windows f r) (len : r+2≤n) (g : above L n) :
    Gap h f n pShort short_lo short_hi ∧
      99/100 < mass (law pShort short_lo short_hi) (L+1+n) (global h f) := by
  have cert : Gap h f n pShort short_lo short_hi := by
    refine ⟨count_names _,all_cuts mark code len,probability h _ n _ _ _,?_,?_,upper _ _⟩
    · intro V _ d s o sol
      exact deterministic_cost mark code len sol
    · rw [Fintype.card_option,count_names]
  refine ⟨cert,?_⟩
  rw [cert.exactRisk]
  exact g

attribute [local irreducible] above

/-- 11393 positions, 11395 names, left 11394 and right 15,
    with exact one-step reset probability 1/1719. -/
theorem example_11395 :
    let h : 4≤11393 := by decide
    Gap h shorter 15 pShort short_lo short_hi ∧
      99/100 < mass (law pShort short_lo short_hi) 11409 (global h shorter) :=
  realize short_mark short_windows (by decide) witness_99

theorem entrant {L n : ℕ} {h : 4≤L} {f : Fin L → Bool} (len : 2≤n)
    (cert : Gap h f n pShort short_lo short_hi ∧
      99/100 < mass (law pShort short_lo short_hi) (L+1+n) (global h f)) :
    feasible (L+2) n :=
  ⟨len,L,h,f,pShort,short_lo,short_hi,rfl,cert.1.three.1,cert.1.three.2.1,
    cert.1.three.2.2,cert.2.le⟩

attribute [local irreducible] feasible

/-- Simultaneous least width and least right length among all entrants.
    The attaining entrant moreover needs exactly 11396 deterministic names. -/
theorem sharp :
    feasible 11395 15 ∧ ∀ W n : ℕ, feasible W n → 11395≤W ∧ 15≤n :=
  ⟨entrant (L:=11393) (n:=15) (f:=shorter) (h:=by decide) (by decide) example_11395,
    fun _ _ => all_lower⟩

#print axioms all_lower
#print axioms short_lo
#print axioms short_hi
#print axioms realize
#print axioms example_11395
#print axioms entrant
#print axioms sharp
end
end Separation
