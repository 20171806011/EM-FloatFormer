import FirstOrder
namespace Reveal

def delayedTwo (u : ℕ) : Supply where
  atTime i := (if 1≤i then 4 else 0)+(if u≤i ∧ 1≤i then 2 else 0)
  zero := by simp
  mono := by
    intro i j h
    simp only
    split_ifs <;> omega

theorem stop_clock (t : ℕ) : slots (delayedTwo 3) 1=0 ∧
    slots (delayedTwo 2) (t+2)=0 := by
  constructor
  · decide
  simp [slots,delayedTwo]

theorem burst_split (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    SoftSafe F (delayedTwo 2) (delayedTwo 2) 3 Bool ∧
    HardSafe (delayedTwo 2) (delayedTwo 2) 3 Bool ∧
    ¬HardSafe (delayedTwo 3) (delayedTwo 3) 3 Bool ∧
    ¬SoftSafe F (delayedTwo 3) (delayedTwo 3) 3 Bool := by
  have early : SoftSafe F (delayedTwo 2) (delayedTwo 2) 3 Bool := by
    apply fan_adequate (le_refl _)
    intro s r e
    have h : s=0 ∧ r=3 ∨ s=1 ∧ r=2 ∨ s=2 ∧ r=1 ∨ s=3 ∧ r=0 := by omega
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [envelope,treeBill,slots,delayedTwo,fractionNeed]
  have late : ¬ HardSafe (delayedTwo 3) (delayedTwo 3) 3 Bool := by
    intro ok
    have g := address_obligation (s:=1) (k:=1) (n:=0) (p:=4) (by decide)
      ok (by decide) (by decide) (by decide) (by decide)
    exact (by decide : ¬delayedTwo 3 1+(4+0)≤delayedTwo 3 3) g
  exact ⟨early,soft_implies_hard early,late,fun h => late (soft_implies_hard h)⟩

#print axioms stop_clock
#print axioms burst_split
end Reveal
