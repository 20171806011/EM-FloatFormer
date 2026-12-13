import Exchange
namespace Reveal
variable {J X O : Type} {S : Book J} {tag : Bool → O} {t c : ℕ}

def recode (tag : Bool → O) (P : Process S X Bool) : Process S X O where
  goal := P.goal
  signal x t := tag (P.signal x t)
  inside := P.inside
  full := P.full

theorem recode_same (inj : Function.Injective tag) (P : Process S X Bool) (x y : X) :
    same (recode tag P) t x y ↔ same P t x y :=
  ⟨fun h i l => inj (h i l),fun h i l => congrArg tag (h i l)⟩

theorem unit_gap (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (inj : Function.Injective tag) (small : c≤1) :
    ¬Converts F O (flatSupply 1) (flatSupply c) 11 := by
  intro ok
  obtain ⟨x,g⟩ := soft_on_time (k:=1) (by decide) F
  have a : SoftOn (recode tag (stream 1)) (flatSupply 1) 11 x := by
    have h := flat_fraction g
    exact ⟨fun _ _ _ s => h.causal _ _ _ ((recode_same inj _ _ _).mp s),
      h.init,h.within,h.speed,h.done⟩
  obtain ⟨z,r⟩ := ok _ _ _ _ x a
  have bad : EndB (stream 1) 1 11 z := by
    refine ⟨fun _ _ _ s => r.causal _ _ _ ((recode_same inj _ _ _).mpr s),r.init,?_,r.done⟩
    intro u t lt
    have k := r.speed u t lt
    rw [flat_slots] at k
    exact k.trans small
  have m := collision bad
  omega

theorem unit_speed_iff (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (inj : Function.Injective tag) :
    (∀ T, Converts F O (flatSupply 1) (flatSupply c) T) ↔ 2≤c := by
  constructor
  · intro h
    by_contra! small
    exact unit_gap F inj (by omega : c≤1) (h 11)
  intro speed T
  exact flat_speed F O (by omega)

#print axioms recode_same
#print axioms unit_gap
#print axioms unit_speed_iff
end Reveal
