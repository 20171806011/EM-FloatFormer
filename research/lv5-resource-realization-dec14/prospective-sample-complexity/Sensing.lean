import Views
/-! Exact arithmetic of one paid cutoff and the late output rule. -/
namespace ProspectiveGap
set_option maxHeartbeats 3000000

def inducedShortcut (read : Bool) (y : Bool) (amp : Int) : Int :=
  if read then (if y then -amp else amp) else 0

theorem polarity_min (unit signed : Int) :
    min (unit+signed) (unit-signed)=unit-max signed (-signed) := by omega

theorem shortcut_cap (read y : Bool) (amp : Int) :
    max (inducedShortcut read y amp) (-(inducedShortcut read y amp)) ≤ max amp (-amp) := by
  cases read <;> cases y <;> simp [inducedShortcut] <;> omega

theorem shortcut_exact (y : Bool) (amp : Int) :
    max (inducedShortcut true y amp) (-(inducedShortcut true y amp))=max amp (-amp) := by
  cases y <;> simp [inducedShortcut] <;> omega

theorem terminal_cheap_lower (unit amp : Int) (read y : Bool) :
    unit-max amp (-amp) ≤
      min (unit+inducedShortcut read y amp) (unit-inducedShortcut read y amp) := by
  rw [polarity_min]
  have := shortcut_cap read y amp
  omega

theorem terminal_cheap_attains (unit amp : Int) (y : Bool) :
    unit-max amp (-amp) =
      min (unit+inducedShortcut true y amp) (unit-inducedShortcut true y amp) := by
  rw [polarity_min,shortcut_exact]

theorem indicator_mass_sums (unit amp : Int) :
    (unit+amp)+(unit-amp)=2*unit := by omega

theorem signed_class_error (target polarity oldParity : Bool) :
    (((target ^^ polarity) ^^ oldParity) != target) = (polarity != oldParity) := by
  cases target <;> cases polarity <;> cases oldParity <;> decide

end ProspectiveGap
