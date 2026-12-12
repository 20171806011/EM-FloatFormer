import Merge
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J]
variable {H C : Book J} {b : ℕ}
open scoped Classical

theorem critical_plan (batch : 2≤b) (room : Room O (b+1)) (crit : Critical H b) :
    ∃ r, Nonempty (Plan H O b r) ∧ b*(r+1)<width H := by
  have pos : 0<b := by omega
  have lim := critical_limit pos crit
  obtain ⟨tag,inj⟩ := tag_of_room batch room
  by_cases eq : H.card=b+2
  · obtain ⟨r,_,dim,Q,small,fit⟩ := boundary_shape batch crit eq
    exact ⟨r,merge_pair batch room inj eq small fit,by omega⟩
  obtain ⟨code,names⟩ := smaller_names (H:=H) room (by omega)
  obtain ⟨live,Q,r,fit,gap⟩ := crit.1
  cases r with
  | zero =>
    rw [Nat.mul_zero] at fit gap
    exact (gap.not_ge (zero_center live fit).le).elim
  | succ r => exact ⟨r,late_plan names fit,gap⟩

/-- A failing test on any subbook gives an actual common deadline on the
original codebook, using just one deterministic trace per target. -/
theorem expose (batch : 2≤b) (room : Room O (b+1)) (fail : ¬Cuts C b) :
    ∃ (P : Process C (Actual C) O) (T : ℕ), (∃ q, EndB P b T q) ∧ ¬Secure P b T := by
  obtain ⟨H,sub,crit⟩ := select_critical fail
  obtain ⟨r,⟨p⟩,short⟩ := critical_plan batch room crit
  obtain ⟨tag,inj⟩ := tag_of_room batch room
  exact ⟨wire C tag p,cutoff J+1+r,launch (by omega) inj p C,
    fun h => short.not_ge (stop_cost sub crit.1.1 h)⟩

theorem saturation (batch : 2≤b) (room : Room O (b+1)) (live : C.Nonempty) :
    FreeB C b O ↔ Rounded C b := by
  have pos : 0<b := by omega
  rw [← rounds pos]
  constructor
  · intro ok
    by_contra fail
    obtain ⟨P,T,yes,no⟩ := expose batch room fail
    exact no (ok _ P T yes)
  exact cuts_safe pos live

theorem finite_test (batch : 2≤b) (room : Room O (b+1)) (live : C.Nonempty) :
    FreeB C b O ↔ Local C b (b+2) :=
  (saturation batch room live).trans (rounded_test (by omega))

theorem finite_saturation (batch : 2≤b) [Fintype O]
    (sizeO : b+1≤Fintype.card O) (live : C.Nonempty) :
    FreeB C b O ↔ ∀ A : Type, FreeB C b A := by
  have room : Room O (b+1) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin];exact sizeO)
  exact (saturation batch room live).trans (unrestricted (by omega) live).symm

#print axioms critical_plan
#print axioms expose
#print axioms saturation
#print axioms finite_test
#print axioms finite_saturation
end Reveal
