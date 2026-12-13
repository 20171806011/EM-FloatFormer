import Domains
namespace Reveal.Acquire.Outage
open Finset
open scoped Classical
variable {D : Type} {k f T R L s : ℕ} {M : Sensorium D k}
variable {p : Control D k f} {i : Addr k} {F : Loss D f}

def silent (i : Addr k) (F : Loss D f) : Scene D k f := (quiet i,F)

theorem path_eq (p : Control D k f) (x : Scene D k f) (j : ℕ) (d : D) :
    path p x j=some d ↔ p x (k+j)=some (some d) := by
  unfold path
  cases p x (k+j) <;> simp

theorem actual (ok : Legit M T R p) (le : H M≤T) (x : Scene D k f) :
    admissible M (path p x) := by
  intro j m d e
  have a := ok.allowed x (k+j) (by rw [horizon,cutTime] at le;omega)
  rw [(path_eq _ _ _ _).mp e] at a
  simpa using a.2.2

theorem address_cost (ok : AtTime M T R L p) (i : Addr k) (F : Loss D f) (j : Fin k) :
    charge (p (silent i F) j.val)=1 := by
  let i' : Addr k := fun a => if a=j then !(i a) else i a
  cases h : p (silent i F) j.val with
  | some d => rfl
  | none =>
    have eq : quiet i=quiet i' := by
      apply separates (x:=silent i F) (y:=silent i' F) ok
      intro t _
      by_cases hit : t=j.val
      · subst t;rw [h];rfl
      cases a : p (silent i F) t with
      | none => rfl
      | some test =>
        cases test with
        | some d => simp [receipt,silent,quiet]
        | none =>
          by_cases early : t<k
          · have ne : (⟨t,early⟩ : Fin k)≠j := fun e => hit (congrArg Fin.val e)
            simp [receipt,sample,silent,quiet,early,i',ne]
          simp [receipt,sample,silent,quiet,early]
    have no := congrFun (congrArg Prod.fst eq) j
    simp [quiet,i'] at no

theorem c_cost (ok : AtTime M T R L p) (i : Addr k) (F : Loss D f) :
    charge (p (silent i F) (C M+1))=1 := by
  cases h : p (silent i F) (C M+1) with
  | some d => rfl
  | none =>
    have eq : quiet i=(i,false,true) := by
      apply separates (x:=silent i F) (y:=((i,false,true),F)) ok
      intro t _
      by_cases hit : t=C M+1
      · subst t;rw [h];rfl
      cases a : p (silent i F) t with
      | none => rfl
      | some test =>
        cases test with
        | some d => simp [receipt,silent,quiet]
        | none =>
          unfold C at hit
          simp [receipt,sample,silent,quiet,hit]
    simp [quiet] at eq

theorem masked (ok : Legit M T R p) (long : H M≤T) (cut : s≤M.length)
    (lost : domains M i (path p (silent i F)) s⊆F.val)
    (z : Payload) (t : ℕ) (le : t<k+s) :
    receipt M t (silent i F) (p (silent i F) t)=
      receipt M t ((i,z),F) (p (silent i F) t) := by
  cases h : p (silent i F) t with
  | none => rfl
  | some test =>
    cases test with
    | none =>
      have a : t<close (clock M) := by change t<k+M.length;omega
      simp [receipt,sample,silent,quiet,a]
    | some d =>
      by_cases early : t<k
      · have a := ok.allowed (silent i F) t (by rw [horizon,cutTime] at long;omega)
        rw [h] at a
        exact False.elim ((Nat.not_le.mpr early) a.1)
      by_cases inside : i∈M.mask d
      · have a : d∈F.val := by
          apply lost
          refine (belongs_domain _ _ _ _ _).mpr ⟨⟨t-k,by omega,?_⟩,inside⟩
          rw [path_eq,show k+(t-k)=t by omega,h]
        simp [receipt,silent,a]
      simp [receipt,silent,quiet,inside]

#print axioms path_eq
#print axioms actual
#print axioms address_cost
#print axioms c_cost
#print axioms masked
end Reveal.Acquire.Outage
