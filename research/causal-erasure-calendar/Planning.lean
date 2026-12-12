import CoverFloor
namespace Reveal.Acquire
open Finset
open scoped Classical

abbrev Routes (k : ℕ) := Addr k → Route k

variable {k R t : ℕ} {M : Calendar k} {u : Routes k} {late : Bool}
variable {x y : World k}

def plan (M : Calendar k) (u : Routes k) (late : Bool) :
    Choice (World k) (Gate k) := fun x t =>
  if t<k then some ∅
  else if t<close M then u x.1 (t-k)
  else if t=close M then (if late then some ∅ else none)
  else if t=close M+1 then some ∅ else none

noncomputable abbrev stream (M : Calendar k) (u : Routes k) (late : Bool) :=
  induced (apparatus M) (plan M u late)

theorem constant_plan (M : Calendar k) (v : Route k) (late : Bool) :
    FixedChoice (plan M (fun _ => v) late) := fun _ _ _ => rfl

theorem plan_header (j : Fin k) :
    (stream M u late).signal x j.val=x.1 j := by
  change value (apparatus M) j.val x (plan M u late x j.val)=_
  simp [plan,j.isLt,value,apparatus,sample]

theorem address_seen (h : same (stream M u late) t x y) (le : k≤t) : x.1=y.1 := by
  funext j
  rw [←plan_header (M:=M) (u:=u) (late:=late) (x:=x) j,
      ←plan_header (M:=M) (u:=u) (late:=late) (x:=y) j]
  exact h _ (lt_of_lt_of_le j.isLt le)

theorem plan_bill (M : Calendar k) (u : Routes k) (late : Bool) (x : World k) :
    bill (plan M u late) x 0 (deadline M)=
      k+gates M (u x.1)+(if late then 1 else 0)+1 := by
  rw [split_bill]
  have h : (∑ j∈range k,charge (plan M u late x j)) = k := by
    calc
      _ = ∑ _j∈range k,(1:ℕ) :=
        sum_congr rfl fun j m => by rw [plan,ite_eq_left (mem_range.mp m)];rfl
      _ = k := by simp
  have g : gates M (extract (plan M u late) x)=gates M (u x.1) := by
    apply sum_congr rfl
    intro j m
    simp [extract,plan,close,mem_range.mp m]
  rw [h,g]
  have a := close_time M
  cases late <;> simp [plan,charge,show ¬close M<k by omega,
    show ¬close M+1<k by omega,show ¬close M+2<k by omega]

theorem plan_legal (ok : ∀ i, selectable M (u i))
    (cost : ∀ i, k+gates M (u i)+(if late then 1 else 0)+1≤R) :
    Legal (apparatus M) (plan M u late) univ 0 (deadline M) R := by
  constructor
  · intro x _ j _ _
    by_cases head : j<k
    · simp [plan,permit,apparatus,allowed,head]
    by_cases early : j<close M
    · rw [plan,ite_eq_right head,ite_eq_left early]
      cases h : u x.1 (j-k) with
      | none => trivial
      | some G =>
        have g := ok x.1 (j-k) (by unfold close at early;omega) G h
        simpa [permit,apparatus,allowed,head,early] using g
    rw [plan,ite_eq_right head,ite_eq_right early]
    by_cases a : j=close M
    · cases late <;> simp [permit,apparatus,allowed,a,
        Nat.not_lt.mpr (close_time M)]
    by_cases c : j=close M+1
    · rw [ite_eq_right a,ite_eq_left c]
      exact (show allowed M j ∅ from by simp [allowed,c,
        show ¬close M+1<k by omega])
    rw [ite_eq_right a,ite_eq_right c];trivial
  · intro x _ y _ j _ h
    rw [Nat.zero_add]
    by_cases early : j<k
    · simp [plan,early]
    have e := address_seen ((chain_same _ _ _ _ _).mp h) (by omega)
    simp [plan,e]
  intro x _
  rw [plan_bill]
  exact cost _

theorem gated_first (cover : ∀ i, sees M (u i) i)
    (h : same (stream M u false) t x y) (le : close M≤t) : x.2.1=y.2.1 := by
  have ad := address_seen h ((close_time M).trans le)
  obtain ⟨j,m,G,p,inside⟩ := cover x.1
  have a : k+j<close M := by unfold close;omega
  have e := h (k+j) (lt_of_lt_of_le a le)
  change value (apparatus M) _ x (plan M u false x (k+j))=
    value (apparatus M) _ y (plan M u false y (k+j)) at e
  simpa [plan,value,apparatus,sample,a,←ad,p,inside] using e

theorem late_first (h : same (stream M u true) t x y) (le : close M<t) :
    x.2.1=y.2.1 := by
  have e := h (close M) le
  change value (apparatus M) _ x (plan M u true x (close M))=
    value (apparatus M) _ y (plan M u true y (close M)) at e
  simpa [plan,value,apparatus,sample,Nat.not_lt.mpr (close_time M)] using e

theorem second (h : same (stream M u late) t x y) (le : close M+1<t) :
    x.2.2=y.2.2 := by
  have a := close_time M
  have e := h (close M+1) le
  change value (apparatus M) _ x (plan M u late x (close M+1))=
    value (apparatus M) _ y (plan M u late y (close M+1)) at e
  simpa [plan,value,apparatus,sample,show ¬close M+1<k by omega] using e

#print axioms constant_plan
#print axioms plan_header
#print axioms address_seen
#print axioms plan_bill
#print axioms plan_legal
#print axioms gated_first
#print axioms late_first
#print axioms second
end Reveal.Acquire
