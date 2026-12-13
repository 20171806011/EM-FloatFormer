import Adversary
namespace Reveal.Acquire.Outage
open Finset
open scoped Classical

abbrev Family (D : Type) (k : ℕ) := Addr k → Tape D
variable {D : Type} {k f T R t : ℕ} {M : Sensorium D k}
variable {v : Family D k} {late : Bool} {x y : Scene D k f}

def strategy (M : Sensorium D k) (f : ℕ) (v : Family D k) (late : Bool) :
    Control D k f := fun x j =>
  if j<k then some none
  else if j<C M then (v x.1.1 (j-k)).map some
  else if j=C M then (if late then some none else none)
  else if j=C M+1 then some none else none

noncomputable abbrev process (M : Sensorium D k) (f : ℕ) (v : Family D k) (late : Bool) :=
  receive M (strategy M f v late)

theorem strategy_fixed (M : Sensorium D k) (f : ℕ) (u : Tape D) (late : Bool) :
    FixedChoice (strategy M f (fun _ => u) late) := fun _ _ _ => rfl

theorem strategy_tape (j : ℕ) (h : j<M.length) :
    path (strategy M f v late) x j=v x.1.1 j := by
  unfold path
  simp [strategy,cutTime,h]
  cases v x.1.1 j <;> rfl

theorem strategy_header (j : Fin k) :
    (process M f v late).signal x j.val=some (x.1.1 j) := by
  change receipt M _ x (strategy M f v late x j.val)=_
  simp [strategy,j.isLt,receipt,sample]

theorem header_known (h : same (process M f v late) t x y) (le : k≤t) :
    x.1.1=y.1.1 := by
  funext j
  have eq := h _ (lt_of_lt_of_le j.isLt le)
  rw [strategy_header,strategy_header] at eq
  exact Option.some.inj eq

theorem charge_map (a : Option D) : charge (a.map some)=charge a := by cases a <;> rfl

theorem strategy_bill (M : Sensorium D k) (v : Family D k) (late : Bool) (x : Scene D k f) :
    bill (strategy M f v late) x 0 (H M)=
      k+count M (v x.1.1)+(if late then 1 else 0)+1 := by
  rw [split_cost]
  have head : (∑ j∈range k,charge (strategy M f v late x j))=k := by
    calc
      _ = ∑ _j∈range k,(1:ℕ) :=
        sum_congr rfl fun j m => by rw [strategy,ite_eq_left (mem_range.mp m)];rfl
      _ = k := by simp
  have gate : (∑ j∈range M.length,charge (strategy M f v late x (k+j)))=count M (v x.1.1) := by
    apply sum_congr rfl
    intro j m
    simp [strategy,cutTime,mem_range.mp m,charge_map]
  rw [head,gate]
  have a : k≤C M := close_time _
  cases late <;> simp [strategy,charge,show ¬C M<k by omega,
    show ¬C M+1<k by omega,show ¬C M+2<k by omega]

theorem strategy_legit (f : ℕ) (allow : ∀ i, admissible M (v i))
    (pay : ∀ i, k+count M (v i)+(if late then 1 else 0)+1≤R) (duration : T≤H M+1) :
    Legit M T R (strategy M f v late) := by
  constructor
  · intro x j _
    by_cases head : j<k
    · simp [strategy,canRead,head]
    by_cases early : j<C M
    · rw [strategy,ite_eq_right head,ite_eq_left early]
      cases e : v x.1.1 (j-k) with
      | none => trivial
      | some d =>
        have g := allow x.1.1 (j-k) (by rw [cutTime] at early;omega) d e
        exact ⟨by omega,early,g⟩
    rw [strategy,ite_eq_right head,ite_eq_right early]
    by_cases a : j=C M
    · cases late <;> simp [canRead,a]
    by_cases c : j=C M+1
    · rw [ite_eq_right a,ite_eq_left c]
      exact Or.inr (Or.inr c)
    rw [ite_eq_right a,ite_eq_right c];trivial
  · intro x y j _ h
    by_cases early : j<k
    · simp [strategy,early]
    have e := header_known h (by omega)
    simp [strategy,e]
  intro x
  have sub : bill (strategy M f v late) x 0 T≤bill (strategy M f v late) x 0 (H M+1) :=
    sum_le_sum_of_subset (range_mono duration)
  apply sub.trans
  have a : k≤C M := close_time _
  have free : strategy M f v late x (H M)=none := by
    simp [strategy,horizon,show ¬C M+3<k by omega]
  rw [bill,sum_range_succ,Nat.zero_add (H M),free]
  change bill (strategy M f v late) x 0 (H M)+0≤R
  rw [strategy_bill]
  exact pay _

theorem seen_early (ok : ∀ i, protects M f i (v i))
    (h : same (process M f v false) t x y) (le : C M≤t) : x.1.2.1=y.1.2.1 := by
  have address := header_known h ((close_time _).trans le)
  obtain ⟨j,m,d,e,good,live⟩ := successful_domain (ok x.1.1) x.2
  have a : k+j<C M := by rw [cutTime];omega
  have g := h (k+j) (lt_of_lt_of_le a le)
  change receipt M (k+j) x (strategy M f v false x (k+j))=
    receipt M (k+j) y (strategy M f v false y (k+j)) at g
  by_cases r : d∈y.2.val
  · simp [strategy,a,←address,e,receipt,live,r] at g
  simpa [strategy,a,←address,e,receipt,live,r,good] using g

theorem seen_late (h : same (process M f v true) t x y) (le : C M<t) :
    x.1.2.1=y.1.2.1 := by
  have eq := h (C M) le
  change receipt M _ x (strategy M f v true x (C M))=
    receipt M _ y (strategy M f v true y (C M)) at eq
  simpa [strategy,receipt,sample,C,Nat.not_lt.mpr (close_time (clock M))] using eq

theorem seen_last (h : same (process M f v late) t x y) (le : C M+1<t) :
    x.1.2.2=y.1.2.2 := by
  have eq := h (C M+1) le
  change receipt M _ x (strategy M f v late x (C M+1))=
    receipt M _ y (strategy M f v late y (C M+1)) at eq
  have a := close_time (clock M)
  simpa [strategy,receipt,sample,C,show ¬close (clock M)+1<k by omega] using eq

#print axioms strategy_fixed
#print axioms strategy_tape
#print axioms strategy_header
#print axioms header_known
#print axioms charge_map
#print axioms strategy_bill
#print axioms strategy_legit
#print axioms seen_early
#print axioms seen_late
#print axioms seen_last
end Reveal.Acquire.Outage
