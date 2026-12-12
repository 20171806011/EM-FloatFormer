import RobustPlan
namespace Reveal.Acquire.Outage
open Finset
open scoped Classical

theorem transport {X Y J O V : Type} [Fintype J] [DecidableEq J] {B B' : Book J}
    {P : Process B X O} {Q : Process B' Y V} {U : Supply} {T L : ℕ}
    (π : Y → X) (target : ∀ y,P.goal (π y)=Q.goal y)
    (simulation : ∀ t x y, same Q t x y → same P t (π x) (π y))
    (ok : Limited P U T L) : Limited Q U T L := by
  obtain ⟨q,e,safe⟩ := ok
  refine ⟨fun y => q (π y),⟨?_,?_,?_,?_⟩,?_⟩
  · exact fun t x y h => e.causal _ _ _ (simulation _ _ _ h)
  · exact fun x => e.init _
  · exact fun x => e.speed _
  · intro x
    rw [e.done,target]
  intro x t le
  rw [←target]
  exact safe _ _ le

variable {D : Type} {k f R t L : ℕ} {M : Sensorium D k}
variable {v : Family D k} {late : Bool} {x y : Scene D k f}

/-- This is a *simulation target* in the previous noiseless model, not
a gate available to the robust controller. On its final early tick only,
the reference tree is told b, or it waits for the global fallback. -/
def proxy (M : Sensorium D k) (late : Bool) : Routes k :=
  fun _ j => if late then none else if j+1=M.length then some univ else none

theorem simulate (early : late=false → ∀ i, protects M f i (v i))
    (h : same (process M f v late) t x y) :
    same (stream (clock M) (proxy M late) late) t x.1 y.1 := by
  intro j e
  by_cases head : j<k
  · have eq := h j e
    change (process M f v late).signal x (⟨j,head⟩ : Fin k).val=
      (process M f v late).signal y (⟨j,head⟩ : Fin k).val at eq
    rw [strategy_header,strategy_header] at eq
    exact (plan_header (M:=clock M) (u:=proxy M late) (late:=late)
      (x:=x.1) ⟨j,head⟩).trans ((Option.some.inj eq).trans (plan_header _).symm)
  change value (apparatus (clock M)) j x.1 (plan (clock M) (proxy M late) late x.1 j)=
    value (apparatus (clock M)) j y.1 (plan (clock M) (proxy M late) late y.1 j)
  by_cases gate : j<close (clock M)
  · cases late with
    | true => simp [plan,head,gate,proxy,value]
    | false =>
      by_cases last : j-k+1=M.length
      · have b := seen_early (early rfl) h (by rw [cutTime];omega)
        simp [plan,head,gate,proxy,value,apparatus,sample,last,b]
      simp [plan,head,gate,proxy,value,last]
  by_cases first : j=close (clock M)
  · cases late with
    | true =>
      have b := seen_late h (show C M<t by unfold C;omega)
      simp [plan,value,apparatus,sample,first,Nat.not_lt.mpr (close_time (clock M)),b]
    | false => simp [plan,value,first,Nat.not_lt.mpr (close_time (clock M))]
  by_cases last : j=close (clock M)+1
  · have c := seen_last h (show C M+1<t from last ▸ e)
    have a := close_time (clock M)
    simp [plan,value,apparatus,sample,last,show ¬close (clock M)+1<k by omega,c]
  simp [plan,head,gate,first,last,value]

theorem clean_plan (allow : ∀ i, admissible M (v i)) (cover : ∀ i, protects M f i (v i))
    (pay : ∀ i,k+count M (v i)+1≤R) : Works M R 0 (strategy M f v false) := by
  have pos : 1≤M.length := by
    let i : Addr k := fun _ => false
    have a := (cover i).trans ((domain_price M i (v i)).trans (tape_price M _))
    omega
  have target : ∀ i, sees (clock M) (proxy M false i) i := by
    intro i
    refine ⟨M.length-1,show M.length-1<M.length by omega,univ,?_,mem_univ _⟩
    simp [proxy,show M.length-1+1=M.length by omega]
  refine ⟨strategy_legit _ allow (by simpa using pay) (Nat.le_succ _),?_⟩
  exact transport Prod.fst (fun _ => rfl)
    (fun _ _ _ h => simulate (fun _ => cover) h) (plan_clean target)

def wait (D : Type) (k : ℕ) : Family D k := fun _ _ => none

theorem wait_legit (M : Sensorium D k) (f : ℕ) (pay : k+2≤R) {T : ℕ} (duration : T≤H M+1) :
    Legit M T R (strategy M f (wait D k) true) := by
  apply strategy_legit _ _ _ duration
  · simp [admissible,wait]
  intro i
  simp [count,charge,wait,pay]

theorem repair_plan (M : Sensorium D k) (f : ℕ) (pay : k+2≤R) (pos : 1≤L)
    (long : 3≤M.length) : Works M R L (strategy M f (wait D k) true) := by
  refine ⟨wait_legit _ _ pay (Nat.le_succ _),?_⟩
  exact transport Prod.fst (fun _ => rfl)
    (fun _ _ _ h => simulate (by simp) h)
    (plan_repair (clock M) (proxy M true) long pos)

theorem delayed_plan (M : Sensorium D k) (f : ℕ) (pay : k+2≤R) :
    AtTime M (H M+1) R 0 (strategy M f (wait D k) true) := by
  refine ⟨wait_legit _ _ pay le_rfl,?_⟩
  exact transport Prod.fst (fun _ => rfl)
    (fun _ _ _ h => simulate (by simp) h)
    (show Limited (stream (clock M) (proxy M true) true) (flatSupply 1) (H M+1) 0
      from wait_protected (clock M))

#print axioms transport
#print axioms simulate
#print axioms clean_plan
#print axioms wait_legit
#print axioms repair_plan
#print axioms delayed_plan
end Reveal.Acquire.Outage
