import LampTags
namespace Reveal.Acquire.Feedback
open Finset
open scoped Classical
variable {k m R Q t : ℕ} {d : Machine k m} {x y : World k}

theorem correct_port (ok : Runs d R Q) (i : Addr k) :
    d.action (quiet i) k=some {i} := by
  have g := deploy ok
  obtain ⟨j,h,G,e,hit⟩ := early_read g i
  have shape := route_legal g _ j h G e
  change G.card=1 at shape
  obtain ⟨a,rfl⟩ := card_eq_one.mp shape
  obtain rfl := mem_singleton.mp hit
  have z : j=0 := by change j<1 at h;omega
  subst j
  exact e

theorem port_floor (ok : Runs d R Q) :
    ∃ i : Addr k, ∀ z : Payload, k-m≤d.price (i,z) k := by
  let s := fun i => d.state (quiet i) k
  let v := fun i => d.view (quiet i) k
  have sep : Function.Injective (fun i => (d.code k (s i)).out (v i)) := by
    intro i j e
    have g : d.action (quiet i) k=d.action (quiet j) k := congrArg Micro.test e
    simpa [correct_port ok] using g
  obtain ⟨i,h⟩ := Tree.some_expensive (bits_size k) (bits_size m) (d.code k) s v sep
  refine ⟨i,?_⟩
  intro z
  obtain ⟨a,b⟩ := same_at_gate (x:=(i,z)) (y:=quiet i) ok rfl
  unfold Machine.price Machine.view Machine.program
  rw [a,b]
  exact h

theorem last_none (ok : Runs d R Q) (x : World k) : d.action x (k+3)=none := by
  cases e : d.action x (k+3) with
  | none => rfl
  | some G =>
    have h := ok.valid x (k+3) (by omega)
    rw [e] at h
    simp [permit,apparatus,allowed,close,clash] at h

theorem leaf_separates (ok : Runs d R Q) (e : d.leaf x (k+3)=d.leaf y (k+3)) :
    x.2=y.2 := by
  have hear (z : World k) : d.heard z (k+3)=false := by
    rw [Machine.heard,result,last_none ok];rfl
  rw [←end_command ok x (t:=k+3) (by omega) (by omega),
      ←end_command ok y (t:=k+3) (by omega) (by omega)]
  simp only [Machine.emit,hear,e]

theorem final_floor (ok : Runs d R Q) (i : Addr k) :
    ∃ z : Payload, 2-m≤d.price (i,z) (k+3) := by
  let s := fun z => d.state (i,z) (k+3)
  let v := fun z => d.view (i,z) (k+3)
  have sep : Function.Injective (fun z => (d.code (k+3) (s z)).out (v z)) := by
    intro a b e
    exact leaf_separates (x:=(i,a)) (y:=(i,b)) ok e
  exact Tree.some_expensive (by decide : Fintype.card Payload=2^2)
    (bits_size m) (d.code (k+3)) s v sep

theorem zero_state (x y : Bits 0) : x=y := by
  funext i
  exact Fin.elim0 i

theorem root_leaf {d : Machine k 0} (x : World k)
    (free : d.price x t=0) (z : World k) : d.leaf x t=d.leaf z t := by
  have same : d.program z t=d.program x t :=
    congrArg (d.code t) (zero_state _ _)
  unfold Machine.leaf
  rw [same]
  exact Tree.no_answer free _

theorem no_global (ok : Runs d R Q) (cheap : R=k+2) (i : Addr k) :
    d.action (quiet i) (k+1)=none := by
  have h := reads_of_quiet (deploy ok) i
  have a := any_gate (early_read (deploy ok) i)
  change k+gates _ _+charge (d.action (quiet i) (k+1))+1≤R at h
  cases e : d.action (quiet i) (k+1) with
  | none => rfl
  | some G =>
    rw [e] at h
    simp [charge] at h
    omega

theorem second_floor {d : Machine k 0} (ok : Runs d R Q) (cheap : R=k+2) (x : World k) :
    1≤d.price x (k+1) := by
  by_contra! h
  let z := quiet x.1
  let w : World k := (x.1,true,false)
  have same : d.leaf z (k+1)=d.leaf w (k+1) :=
    (root_leaf x (by omega) z).symm.trans (root_leaf x (by omega) w)
  have idle : d.action z (k+1)=none := no_global ok cheap x.1
  have eq : d.action w (k+1)=none := (congrArg Micro.test same).symm.trans idle
  have emit : d.emit z (k+1)=d.emit w (k+1) := by
    unfold Machine.emit Machine.heard
    rw [result,result,idle,eq,same];rfl
  have a := (middle_command ok z).symm.trans
    ((congrArg firstName emit).trans (middle_command ok w))
  exact Bool.false_ne_true a

theorem third_floor {d : Machine k 0} (ok : Runs d R Q) (x : World k) :
    1≤d.price x (k+2) := by
  by_contra! h
  let z := quiet x.1
  let w : World k := (x.1,true,false)
  have same : d.leaf z (k+2)=d.leaf w (k+2) :=
    (root_leaf x (by omega) z).symm.trans (root_leaf x (by omega) w)
  have action : d.action z (k+2)=d.action w (k+2) := congrArg Micro.test same
  have emit : d.emit z (k+2)=d.emit w (k+2) := by
    unfold Machine.emit Machine.heard
    rw [result,result,action,same]
    cases d.action w (k+2) with
    | none => rfl
    | some G => simp [value,apparatus,sample,clash,close,z,w,quiet]
  have a := (end_command ok z (t:=k+2) le_rfl (by omega)).symm.trans
    ((congrArg payloadName emit).trans (end_command ok w le_rfl (by omega)))
  exact Bool.false_ne_true (congrArg Prod.fst a)

#print axioms correct_port
#print axioms port_floor
#print axioms last_none
#print axioms leaf_separates
#print axioms final_floor
#print axioms zero_state
#print axioms root_leaf
#print axioms no_global
#print axioms second_floor
#print axioms third_floor
end Reveal.Acquire.Feedback
