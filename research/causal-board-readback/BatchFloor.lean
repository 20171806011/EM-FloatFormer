import ReadFloors
namespace Reveal.Acquire.Feedback
open Finset
open scoped Classical
variable {k m R Q : ℕ} {d : Machine k m}

/-- Every lamp, even a negative lamp on the newly written row, is constant
as c varies on at least one of the two b fibers. -/
theorem flat_pair (ok : Runs d R Q) (i : Addr k) (a : Lamp k) :
    ∃ b,d.view (i,b,false) (k+3) a=d.view (i,b,true) (k+3) a := by
  let b := !(payloadName a).1
  have preserve (c : Bool) :
      d.view (i,b,c) (k+3) a=bit (readyBoard (i,b,c)) a := by
    have diff : a≠d.emit (i,b,c) (k+2) := by
      intro e
      have no := end_command ok (i,b,c) (t:=k+2) le_rfl (by omega)
      rw [←e] at no
      have g := congrArg Prod.fst no
      simp [b] at g
    simp [Machine.view,ok.write _ (k+2) (by omega),before_c ok,bit,diff]
  exact ⟨b,(preserve false).trans (preserve true).symm⟩

theorem two_values {p : Bool → Bool} (ne : p false≠p true) (x : Bool) :
    ∃ y,p y=x := by
  by_cases a : p false=x
  · exact ⟨false,a⟩
  refine ⟨true,?_⟩
  cases e : p false <;> cases g : p true <;> cases x <;> simp_all

theorem cross (p q : Payload → Bool)
    (one : ∃ b,p (b,false)=p (b,true)) (two : ∃ b,q (b,false)=q (b,true)) :
    ¬Function.Injective (fun z => (p z,q z)) := by
  intro inject
  obtain ⟨b,e⟩ := one
  obtain ⟨a,h⟩ := two
  have vertical : q (b,false)≠q (b,true) := by
    intro g
    exact Bool.false_ne_true (congrArg Prod.snd
      (inject (a₁:=(b,false)) (a₂:=(b,true)) (Prod.ext e g)))
  have horizontal : p (a,false)≠p (a,true) := by
    intro g
    exact Bool.false_ne_true (congrArg Prod.snd
      (inject (a₁:=(a,false)) (a₂:=(a,true)) (Prod.ext g h)))
  obtain ⟨v,m⟩ := two_values (p:=fun c => q (b,c)) vertical (q (a,false))
  obtain ⟨u,n⟩ := two_values (p:=fun c => p (a,c)) horizontal (p (b,false))
  have E : p (b,v)=p (b,false) := by cases v; rfl; exact e.symm
  have H : q (a,u)=q (a,false) := by cases u; rfl; exact h.symm
  have eq : (b,v)=(a,u) := inject (Prod.ext (E.trans n.symm) (m.trans H.symm))
  have same : b=a := congrArg Prod.fst eq
  subst a
  exact vertical h

theorem batch_floor {d : Machine k 0} (ok : Runs d R Q) (batch : d.Batch)
    (x : World k) : 3≤d.price x (k+3) := by
  let s := d.state x (k+3)
  obtain ⟨n,T,cost,determines⟩ := batch (k+3) s
  have lower : 3≤n := by
    by_contra! low
    let coord := fun j : ℕ => if h : j<n then T ⟨j,h⟩ else pos k false false
    let f := fun j (z : Payload) => d.view (x.1,z) (k+3) (coord j)
    apply cross (f 0) (f 1) (flat_pair ok _ _) (flat_pair ok _ _)
    intro a b e
    apply leaf_separates (x:=(x.1,a)) (y:=(x.1,b)) ok
    have state (z : Payload) : d.state (x.1,z) (k+3)=s := zero_state _ _
    unfold Machine.leaf Machine.program
    rw [state,state]
    apply determines
    intro j
    have g : f j.val a=f j.val b := by
      rcases (show j.val=0 ∨ j.val=1 by omega) with h|h
      · rw [h];exact congrArg Prod.fst e
      rw [h];exact congrArg Prod.snd e
    simpa [f,coord,j.isLt] using g
  exact lower.trans (cost _).ge

def gateFee (k m : ℕ) := k-m
def payloadFee (k m R : ℕ) (fixed : Bool) :=
  2-m + if m=0 then 1+(if R=k+2 then 1 else 0)+(if fixed then 1 else 0) else 0

theorem access_floor (ok : Runs d R Q) (fixed : Bool) (mode : fixed=true → d.Batch) :
    k+2≤R ∧ gateFee k m+payloadFee k m R fixed≤Q := by
  have room := total_floor (deploy ok)
  refine ⟨room,?_⟩
  obtain ⟨i,addr⟩ := port_floor ok
  obtain ⟨z,final⟩ := final_floor ok i
  have cost := ok.probes (i,z)
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ] at cost
  have high := addr z
  unfold gateFee payloadFee
  by_cases h : m=0
  · subst m
    have c := third_floor ok (i,z)
    have b := fun g => second_floor ok g (i,z)
    cases fixed with
    | false => simp only [↓reduceIte,Bool.false_eq_true];split <;> grind
    | true =>
      have last := batch_floor ok (mode rfl) (i,z)
      simp only [↓reduceIte]
      split <;> grind
  rw [ite_eq_right h];omega

#print axioms flat_pair
#print axioms two_values
#print axioms cross
#print axioms batch_floor
#print axioms access_floor
end Reveal.Acquire.Feedback
