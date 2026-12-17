import UnaryCost
namespace OrbitU
open Rolling Bridge Rotor

variable {t p : Nat}

/-- t transient zeros, then 0^(p-1)1 repeated. -/
def blink (t p n : Nat) : Bool := decide (t≤n ∧ (n+1-t)%p=0)

theorem blink_runs (t p : Nat) : Repeats (blink t p) t p := by
  intro n hn
  unfold blink
  have v : t≤n+p := by omega
  simp only [show n+p+1-t=n+1-t+p by omega,Nat.add_mod_right,hn,v]

theorem blink_last (t : Nat) (a : 0<p) : blink t p (t+p-1)=true := by
  unfold blink
  rw [decide_eq_true_iff,show t+p-1+1-t=p by omega,Nat.mod_self]
  exact ⟨by omega,rfl⟩

theorem blink_minimal (t : Nat) (a : 0<p) : Canonical (blink t p) t p := by
  refine ⟨a,blink_runs _ _,?_,?_⟩
  · intro i d u g
    by_cases h : t≤i
    · exact h
    have wait := g (t-1) (by omega)
    have e := g (t+p-1) (by omega)
    have dark : blink t p (t-1)=false := by simp [blink,show ¬t≤t-1 by omega]
    rw [blink_last t a,show t+p-1+d=t-1+d+p by omega,blink_runs _ _ _ (by omega),
      wait,dark] at e
    cases e
  · intro d u g
    by_cases h : p≤d
    · exact h
    have e := g (t+p-1) (by omega)
    rw [blink_last t a,blink,decide_eq_true_iff,show t+p-1+d+1-t=d+p by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at e
    omega

theorem witnessed (t : Nat) (a : 0<p) :
    Best (Ordinary 1 (demand (blink t p))) (bits (t+p)) ∧
    Best (OneWrite 1 (demand (blink t p))) (bits (t+torsion p)) :=
  exact_widths (blink_minimal t a)

theorem repeated_output_example : blink 0 3 0=blink 0 3 1 ∧
    Best (Ordinary 1 (demand (blink 0 3))) 2 ∧
    Best (OneWrite 1 (demand (blink 0 3))) 3 :=
  ⟨rfl,witnessed 0 (by decide : 0<3)⟩

end OrbitU

#print axioms OrbitU.blink_runs
#print axioms OrbitU.blink_last
#print axioms OrbitU.blink_minimal
#print axioms OrbitU.witnessed
#print axioms OrbitU.repeated_output_example
