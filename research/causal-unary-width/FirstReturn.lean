import Eventual
namespace OrbitU
open Rolling Bridge Rotor

variable {α σ : Type} {x : Nat → α} {t p i j d b : Nat}

def unary : Nat → Word
  | 0 => []
  | n+1 => 0::unary n

theorem unary_ok (n : Nat) : Legal 1 (unary n) ∧ (unary n).length=n := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih => exact ⟨⟨ih.1,Nat.zero_lt_one⟩,congrArg Nat.succ ih.2⟩

structure Trace (x : Nat → α) (f : Nat → σ) : Prop where
  sync : ∀ i j, f i=f j → f (i+1)=f (j+1)
  view : ∀ i j, f i=f j → x i=x j

theorem returnPeriod {f : Nat → σ} (h : Trace x f) (e : f i=f (i+d)) :
    Repeats x i d := by
  have aux : ∀ k, f (i+k)=f (i+k+d) := by
    intro k
    induction k with
    | zero => exact e
    | succ k ih =>
      rw [show i+(k+1)+d=i+k+d+1 by omega]
      exact h.sync _ _ ih
  intro n hn
  have m := aux (n-i)
  rw [show i+(n-i)=n by omega] at m
  exact (h.view _ _ m).symm

theorem trace_agree {f : Nat → σ} {out : σ → α}
    (sync : ∀ i j, f i=f j → f (i+1)=f (j+1))
    (fits : ∀ i, out (f i)=x i) : Trace x f := by
  refine ⟨sync,?_⟩
  intro i j e
  rw [←fits i,←fits j,e]

theorem path_trace {P : Device} {out : Nat → α}
    (ok : ∀ w, Legal 1 w → demand x w (out (path P w))) :
    Trace x (fun i => path P (unary i)) := by
  apply trace_agree (out:=out)
  · intro i j e
    rw [unary,unary,path,path,e]
  · intro i
    simpa only [demand,(unary_ok i).2] using ok (unary i) (unary_ok i).1

theorem ord_necessary (h : Canonical x t p) (ok : Ordinary 1 (demand x) b) :
    t+p≤2^b := by
  obtain ⟨P,out,z,w⟩ := ok
  apply Rolling.count (f:=fun i => path P (unary i))
  refine ⟨fun i _ => bounded_path z (unary_ok i).1,?_⟩
  intro i j hij hj e
  have u := path_trace w
  have g := returnPeriod u (i:=i) (d:=j-i) (by rwa [show i+(j-i)=j by omega])
  have := raw_span h g (by omega)
  omega

theorem necessity_finite (ok : Ordinary 1 (demand x) b) : ∃ t p, Canonical x t p := by
  obtain ⟨P,out,z,w⟩ := ok
  apply canonical_exists
  by_cases h : ∃ i j, i<j ∧ path P (unary i)=path P (unary j)
  · obtain ⟨i,j,a,e⟩ := h
    exact ⟨i,j-i,by omega,returnPeriod (path_trace w) (by rwa [show i+(j-i)=j by omega])⟩
  · exfalso
    apply Rolling.pigeon (q:=2^b) (f:=fun i => path P (unary i))
    exact ⟨fun i _ => bounded_path z (unary_ok i).1,fun i j a _ e => h ⟨i,j,a,e⟩⟩

def levels (E : Writer b) (i : Nat) := execute E (unary i)

theorem physical_trace {E : Writer b} {out : Reg b → α}
    (ok : ∀ w, Legal 1 w → demand x w (out (execute E w))) :
    Trace x (levels E) := by
  apply trace_agree (out:=out)
  · intro i j e
    unfold levels at *
    rw [unary,unary,execute,execute,e]
  · intro i
    simpa only [levels,demand,(unary_ok i).2] using ok (unary i) (unary_ok i).1

end OrbitU

#print axioms OrbitU.unary_ok
#print axioms OrbitU.returnPeriod
#print axioms OrbitU.trace_agree
#print axioms OrbitU.path_trace
#print axioms OrbitU.ord_necessary
#print axioms OrbitU.necessity_finite
#print axioms OrbitU.physical_trace
