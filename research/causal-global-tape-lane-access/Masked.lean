import Address
namespace Probe
open TapeGap Weave
noncomputable section
variable {U R : Type} {m d : ℕ} {F : Word → Bool}

abbrev Mask (d : ℕ) := Finset (Fin d)

def touches (A : U) (v : Queue U d) (S : Mask d) := ∃ i∈S, v i=A

/-- Inspect the sampled relative slots before the ordinary head operation. -/
def checkStep (e : Core U m F) (f : R → Mask d) (r : R) : Rule (Store U d) := by
  classical
  exact fun v a => match v with
    | none => none
    | some z => if touches e.A z (f r) then none else some (rotateOne e.D z a)

def win (e : Core U m F) (f : R → Mask d) (T : ℕ) :=
  succeeds d T F (checkStep e f) (some (seed e)) (test e.out)

def active (S : Mask d) := if S=∅ then 0 else 1

def pulses (f : R → Mask d) : List R → ℕ
  | [] => 0
  | r::t => active (f r) + pulses f t

theorem pulse_sum (f : R → Mask d) (a : List R) :
    pulses f a=∑ i : Fin a.length, active (f (a.get i)) := by
  induction a with
  | nil => simp [pulses]
  | cons r t ih =>
    rw [pulses,ih]
    exact (Fin.sum_univ_succ (fun i : Fin (t.length+1) => active (f ((r::t).get i)))).symm

variable (e : Core U m F) (f : R → Mask d)

def checked (e : Core U m F) (f : R → Mask d) (z : Queue U d) (a : List R) (x : Word) :=
  ∀ i : Fin a.length, ¬ touches e.A (walk (rotateOne e.D) z (x.take i.val)) (f (a.get i))

theorem before_write (z : Queue U d) (r : R) (a : List R) (b : Letter) (x : Word) :
    checked e f z (r::a) (b::x) ↔
      ¬touches e.A z (f r) ∧ checked e f (rotateOne e.D z b) a x := by
  constructor
  · intro h
    exact ⟨h 0,fun i => h i.succ⟩
  · rintro ⟨p,q⟩ i
    exact Fin.cases (motive:=fun k => ¬touches e.A
      (walk (rotateOne e.D) z ((b::x).take k.val)) (f ((r::a).get k))) p (fun j => q j) i

theorem stays_off (a : List R) (x : Word) : trace (checkStep e f) none a x=none := by
  induction a generalizing x with
  | nil => rfl
  | cons r a ih => cases x with
    | nil => rfl
    | cons b x => exact ih x

theorem execution (z : Queue U d) (a : List R) (x : Word) (l : x.length=a.length) :
    trace (checkStep e f) (some z) a x=by
      classical exact if checked e f z a x then some (walk (rotateOne e.D) z x) else none := by
  classical
  induction a generalizing z x with
  | nil =>
    simp at l
    subst x
    simp [checked,trace,walk]
  | cons r a ih =>
    cases x with
    | nil => simp at l
    | cons b x =>
      rw [trace,before_write]
      by_cases p : touches e.A z (f r)
      · rw [show checkStep e f r (some z) b=none by simp [checkStep,p],stays_off]
        simp [p]
      · rw [show checkStep e f r (some z) b=some (rotateOne e.D z b) by simp [checkStep,p],
          ih _ _ (Nat.succ.inj l),walk]
        simp [p]

theorem all_hold (b : Letter) :
    rotateOne e.D (fun _ : Fin d => e.A) b=(fun _ => e.A) := by
  apply List.ofFn_injective
  rw [one,List.ofFn_const]
  cases d with
  | zero => rfl
  | succ k =>
    rw [List.replicate_succ,roll,e.stable]
    exact (List.replicate_succ' ..).symm

theorem all_tail (a : List R) (x : Word) (l : x.length=a.length) (yes : e.out e.A=true) :
    test e.out (trace (checkStep e f) (some (fun _ => e.A)) a x)=true ↔ pulses f a=0 := by
  induction a generalizing x with
  | nil =>
    simp at l;subst x
    change test e.out (some (fun _ : Fin d => e.A))=true ↔ (0:ℕ)=0
    rw [test_yes]
    simp [yes]
  | cons r a ih =>
    cases x with
    | nil => simp at l
    | cons b x =>
      rw [pulses,trace]
      by_cases p : f r=∅
      · have q : checkStep e f r (some (fun _ => e.A)) b=some (fun _ => e.A) := by
          simp [checkStep,touches,p,all_hold]
        rw [q,ih x (Nat.succ.inj l)]
        simp [active,p]
      · obtain ⟨i,lx⟩ := Finset.nonempty_iff_ne_empty.mpr p
        have q : touches e.A (fun _ => e.A) (f r) := ⟨i,lx,rfl⟩
        rw [show checkStep e f r (some (fun _ => e.A)) b=none by simp [checkStep,q],stays_off]
        simp [active,p,test]

theorem readout (a b : List R) (x y : Word) (l : x.length=a.length) (k : y.length=b.length)
    (on : e.out e.A=true) (all : pop (d:=d) e x=fun _ => e.A) :
    test e.out (trace (checkStep e f) (some (seed e)) (a++b) (x++y))=true ↔
      checked e f (seed e) a x ∧ pulses f b=0 := by
  rw [trace_cat _ _ _ _ _ _ l,execution e f _ _ _ l]
  split
  · rename_i h
    unfold pop at all
    rw [all,all_tail _ _ _ _ k on]
    simp [h]
  · rename_i h
    rw [stays_off]
    simp [test,h]

#print axioms pulse_sum
#print axioms before_write
#print axioms stays_off
#print axioms execution
#print axioms all_hold
#print axioms all_tail
#print axioms readout
end
end Probe
