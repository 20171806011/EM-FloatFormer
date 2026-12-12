import Necessity
import Mathlib.Tactic.IntervalCases
noncomputable section
namespace Reference

structure Machine (M P : Type) where
  root : M
  next : M → Letter → M
  readout : M → Bool → P
  answer : P → Bool → Bool

variable {M P : Type} (C : Machine M P)

def runFrom (i : M) : Word → M
  | [] => i
  | o::a => C.next (runFrom i a) o

def tag := runFrom C C.root
def table (i : M) : Table := fun r => C.answer (C.readout i r)
def Works (w ε : ℝ) := ∀ a : Word, regret w (state a) (table C (tag C a)) ≤ ε

theorem continue_tag {a b : Word} (h : tag C a = tag C b) (v : Word) :
    tag C (v++a) = tag C (v++b) := by
  induction v with
  | nil => exact h
  | cons o v ih => exact congrArg (fun i => C.next i o) ih

theorem suffix_force {w ε : ℝ} (ok : Works C w ε) {r j : Bool} {a b v : Word}
    (h : tag C a = tag C b) (u : readAt w (drive (state a) v) r + 8*ε < threshold j)
    (l : threshold j + 8*ε < readAt w (drive (state b) v) r) (e : 0 ≤ ε) : False := by
  have id (z : Word) : state (v++z) = drive (state z) v := drive_cons _ _ _
  rw [← id a] at u
  rw [← id b] at l
  have x := force (ok (v++a)) (r:=r) (j:=j)
    (by linarith [neg_le_abs (readAt w (state (v++a)) r-threshold j)])
  have y := force (ok (v++b)) (r:=r) (j:=j)
    (by linarith [le_abs_self (readAt w (state (v++b)) r-threshold j)])
  rw [continue_tag C h v,answer,act,decide_eq_false (by linarith)] at x
  rw [answer,act,decide_eq_true (by linarith)] at y
  exact Bool.false_ne_true (x.symm.trans y)

def bucket (x : ℝ) : Fin 3 :=
  if x < 1/3 then 0 else if x < 2/3 then 1 else 2

def decode (k : Fin 3) (j : Bool) := if j then decide (k=2) else decide (k≠0)

theorem bucket_id (x : ℝ) (j : Bool) : decode (bucket x) j = act x j := by
  unfold bucket
  split
  next a =>
    have v : ¬(2:ℝ)/3 ≤ x := by linarith
    cases j <;> simp [decode,act,threshold,v]
    exact (by simpa only [one_div] using a)
  next a =>
    split
    next b =>
      cases j <;> simp [decode,act,threshold,not_le.mpr b]
      simpa only [one_div] using le_of_not_gt a
    next b =>
      cases j <;> simp [decode,act,threshold,le_of_not_gt b]
      simpa only [one_div] using le_of_not_gt a

def store (w : ℝ) (x : XY) := fun r => bucket (readAt w x r)

theorem static_nine (w : ℝ) (z : XY) :
    regret w z (fun r => decode (store w z r))=0 := by
  have a : (fun r => decode (store w z r))=answer w z :=
    funext fun _ => funext fun _ => bucket_id _ _
  rw [a,regret,best,sub_self]

def trial (i : Fin 3) : Word :=
  if i=0 then [(false,false)] else if i=1 then [] else [(true,true)]

theorem trial_value (w : ℝ) (i : Fin 3) : readAt w (state (trial i)) false = (i.val+1)/4 := by
  obtain ⟨n,h⟩ := i
  interval_cases n <;> norm_num [trial,state,drive,start,step,bit,readAt,linear,coord,orient] <;> ring

theorem post_required [Fintype P] {w ε : ℝ} (ok : Works C w ε) (small : ε < 1/96) :
    3 ≤ Fintype.card P := by
  let f := fun i : Fin 3 => C.readout (tag C (trial i)) false
  have q (i : Fin 3) (j : Bool) : C.answer (f i) j = decode i j := by
    have g : 8*ε < |readAt w (state (trial i)) false-threshold j| := by
      rw [trial_value]
      obtain ⟨n,h⟩ := i
      interval_cases n <;> cases j <;> norm_num [threshold] <;> linarith
    have a := force (ok (trial i)) g
    rw [answer,trial_value,← bucket_id] at a
    have b : bucket ((i.val+1)/4)=i := by
      obtain ⟨n,h⟩ := i
      interval_cases n <;> norm_num [bucket]
    rw [b] at a
    exact a
  have z : Function.Injective f := by
    intro i j e
    have t := q i true
    have u := q i false
    rw [e,q] at t u
    have h : ∀ a b : Fin 3, decode b true = decode a true →
        decode b false = decode a false → a=b := by decide
    exact h i j t u
  simpa using Fintype.card_le_of_injective _ z

end Reference

#print axioms Reference.continue_tag
#print axioms Reference.suffix_force
#print axioms Reference.bucket_id
#print axioms Reference.static_nine
#print axioms Reference.trial_value
#print axioms Reference.post_required
