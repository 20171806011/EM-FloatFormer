import Trie
namespace Weave
open TapeGap
noncomputable section
variable {U : Type} {d m n T : ℕ} {F : Word → Bool}

/-- One checkpoint: reject a flagged path, otherwise continue a stationary computation. -/
structure Core (U : Type) (m : ℕ) (F : Word → Bool) where
  D : Rule U
  A : U
  s : U
  out : U → Bool
  stable : ∀ a, D A a=A
  spec : ∀ x y : Word, x.length=m →
    (F (x++y)=true ↔ walk D s x≠A ∧ out (walk D s (x++y))=true)

variable (e : Core U m F)

def seed (e : Core U m F) : Queue U d := fun _ => e.s
def pop (e : Core U m F) (x : Word) : Queue U d := walk (rotateOne e.D) (seed e) x

def filterIn (e : Core U m F) (x : Word) : Store U d := by
  classical
  exact if awake e.A (pop (d:=d) e x) then none else some (pop e x)

def cold (e : Core U m F) : Rule (Store U d) := alarm e.D e.A false

theorem profile (xs : Rows d) (i : Fin d) :
    pop e (serial xs) i=walk e.D e.s (col xs i) := by rw [pop,rotor];rfl

theorem reject (xs ys : Rows d) (l : xs.length=m)
    (yes : awake e.A (pop (d:=d) e (serial xs))) :
    goal F (xs++ys)=false := by
  obtain ⟨i,p⟩ := yes
  rw [profile] at p
  rw [Bool.eq_false_iff,ne_eq,goal_yes]
  intro all
  have q := all i
  rw [col_cat,e.spec _ _ (by rw [col_len,l])] at q
  exact q.1 p

theorem keep (xs ys : Rows d) (l : xs.length=m)
    (no : ¬ awake e.A (pop (d:=d) e (serial xs))) :
    test e.out (some (pop (d:=d) e (serial (xs++ys))))=goal F (xs++ys) := by
  rw [Bool.eq_iff_iff,test_yes,goal_yes]
  apply forall_congr'
  intro i
  rw [profile,col_cat,e.spec _ _ (by rw [col_len,l])]
  have ne : walk e.D e.s (col xs i) ≠ e.A := fun p => no ⟨i,(profile e xs i).trans p⟩
  simp [ne]

theorem at_checkpoint (xs ys : Rows d) (l : xs.length=m) :
    test e.out (walk (cold e) (filterIn (d:=d) e (serial xs)) (serial ys))=goal F (xs++ys) := by
  classical
  unfold filterIn
  split
  · rename_i yes
    rw [reject e _ _ l yes,hold (D:=cold e) (a:=none) (fun _ => rfl)];rfl
  · rename_i no
    rw [cold,stable,←keep e _ ys l no,serial_cat,pop,pop,walk_join]

def built (e : Core U m F) (d : ℕ) : Rule (Install (m*d) (Store U d)) :=
  push (filterIn e) (cold e)

theorem deterministic (pos : 0<d) (mp : 0<m) (len : m≤T) :
    Solves d T F (fun x => report (test e.out)
      (walk (built e d) (initial (Nat.mul_pos mp pos)) x)) := by
  intro v l
  obtain ⟨xs,ys,p,rfl⟩ := factor (by omega : m≤v.length)
  dsimp only
  rw [serial_cat,built,compiled _ _ _ _ (by rw [serial_len,p])]
  exact at_checkpoint e _ _ p

#print axioms profile
#print axioms reject
#print axioms keep
#print axioms at_checkpoint
#print axioms deterministic
end
end Weave
