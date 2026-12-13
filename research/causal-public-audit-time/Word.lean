import Split
noncomputable section
namespace Transcript

-- Distribution on private sign words. At a branch, p is the mass of X=+.
inductive Word : ℕ → Type
  | nil : Word 0
  | step {n : ℕ} (p : ℝ) (L R : Word n) : Word (n+1)

def drift : {n : ℕ} → Word n → ℝ
  | 0,.nil => 0
  | _+1,.step p _ _ => 2*p-1

def width : {n : ℕ} → Word n → ℕ
  | 0,.nil => 1
  | _+1,.step p L R => if p=1 then width L else width L+width R

def fairFlow : {n : ℕ} → Word n → Prop
  | 0,.nil => True
  | n+1,.step p L R =>
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ 2*p-1 ∧ fairFlow L ∧ fairFlow R ∧
      (0<n → blend p (drift L) (drift R)=2*p-1)

def pureWord : (n : ℕ) → Word n
  | 0 => .nil
  | n+1 => .step 1 (pureWord n) (pureWord n)

theorem pure_props (n : ℕ) :
    width (pureWord n)=1 ∧ fairFlow (pureWord n) ∧ drift (pureWord n)=best n 0 := by
  induction n with
  | zero => simp [pureWord,width,fairFlow,drift,best]
  | succ n ih =>
    rw [pureWord,width,fairFlow,drift,best,ih.1,ih.2.2]
    cases n <;> norm_num [ih.2.1,best,blend]

theorem flow_pos {n : ℕ} {W : Word n} (g : fairFlow W) : 0 ≤ drift W := by
  cases W with
  | nil => simp [drift]
  | step p L R => exact g.2.2.1

theorem width_step {n : ℕ} (p : ℝ) (L R : Word n) :
    width (.step p L R) ≤ width L+width R := by
  rw [width]
  split <;> omega

theorem word_exists (n m : ℕ) :
    ∃ W : Word n, width W ≤ m+1 ∧ fairFlow W ∧ drift W=best n m := by
  induction n generalizing m with
  | zero => exact ⟨.nil,by simp [width],by simp [fairFlow],by simp [drift,best]⟩
  | succ n ih =>
    cases m with
    | zero =>
      obtain ⟨a,b⟩ := pure_props (n+1)
      exact ⟨pureWord (n+1),a.le,b⟩
    | succ m =>
      obtain ⟨i,j,e,u,b⟩ := best_sorted n m
      obtain ⟨L,la,lb,lc⟩ := ih i
      obtain ⟨R,ra,rb,rc⟩ := ih j
      let p := sel (best n i) (best n j)
      have t := sel_range u (best_range n i) (best_range n j)
      obtain ⟨x,y⟩ := sel_eq u
      have a : 2*p-1=best (n+1) (m+1) := x.trans b.symm
      refine ⟨.step p L R,(width_step _ _ _).trans (by omega),?_,a⟩
      rw [fairFlow]
      refine ⟨t.1,t.2,by rw [a]; exact (best_range _ _).1,lb,rb,fun _ => ?_⟩
      rw [lc,rc,a,b]
      exact y

theorem flow_total {n : ℕ} {p : ℝ} {L R : Word n}
    (f : fairFlow (.step p L R)) (c : ℝ) :
    blend p (c*drift L) (c*drift R)=(if n=0 then 0 else c*(2*p-1)) := by
  by_cases h : n=0
  · subst n; cases L; cases R; simp [blend,drift]
  rw [ite_eq_right h]
  have t := f.2.2.2.2.2 (by omega)
  unfold blend at t ⊢
  linarith only [congrArg (fun z : ℝ => c*z) t]

end Transcript
end

#print axioms Transcript.pure_props
#print axioms Transcript.flow_pos
#print axioms Transcript.width_step
#print axioms Transcript.word_exists
#print axioms Transcript.flow_total
