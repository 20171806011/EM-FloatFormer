import Word
import Audit
noncomputable section
namespace Transcript

-- At each decision, choose the question and whether to audit before X.
-- In the continuation X is recoverable from the public answer, orientation
-- and question. The other continuation index is the public sign.
inductive Watch : ℕ → Type
  | done : Watch 0
  | play {n : ℕ} (q take : Bool) (k : Bool → Bool → Watch n) : Watch (n+1)

def draw (p : ℝ) (f g : Bool → ℝ) :=
  blend p ((f true+f false)/2) ((g true+g false)/2)

theorem draw_floor {p a b : ℝ} (x : 0 ≤ p) (y : p ≤ 1) {f g : Bool → ℝ}
    (u : ∀ z, a ≤ f z) (v : ∀ z, b ≤ g z) : blend p a b ≤ draw p f g := by
  unfold draw blend
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [u true,u false]) x)
    (mul_le_mul_of_nonneg_left (by linarith [v true,v false]) (sub_nonneg.mpr y))

-- Fixed orientation: expected signed hit-minus-miss of one compulsory audit.
def single (h o : World) : {n : ℕ} → Word n → Watch n → ℝ
  | 0,.nil,.done => 0
  | n+1,.step p L R,.play q take k =>
    if take=true ∨ n=0 then delta h o q*(2*p-1)
    else draw p (fun z => single h o L (k true z)) (fun z => single h o R (k false z))

-- Alternating orientation: sum of expected signed hit-minus-miss.
def cumulative (h o : World) : {n : ℕ} → World → Word n → Watch n → ℝ
  | 0,_,.nil,.done => 0
  | _+1,j,.step p L R,.play q _ k =>
    dir (h q)*dir (moveAt o j q)*(2*p-1)+
      draw p (fun z => cumulative h o (toggle j q) L (k true z))
             (fun z => cumulative h o (toggle j q) R (k false z))

variable {n : ℕ} (h o : World) (W : Word n)

theorem single_floor (e : fairFlow W) (A : Watch n) :
    terminal h o true * drift W ≤ single h o W A := by
  induction W with
  | nil => cases A; simp [single,drift]
  | @step t p L R il ir =>
    cases A with
    | play q take k =>
      rw [single,drift]
      split
      · apply mul_le_mul_of_nonneg_right _ e.2.2.1
        cases q
        · exact min_le_left _ _
        exact min_le_right _ _
      next g =>
        have t0 : t ≠ 0 := fun b => g (Or.inr b)
        have u := flow_total e (terminal h o true)
        rw [ite_eq_right t0] at u
        rw [← u]
        exact draw_floor e.1 e.2.1
          (fun z => il e.2.2.2.1 (k true z))
          (fun z => ir e.2.2.2.2.1 (k false z))

theorem cumulative_floor (e : fairFlow W) (j : World) (A : Watch n) :
    (terminal h o (parity j n) - board h o j)*drift W ≤ cumulative h o j W A := by
  induction W generalizing j with
  | nil => cases A; simp [cumulative,drift]
  | @step t p L R il ir =>
    cases A with
    | play q take k =>
      let c := terminal h o (parity (toggle j q) t) - board h o (toggle j q)
      have u := flow_total e c
      have a := draw_floor e.1 e.2.1
        (fun z => il e.2.2.2.1 (toggle j q) (k true z))
        (fun z => ir e.2.2.2.2.1 (toggle j q) (k false z))
      rw [cumulative,drift,← parity_step j q]
      rw [u] at a
      have d : c=terminal h o (parity (toggle j q) t) -
          (board h o j+dir (h q)*dir (moveAt o j q)) := by unfold c; rw [board_step]
      by_cases g : t=0
      · have m : c ≤ 0 := by
          unfold c
          rw [g]
          exact sub_nonpos.mpr (terminal_floor _ _ _)
        rw [ite_eq_left g] at a
        rw [d] at m
        linarith only [a,mul_nonpos_of_nonpos_of_nonneg m e.2.2.1]
      rw [ite_eq_right g,d] at a
      linarith only [a]

theorem common_word (n m : ℕ) :
    ∃ V : Word n, width V ≤ m+1 ∧ fairFlow V ∧
      ∀ (h : World) (A B : World → Watch n),
      -2*best n m ≤ four (fun o => single h o V (A o)) ∧
      -2*best n m ≤ four (fun o => cumulative h o initial V (B o)) := by
  obtain ⟨V,a,b,c⟩ := word_exists n m
  refine ⟨V,a,b,?_⟩
  intro h A B
  have s := four_mono (fun o => single_floor h o V b (A o))
  have w := four_mono (fun o => cumulative_floor h o V b initial (B o))
  have t (u : Bool) := congrArg (fun x : ℝ => x*best n m) (four_floor h u)
  simp only [four,c,board_start,sub_zero] at s w
  simp only [Fintype.sum_bool] at t
  unfold four
  constructor
  · linarith only [s,t true]
  linarith only [w,t (parity initial n)]

end Transcript
end

#print axioms Transcript.draw_floor
#print axioms Transcript.single_floor
#print axioms Transcript.cumulative_floor
#print axioms Transcript.common_word
