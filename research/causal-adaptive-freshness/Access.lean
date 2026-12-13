import Cells
noncomputable section
namespace Transcript

-- x is a resource description, not the secret. A legal operation at x can
-- realize test f on private points and pass resource descriptions to its two
-- children. The available operations are independent of question and sign.
abbrev Access (X Ω : Type) := X → (Ω → Bool) → (Bool → X) → Prop

variable {X Ω : Type}

def legal (L : Access X Ω) : {n : ℕ} → X → Plan Ω n → Prop
  | 0,_,.done => True
  | _+1,x,.act f k => ∀ q, ∃ y, L x (f q) y ∧
      ∀ a z,legal L (y a) (k q a z)

-- No public coins and no question sequence. Only previous emitted bits can
-- address the next operation. This is exact conditional bisection at depth t.
def extract (L : Access X Ω) (w : Ω → ℝ) : ℕ → X → Finset Ω → Prop
  | 0,_,_ => True
  | n+1,x,s => ∃ f y, L x f y ∧ bias w s f=0 ∧
      ∀ a,extract L w n (y a) (cut s f a)

variable (L : Access X Ω) (w : Ω → ℝ) {n : ℕ} (x : X) (s : Finset Ω)

theorem strip (P : Plan Ω n) (b : legal L x P) (v : balanced w s P) :
    extract L w n x s := by
  induction P generalizing x s with
  | done => simp [extract]
  | act f k ih =>
    rw [legal] at b
    rw [balanced] at v
    obtain ⟨y,g,h⟩ := b false
    rw [extract]
    exact ⟨f false,y,g,(v false).1,fun a =>
      ih false a false _ _ (h a false) ((v false).2 a false)⟩

theorem replay (e : extract L w n x s) :
    ∃ P : Plan Ω n, legal L x P ∧ balanced w s P := by
  induction n generalizing x s with
  | zero => exact ⟨.done,trivial,trivial⟩
  | succ n ih =>
    rw [extract] at e
    obtain ⟨f,y,g,h,t⟩ := e
    have a (b : Bool) := ih _ _ (t b)
    refine ⟨.act (fun _ => f) (fun _ b _ => Classical.choose (a b)),?_,?_⟩
    · rw [legal]
      exact fun _ => ⟨y,g,fun b _ => (Classical.choose_spec (a b)).1⟩
    rw [balanced]
    exact fun _ => ⟨h,fun b _ => (Classical.choose_spec (a b)).2⟩

theorem causal_iff (t : ℕ) :
    (∃ P : Plan Ω t, legal L x P ∧ holds w s P) ↔ extract L w t x s := by
  constructor
  · rintro ⟨P,b,v⟩
    exact strip L w x s P b ((fair_iff _ _ _).mp v)
  intro h
  obtain ⟨P,b,v⟩ := replay L w x s h
  exact ⟨P,b,(fair_iff _ _ _).mpr v⟩

end Transcript
end

#print axioms Transcript.strip
#print axioms Transcript.replay
#print axioms Transcript.causal_iff
