import Tree
noncomputable section
namespace Transcript

-- A whole question word is selected independently of every action and sign.
inductive Script : ℕ → Type
  | nil : Script 0
  | cons {n : ℕ} (q : Bool) (tail : Script n) : Script (n+1)

def asAsk : {n : ℕ} → Script n → Ask n
  | 0,.nil => .done
  | _+1,.cons q tail => .play q (fun _ _ => asAsk tail)

def constantWord (q : Bool) : (n : ℕ) → Script n
  | 0 => .nil
  | n+1 => .cons q (constantWord q n)

def coeff (h : World) : {n : ℕ} → Script n → ℝ
  | 0,.nil => 0
  | _+1,.cons q tail => dir (h q)+coeff h tail

variable {Ω : Type} {n : ℕ} (w : Ω → ℝ) (s : Finset Ω)
def preHolds (P : Plan Ω n) := ∀ (h : World) (C : Script n), 0 ≤ edge w h s P (asAsk C)

theorem pre_zero (P : Plan Ω n) (b : preHolds w s P) (h : World) (C : Script n) :
    edge w h s P (asAsk C)=0 := by
  have t := b (fun q => !(h q)) C
  rw [antipode] at t
  linarith [b h C]

theorem same_suffix (P : Plan Ω n) (q : Bool) (h g : World) (e : h q=g q) :
    edge w h s P (asAsk (constantWord q n)) =
      edge w g s P (asAsk (constantWord q n)) := by
  induction P generalizing s with
  | done => simp [constantWord,asAsk,edge]
  | act f k ih =>
    simp only [constantWord,asAsk,edge,e,Fintype.sum_bool,ih]

theorem first_fair (f : Bool → Ω → Bool) (k : Bool → Bool → Bool → Plan Ω n)
    (b : preHolds w s (.act f k)) (q : Bool) : bias w s (f q)=0 := by
  let h : World := fun i => decide (i=q)
  let g : World := fun _ => false
  have same : h (!q)=g (!q) := by cases q <;> simp [h,g]
  have t (a z : Bool) := same_suffix w (cut s (f q) a) (k q a z) (!q) h g same
  have x := pre_zero w s _ b h (.cons q (constantWord (!q) n))
  have y := pre_zero w s _ b g (.cons q (constantWord (!q) n))
  have u : dir (h q)=1 := by simp [dir,h]
  have v : dir (g q)= -1 := by simp [dir,g]
  simp only [asAsk,edge,Fintype.sum_bool,u,v,t] at x y
  linarith

def reuse (f : Ω → Bool) : (n : ℕ) → Plan Ω n
  | 0 => .done
  | n+1 => .act (fun _ => f) (fun _ _ _ => reuse f n)

theorem split_bias (f : Ω → Bool) :
    bias w (cut s f true) f + bias w (cut s f false) f = bias w s f := by
  have sub (a b : Bool) : cut (cut s f a) f b = if a=b then cut s f a else ∅ := by
    ext i
    cases a <;> cases b <;> cases e : f i <;> simp [cut,e]
  simp [bias,sub,mass,sub_eq_add_neg]

theorem reuse_edge (f : Ω → Bool) (h : World) (C : Script n) :
    edge w h s (reuse f n) (asAsk C) = coeff h C * bias w s f := by
  induction C generalizing s with
  | nil => simp [reuse,asAsk,edge,coeff]
  | cons q tail ih =>
    have v : bias w (cut s f true) f = bias w s f-bias w (cut s f false) f :=
      eq_sub_of_add_eq (split_bias w s f)
    simp only [reuse,asAsk,edge,Fintype.sum_bool,ih,coeff,v]
    ring

theorem pre_iff (t : ℕ) :
    (∃ P : Plan Ω (t+1), preHolds w s P) ↔ (∃ f : Ω → Bool, bias w s f=0) := by
  constructor
  · rintro ⟨P,b⟩
    cases P with
    | act f k => exact ⟨f false,first_fair w s f k b false⟩
  rintro ⟨f,b⟩
  refine ⟨reuse f (t+1),?_⟩
  intro h C
  rw [reuse_edge,b,mul_zero]

end Transcript
end

#print axioms Transcript.pre_zero
#print axioms Transcript.same_suffix
#print axioms Transcript.first_fair
#print axioms Transcript.split_bias
#print axioms Transcript.reuse_edge
#print axioms Transcript.pre_iff
