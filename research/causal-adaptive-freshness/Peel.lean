import Tree
noncomputable section
namespace Transcript
variable {Ω : Type} {n : ℕ} (w : Ω → ℝ) (s : Finset Ω)
  (f : Bool → Ω → Bool) (k : Bool → Bool → Bool → Plan Ω n)

def chooseAt (a z : Bool) (x y : Ask n) (b c : Bool) :=
  if (b=a ∧ c=z) then x else y

theorem switch_only (h : World) (q a z : Bool) (A B : Ask n) :
    edge w h s (.act f k) (.play q (chooseAt a z A B)) -
      edge w h s (.act f k) (.play q (fun _ _ => B)) =
    (edge w h (cut s (f q) a) (k q a z) A -
      edge w h (cut s (f q) a) (k q a z) B)/2 := by
  cases a <;> cases z <;> simp [edge,chooseAt] <;> ring

theorem child_flat (b : flat w s (.act f k)) (q a z : Bool) :
    flat w (cut s (f q) a) (k q a z) := by
  intro h A B
  have t := switch_only w s f k h q a z A B
  rw [b h _ (.play q (fun _ _ => B)),sub_self] at t
  linarith

theorem no_tail (q : Bool)
    (b : ∀ a z, balanced w (cut s (f q) a) (k q a z)) (h : World) :
    edge w h s (.act f k) (.play q (fun _ _ => fixed n)) =
      dir (h q)*bias w s (f q) := by
  have t (a z : Bool) : edge w h (cut s (f q) a) (k q a z) (fixed n)=0 :=
    balanced_edge _ _ _ (b a z) _ _
  simp [edge,t]

theorem peel (P : Plan Ω n) (b : flat w s P) : balanced w s P := by
  induction P generalizing s with
  | done => simp [balanced]
  | @act m g l ih =>
    have c (q a z : Bool) : balanced w (cut s (g q) a) (l q a z) :=
      ih q a z _ (child_flat w s g l b q a z)
    have compare (h : World) : dir (h false)*bias w s (g false) =
        dir (h true)*bias w s (g true) := by
      rw [← no_tail w s g l false (c false),← no_tail w s g l true (c true)]
      exact b _ _ _
    have plus := compare (fun _ => true)
    have minus := compare (fun q => q)
    simp [dir] at plus minus
    rw [balanced]
    intro q
    exact ⟨by cases q <;> linarith,c q⟩

theorem fair_iff (P : Plan Ω n) : holds w s P ↔ balanced w s P := by
  constructor
  · intro b
    apply peel
    intro h A B
    rw [zero_edge w s P b h A,zero_edge w s P b h B]
  intro b h A
  exact (balanced_edge w s P b h A).ge

end Transcript
end

#print axioms Transcript.switch_only
#print axioms Transcript.child_flat
#print axioms Transcript.no_tail
#print axioms Transcript.peel
#print axioms Transcript.fair_iff
