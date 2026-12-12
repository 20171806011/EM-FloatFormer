import Pivot
noncomputable section
namespace Transcript

variable {Ω : Type} {s g : Finset Ω} {t : ℕ}

def realizes (s : Finset Ω) (t : ℕ) (c : ℝ) : Prop :=
  (∃ P : World → Plan Ω t, ∀ h o,
    risk ones (adverse h) flexible s (P o) ≤ -terminal h o true*c) ∧
  (∃ Q : World → World → Plan Ω t, ∀ h o p A,
    (terminal h o (parity p t)-board h o p)*c ≤ edge ones h s (Q o p) A)

theorem blank (s : Finset Ω) : realizes s 0 0 := by
  constructor
  · exact ⟨fun _ => .done,fun h o => by simp [risk]⟩
  exact ⟨fun _ _ => .done,fun h o p A => by cases A; simp [edge]⟩

theorem pay_next {x y c : ℝ} (h o p : World) (q : Bool)
    (r : 0 ≤ c) (s : x+y=if t=0 then 0 else c) :
    (terminal h o (parity p (t+1))-board h o p)*c ≤
      dir (h q)*(dir (moveAt o p q)*c) +
      ((terminal h o (parity (toggle p q) t)-board h o (toggle p q))*x+
       (terminal h o (parity (toggle p q) t)-board h o (toggle p q))*y) := by
  rw [← mul_add,← parity_step,s]
  by_cases e : t=0
  · rw [ite_eq_left e,mul_zero,add_zero,e]
    have u := mul_le_mul_of_nonneg_right (terminal_floor h o (toggle p q)) r
    rw [board_step] at u
    linarith only [u]
  rw [ite_eq_right e,board_step]
  exact le_of_eq (by ring)

theorem weld [DecidableEq Ω] (l : g ⊆ s) {x y : ℝ}
    (r : 0 ≤ spread s g) (b : x+y=if t=0 then 0 else spread s g)
    (u : realizes g t x) (v : realizes (s\g) t y) :
    realizes s (t+1) (spread s g) := by
  obtain ⟨⟨L,a⟩,⟨D,c⟩⟩ := u
  obtain ⟨⟨R,f⟩,⟨E,e⟩⟩ := v
  constructor
  · refine ⟨fun o => pivot g o (fun _ => L o) (fun _ => R o),?_⟩
    intro h o
    have z : 0<t → risk ones (adverse h) flexible g (L o)+
        risk ones (adverse h) flexible (s\g) (R o) ≤ -terminal h o true*spread s g := by
      intro w
      have k := add_le_add (a h o) (f h o)
      rw [← mul_add,b,ite_eq_right w.ne'] at k
      exact k
    simp only [pivot,risk,bit_bias l,immediate_cap h o r]
    let F (U : Finset Ω) (P : Plan Ω t) := risk ones (adverse h) flexible U P
    rw [branch_cap l _ _ _ F,branch_cap l _ _ _ F]
    cases t
    · exact le_rfl
    exact max_le le_rfl (max_le (z (by omega)) (z (by omega)))
  refine ⟨fun o p => pivot g (moveAt o p) (fun q => D o (toggle p q))
      (fun q => E o (toggle p q)),?_⟩
  intro h o p A
  cases A with
  | play q d =>
    simp only [pivot,edge,bit_bias l,Fintype.sum_bool]
    apply (pay_next h o p q r b).trans
    exact add_le_add le_rfl (signed_cap l (moveAt o p q) _ _ d h _ _
      (c h o (toggle p q)) (e h o (toggle p q)))

end Transcript
end

#print axioms Transcript.blank
#print axioms Transcript.pay_next
#print axioms Transcript.weld
