import Decision
noncomputable section
namespace Transcript
variable {Ω : Type} (s : Finset Ω)

theorem start_split (m : ℕ) (h : s.card=m+m) :
    ∃ f : Ω → Bool, bias ones s f=0 ∧ ∀ a, (cut s f a).card=m := by
  classical
  obtain ⟨g,l,k⟩ := assign_tape m m h
  have q : (s\g).card=m := by rw [Finset.card_sdiff_of_subset l,h,k]; omega
  refine ⟨bitOf g true,?_,?_⟩
  · rw [bit_bias l,spread,k,q,sub_self,mul_zero]
  intro a
  cases a
  · rw [show cut s (bitOf g true) false=s\g from cut_other true]
    exact q
  rw [cut_same l]
  exact k

theorem launch_free_bounds (t : ℕ) (P : Plan Ω t) (D : ℝ) :
    ((∀ h, risk ones (adverse h) flexible s P ≤ 2*D*s.card) →
      (ibill t s.card:ℝ) ≤ 4*D*s.card) ∧
    (good ones s P D → (ibill t s.card:ℝ) ≤ 4*D*s.card) := by
  constructor
  · intro v
    have z := four_mono v
    have u := risk_low ones s flexible P
    unfold four at z u
    linarith only [z,u,risk_charge ones s P,uniform_charge s P]
  intro e
  have t0 := stop_lower ones s P e
  rw [ones_card] at t0
  exact (uniform_charge s P).trans t0

-- Spend one private fair bit as the first action; use it and the first
-- public sign as the orientation pair for the remaining stages.
theorem bootstrap_upper (m t : ℕ) (h : s.card=m+m) :
    (∃ P : Plan Ω (t+1), ∀ H, risk ones (adverse H) flexible s P ≤ ibill t m) ∧
    (∃ Q : Plan Ω (t+1), ∀ H A, -(ibill t m:ℝ) ≤ edge ones H s Q A) := by
  obtain ⟨f,u,v⟩ := start_split s m h
  have a (x : Bool) : realizes (cut s f x) t (ibill t m) := by
    have w := attain_bill t (cut s f x)
    rwa [v] at w
  choose P c using fun x => (a x).1
  choose Q e using fun x => (a x).2
  constructor
  · refine ⟨.act (fun _ => f) (fun _ x z => P x (combine x z)),fun H => ?_⟩
    have k (x z : Bool) := c x H (combine x z)
    have r := congrArg (fun y : ℝ => y*(ibill t m:ℝ)) (four_floor H true)
    simp only [Fintype.sum_bool] at r
    have d : mix (fun x z => risk ones (adverse H) flexible (cut s f x)
        (P x (combine x z))) ≤ ibill t m := by
      unfold mix
      linarith only [r,k true true,k true false,k false true,k false false]
    rw [risk,u,show adverse H 0 0=0 by simp [adverse]]
    cases t
    · exact Nat.cast_nonneg _
    exact max_le (Nat.cast_nonneg _) (max_le d d)
  refine ⟨.act (fun _ => f) (fun _ x z => Q x (combine x z) initial),?_⟩
  intro H A
  cases A with
  | play q d =>
    have k (x z : Bool) := e x H (combine x z) initial (d x z)
    have r := congrArg (fun y : ℝ => y*(ibill t m:ℝ)) (four_floor H (parity initial t))
    simp only [Fintype.sum_bool] at r
    simp only [board_start,sub_zero] at k
    rw [edge,u]
    simp only [Fintype.sum_bool]
    linarith only [r,k true true,k true false,k false true,k false false]

theorem free_exact_when_equal (m t : ℕ) (h : s.card=m+m)
    (e : ibill (t+1) (m+m)=2*ibill t m) :
    (∃ P : Plan Ω (t+1), ∀ H, 2*risk ones (adverse H) flexible s P ≤ ibill (t+1) s.card) ∧
    (∃ Q : Plan Ω (t+1), ∀ H A, -(ibill (t+1) s.card:ℝ) ≤ 2*edge ones H s Q A) := by
  obtain ⟨⟨P,g⟩,⟨Q,j⟩⟩ := bootstrap_upper s m t h
  rw [h,e,Nat.cast_mul,Nat.cast_two]
  exact ⟨⟨P,fun H => by linarith only [g H]⟩,⟨Q,fun H A => by linarith only [j H A]⟩⟩

end Transcript
end

#print axioms Transcript.start_split
#print axioms Transcript.launch_free_bounds
#print axioms Transcript.bootstrap_upper
#print axioms Transcript.free_exact_when_equal
