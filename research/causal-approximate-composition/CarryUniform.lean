import CarryPrediction

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {J K M : Type} [Fintype J] [Fintype K] [Fintype M]
variable {T : Plan J} {n k : ℕ} [NeZero n] {e : ℝ} {B : Pair K} {a : ℕ → ℕ}

def MeetsPlan (n : ℕ) [NeZero n] (T : Plan J) (e : ℝ)
    (F : Channel (Fin n) M) (G : Channel M (Fin n)) :=
  let q := uniform n
  Protected fare 0 F G ∧ step (⟨outputLaw q F G,q⟩ : Pair _) (limit T) 1 1 ≤ limit T 1 1+e

def SameTests (T : Plan J) (B : Pair K) :=
  tv B = limit T 1 1 ∧ ∀ (I : Type) [Fintype I] (A : Pair I),
    step A (limit T) 1 1 = fixed A B

theorem plan_price (h : SameTests T B)
    (F : Channel (Fin n) M) (G : Channel M (Fin n)) :
    MeetsPlan n T e F G ↔
    Safe fare 0 F G ∧ premium (⟨outputLaw (uniform n) F G,uniform n⟩ : Pair _) B ≤ e := by
  simp only [MeetsPlan,spend_test,h.2,← h.1,premium,sub_le_iff_le_add,add_comm e]

theorem schedule_writer (h : SameTests T B) (v : 0 ≤ e) (W : Schedule n B e a k) :
    ∃ (f : Fin n → Fin k) (G : Channel (Fin k) (Fin n)), MeetsPlan n T e (pureLaw ∘ f) G := by
  have p := paid_allowance n (root_pos B) v
  have S := split_budget p (root_pos B) (root_le B)
  have z := priced_clean B S.main S.side
  have r := test_floor z (n_large n) (peak_line n)
  have y := walk_keys W (r.least _ r.kept) (wait_rank (near_zero _) S.side z)
  obtain ⟨f,G,b,g⟩ := names_suffice fare_mono uniform_full y.hit
  refine ⟨f,G,(plan_price h _ _).mpr ⟨b,?_⟩⟩
  rw [g]
  exact priced_sufficient _ _ B S.side S.cost r.meets

/-- One additive constant for all support sizes and all nonnegative error
budgets, at this fixed suffix. The same deterministic writer is used for
every marked test in the envelope. The converse allows randomization. -/
theorem finite_plan_memory (r : Ready T) :
    ∃ (m : ℕ) (B : Pair (Fin (m+1))) (C : ℕ), Shared B ∧ SameTests T B ∧
    ∀ (n : ℕ) [NeZero n] (e : ℝ), 0 ≤ e →
      ∃ k a, Schedule n B e a k ∧
        (∃ (f : Fin n → Fin k) (G : Channel (Fin k) (Fin n)),
          MeetsPlan n T e (pureLaw ∘ f) G) ∧
        (k:ℝ) ≤ prediction n B e + C + 3 ∧
        ∀ (M : Type) [Fintype M] (F : Channel (Fin n) M) (G : Channel M (Fin n)),
          MeetsPlan n T e F G →
          prediction n B e ≤ (Fintype.card M:ℝ)+C+5 ∧ k ≤ Fintype.card M+2*C+8 := by
  obtain ⟨m,B,u,h⟩ := one_experiment r
  obtain ⟨C,p⟩ := matching_memory B
  refine ⟨m,B,C,u,h,?_⟩
  intro n _ e v
  obtain ⟨k,a,W,r',f⟩ := p n e v
  refine ⟨k,a,W,schedule_writer h v W,r',?_⟩
  intro M _ F G x
  have b : Affordable n B e M := ⟨F,G,(plan_price h F G).mp x⟩
  exact ⟨(f M).2.1 b,(f M).2.2 b⟩

end Carry

#print axioms Carry.plan_price
#print axioms Carry.schedule_writer
#print axioms Carry.finite_plan_memory
