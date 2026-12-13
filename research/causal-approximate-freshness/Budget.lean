import Sampler
noncomputable section
namespace Transcript

def quota (t M k : ℕ) := ⌈((k:ℝ)/t)*2^M⌉₊

theorem roundup (t M k : ℕ) (v : 0<t) (z : k ≤ t) :
    quota t M k ≤ 2^M ∧ (k:ℝ)/t ≤ frac M (quota t M k) ∧
      frac M (quota t M k) ≤ (k:ℝ)/t + 1/2^M := by
  have p : (0:ℝ)<t := by exact_mod_cast v
  have a : (k:ℝ)/t ≤ 1 := by
    apply (div_le_iff₀ p).mpr
    rw [one_mul]
    exact_mod_cast z
  have g : (0:ℝ)<2^M := by positivity
  unfold quota frac
  refine ⟨Nat.ceil_le.mpr ?_,(le_div_iff₀ g).mpr (Nat.le_ceil _),?_⟩
  · push_cast
    simpa using mul_le_mul_of_nonneg_right a g.le
  apply (div_le_iff₀ g).mpr
  rw [add_mul,div_mul_cancel₀ _ g.ne']
  exact (Nat.ceil_lt_add_one (by positivity)).le

def feasible {n : ℕ} (G : Sampler n) (r D : ℝ) :=
  (∀ A, drawCost G A ≤ r) ∧ ∀ h A, -2*D ≤ coinEdge h G A

def single (n : ℕ) : Sampler (n+1) := .draw (fun a z => .finish n (combine a z))

theorem one_draw (n : ℕ) : feasible (single n) 1 (1/4) := by
  constructor
  · intro A
    cases A
    simp [single,drawCost,mean4]
  intro h A
  cases A with
  | play q d =>
    rw [single,coinEdge]
    have u (a z : Bool) := finish_score h (combine a z) (d a z)
    have e := four_floor h (parity initial n)
    simp only [Fintype.sum_bool] at e
    unfold mean4
    linarith only [e,u true true,u true false,u false true,u false false]

theorem feasible_weaken {n : ℕ} (G : Sampler n) {r D s E : ℝ} (h : feasible G r D)
    (a : r ≤ s) (b : D ≤ E) : feasible G s E :=
  ⟨fun A => (h.1 A).trans a,fun w A => by linarith only [h.2 w A,b]⟩

theorem stop_sampler (t m k : ℕ) (p : 0<t) (h : k ≤ t) :
    feasible (gate t m (quota t (m+2) k))
      ((t:ℝ)+(m+2:ℕ)-k) (((k:ℝ)/t+1/2^(m+2))/4) := by
  obtain ⟨a,b,c⟩ := roundup t (m+2) k p h
  have tp : (0:ℝ)<t := by exact_mod_cast p
  have s := (div_le_iff₀ tp).mp b
  constructor
  · intro A
    rw [gate_cost _ _ _ a A]
    linarith only [s]
  intro w A
  linarith only [gate_score _ _ _ a w A,c]

theorem expected_upper (t m k : ℕ) (p : 0<t) (h : k+1 ≤ t+(m+2)) :
    ∃ G : Sampler (t+(m+2)), feasible G
      ((t:ℝ)+(m+2:ℕ)-k) (((k:ℝ)/t+1/2^(m+2))/4) := by
  by_cases v : k ≤ t
  · exact ⟨_,stop_sampler t m k p v⟩
  have q : (1:ℝ) ≤ (t:ℝ)+(m+2:ℕ)-k := by
    have u : (k:ℝ)+1 ≤ (t:ℝ)+(m+2:ℕ) := by exact_mod_cast h
    linarith
  have tp : (0:ℝ)<t := by exact_mod_cast p
  have l : (1:ℝ) ≤ (k:ℝ)/t := by
    rw [le_div_iff₀ tp,one_mul]
    exact_mod_cast (le_of_not_ge v)
  have x : (1:ℝ)/4 ≤ ((k:ℝ)/t+1/2^(m+2))/4 := by
    linarith only [l,show (0:ℝ) ≤ 1/2^(m+2) by positivity]
  exact ⟨single (t+(m+1)),feasible_weaken _ (one_draw _) q x⟩

theorem full_fair (t : ℕ) : feasible (full t) t 0 := by
  constructor
  · intro A
    exact (full_cost A).le
  intro h A
  rw [full_score,mul_zero]

end Transcript
end

#print axioms Transcript.roundup
#print axioms Transcript.one_draw
#print axioms Transcript.feasible_weaken
#print axioms Transcript.stop_sampler
#print axioms Transcript.expected_upper
#print axioms Transcript.full_fair
