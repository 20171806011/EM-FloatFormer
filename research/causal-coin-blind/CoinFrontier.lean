import CoinReader

noncomputable section
namespace Needle

variable {T w : ℕ} {ε : ℝ}

theorem relax {S : Type} {D : Device S} {f : Word → ℝ} {d : ℝ}
    (h : Uniform D f T d) (e : d ≤ ε) : Uniform D f T ε :=
  fun x p => (h x p).trans e

/-- Exact joint feasibility for every horizon, every width and every
tolerance below one eighth. The upper construction uses neither ε nor T. -/
theorem uniform_frontier (p : 0 ≤ ε) (q : ε < 1/8) :
    UniformRoom w truth T ε ↔
    T < w ∨ (T+2 ≤ 2*w ∧ radius (edge w T) ≤ ε) := by
  constructor
  · rintro ⟨S,s,D,h,u⟩
    rcases lt_or_ge T w with a|a
    · exact Or.inl a
    have g := bottleneck u a h
    have k : T+2 ≤ 2*w := by
      by_contra! r
      rw [show guard T w = -1 by unfold guard; omega,anchor_values.1] at g
      exact not_lt_of_ge g q
    rw [show guard T w = edge w T by unfold guard edge;omega] at g
    exact Or.inr ⟨k,g⟩
  rintro (k|⟨k,g⟩)
  · exact ⟨Fin w,inferInstance,machine w (by omega),by simp,
      relax (exact_counter (by omega) k) p⟩
  have y := achieved (by omega : 0 < w) k
  rw [show guard T w = edge w T by unfold guard edge;omega] at y
  exact ⟨Fin w,inferInstance,machine w (by omega),by simp,relax y g⟩

def width (T : ℕ) := if T = 0 then 1 else T/2+2

/-- The same width is optimal throughout a nonzero tolerance interval. -/
theorem stable_width (l : 3/56 ≤ ε) (r : ε < 1/10) :
    UniformRoom w truth T ε ↔ width T ≤ w := by
  rw [uniform_frontier (by linarith : 0 ≤ ε) (by linarith)]
  have a := anchor_values
  constructor
  · rintro (k|⟨k,b⟩)
    · unfold width;split_ifs <;> omega
    have v : T+3 ≤ 2*w := by
      by_contra! u
      rw [show edge w T = 0 by unfold edge;omega,a.2.1] at b
      exact r.not_ge b
    unfold width;split_ifs <;> omega
  intro h
  rcases lt_or_ge T w with g|g
  · exact Or.inl g
  unfold width at h
  have v : T+3 ≤ 2*w := by split_ifs at h <;> omega
  refine Or.inr ⟨by omega,?_⟩
  apply (radius_mono (a := 1) (by norm_num) (by unfold edge;omega)).trans
  rwa [a.2.2.1]

theorem blind_width (w T : ℕ) : UniformRoom w truth T (1/16) ↔ width T ≤ w :=
  stable_width (by norm_num) (by norm_num)

theorem lossless (w T : ℕ) : UniformRoom w truth T 0 ↔ T+1 ≤ w := by
  rw [uniform_frontier le_rfl (by norm_num)]
  have a := radius_pos (edge w T)
  simp only [not_le.mpr a,and_false,or_false]
  omega

/-- Absolutely no fixed-width device can meet the blind pathwise tolerance. -/
theorem no_finite_uniform {S : Type} [Fintype S] (D : Device S) :
    ¬ ∀ x, |out D x - truth x| ≤ 1/16 := by
  intro h
  let w := Fintype.card S
  have f : UniformRoom w truth (2*w+2) (1/16) :=
    ⟨S,inferInstance,D,le_rfl,fun x _ => h x⟩
  have b := (blind_width w _).mp f
  unfold width at b
  split_ifs at b <;> omega

end Needle

#print axioms Needle.relax
#print axioms Needle.uniform_frontier
#print axioms Needle.stable_width
#print axioms Needle.blind_width
#print axioms Needle.lossless
#print axioms Needle.no_finite_uniform
