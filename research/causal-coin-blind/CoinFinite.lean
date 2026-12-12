import CoinSchedule

noncomputable section
namespace Needle

variable {w T : ℕ} {ε : ℝ}

/-- Compile the pack-and-pass program to a fixed finite alphabet. The
fallback on names beyond the certified bound is never used. -/
def compiled (T : ℕ) (v : 0 < w) : Device (Fin w) where
  start := liftName v (ports T).start
  write t i b := liftName v ((ports T).write t i.val b)
  read t i := (ports T).read t i.val
  valid t i := (ports T).valid t i.val

theorem compile_exact (v : 0 < w) (p : width T ≤ w) (x : Word) (l : x.length ≤ T) :
    (state (compiled T v) x).val = state (ports T) x := by
  have k : state (ports T) x < w := by
    rw [port_state x l]
    exact (pack_lt _ _ _).trans_le (((exact_peak T).1 _ l).trans p)
  induction x using List.reverseRecOn with
  | nil => exact min_eq_left (Nat.le_sub_one_of_lt k)
  | append_singleton x b ih =>
    have l' : x.length ≤ T := by simp at l;omega
    have k' : state (ports T) x < w := by
      rw [port_state x l']
      exact (pack_lt _ _ _).trans_le (((exact_peak T).1 _ l').trans p)
    rw [one_write]
    change min ((ports T).write _ (state (compiled T v) x).val _) _ = _
    rw [ih l' k',← one_write]
    exact min_eq_left (Nat.le_sub_one_of_lt k)

theorem finite_schedule (slots : ℕ → ℕ) (a : 1/16 ≤ ε) (b : ε < 1/10) :
    (∃ D : Device (Fin w), Uniform D truth T ε ∧
       ∀ x : Word, x.length ≤ T → (state D x).val < slots x.length) ↔
    width T ≤ w ∧ ∀ t ≤ T, needed t (T-t) ≤ slots t := by
  constructor
  · rintro ⟨D,p,f⟩
    have k : UniformRoom w truth T ε := ⟨Fin w,inferInstance,D,by simp,p⟩
    have h := (stable_width (by linarith : 3/56 ≤ ε) b).mp k
    refine ⟨h,fun t l => ?_⟩
    obtain ⟨read,g⟩ := port_factor p a b l
    let x (i : Fin (needed t (T-t))) := row t (unpack t (T-t) i.val)
    have z (i : Fin (needed t (T-t))) : (x i).length = t :=
      row_length (pack_inverse i.isLt).1
    have r (i : Fin (needed t (T-t))) : (state D (x i)).val < slots t := by
      simpa only [z] using f (x i) ((z i).le.trans l)
    let enc (i : Fin (needed t (T-t))) : Fin (slots t) := ⟨_,r i⟩
    have undo (i : Fin (needed t (T-t))) : read (state D (x i)) = i := by
      apply Fin.ext
      rw [g _ (z i)]
      simp only [x,row,heads_append,repeated,bit,ite_true,Bool.false_eq_true,ite_false,
        mul_zero,mul_one,add_zero]
      exact (pack_inverse i.isLt).2
    have inj : Function.Injective enc := by
      intro i j e
      rw [← undo i,← undo j]
      exact congrArg read (Fin.ext (congrArg (fun z : Fin (slots t) => z.val) e))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective enc inj
  rintro ⟨h,f⟩
  have v : 0 < w := by unfold width at h;split_ifs at h <;> omega
  refine ⟨compiled T v,fun x l => ?_,fun x l => ?_⟩
  · change |(ports T).read x.length (state (compiled T v) x).val - truth x| ≤ ε
    rw [compile_exact v h x l]
    exact (port_uniform T x l).trans a
  rw [compile_exact v h x l,port_state x l]
  exact (pack_lt _ _ _).trans_le (f _ l)

end Needle

#print axioms Needle.compile_exact
#print axioms Needle.finite_schedule
