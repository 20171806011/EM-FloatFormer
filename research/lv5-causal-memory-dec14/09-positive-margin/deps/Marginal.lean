import Rings

/-!
Equality of multisets at each stopping length, not merely the same
mean performance. For any real test of the dial, the two totals coincide.
-/
noncomputable section
namespace Twin
namespace Ring

/-- Sum over every binary word of exactly this length, once each. -/
def total : ℕ → (Word → ℝ) → ℝ
  | 0, f => f []
  | t+1, f => total t (fun w => f (none::w) + f (some ()::w))

theorem total_congr (t : ℕ) {f g : Word → ℝ}
    (h : ∀ w, w.length = t → f w = g w) : total t f = total t g := by
  induction t generalizing f g with
  | zero => exact h [] rfl
  | succ t ih =>
    rw [total,total]
    exact ih fun w hw => congrArg₂ (·+·) (h _ (by simp [hw])) (h _ (by simp [hw]))

theorem total_add (t : ℕ) (f g : Word → ℝ) :
    total t (fun w => f w + g w) = total t f + total t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [total,total,total,←ih]
    apply total_congr
    intro w _
    ring

theorem drop_all (m n : ℕ) (f : Word → ℝ) :
    total (m+n) (fun w => f (w.drop n)) = 2^n * total m f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ,total]
    simp only [List.drop_succ_cons]
    rw [total_add,ih,pow_succ]
    ring

theorem drop_mark (m n i : ℕ) (hi : i ≤ n) (f : Bool → Word → ℝ) :
    total (m+(n+1)) (fun w => f (mark w i) (w.drop (n+1))) =
      2^n * total m (fun v => f false v + f true v) := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    rw [Nat.add_succ,total,pow_zero,one_mul]
    rfl
  | succ n ih =>
    rw [Nat.add_succ,total]
    cases i with
    | zero => exact drop_all m (n+1) (fun v => f false v + f true v)
    | succ i =>
      change total (m+(n+1)) (fun w => f (mark w i) (w.drop (n+1)) +
        f (mark w i) (w.drop (n+1))) = _
      rw [total_add,ih i (by omega),pow_succ]
      ring

theorem whole (m n : ℕ) (now : Bool) (f : ℝ → ℝ) :
    total (m+(n+1)) (fun w => f (pulse now n w)) =
    2^n * (total m (fun v => f (combine now false (pulse now n v))) +
           total m (fun v => f (combine now true (pulse now n v)))) := by
  have h : (if now then 0 else n) ≤ n := by split <;> omega
  rw [←total_add,←drop_mark m n _ h (fun b v => f (combine now b (pulse now n v)))]
  apply total_congr
  intro w hw
  rw [pulse,ite_eq_left (show n < w.length by omega)]

theorem symmetric (t n : ℕ) (f : ℝ → ℝ) :
    total t (fun w => f (pulse true n w)) = total t (fun w => f (-pulse true n w)) := by
  by_cases h : t ≤ n
  · apply total_congr
    intro w hw
    rw [short _ (by omega),neg_zero]
  obtain ⟨m,rfl⟩ : ∃ m, t = m+(n+1) := ⟨t-(n+1),by omega⟩
  rw [whole,whole m n true (fun x => f (-x)),add_comm]
  have hf (x : ℝ) : -combine true false x = combine true true x := by
    simp [combine,sgn]; ring
  have hg (x : ℝ) : -combine true true x = combine true false x := by
    rw [←hf]; simp
  simp only [hf,hg]

theorem same (t n : ℕ) (f : ℝ → ℝ) :
    total t (fun w => f (pulse false n w)) = total t (fun w => f (pulse true n w)) := by
  induction t using Nat.strong_induction_on generalizing f with
  | ind t ih =>
    by_cases h : t ≤ n
    · apply total_congr
      intro w hw
      rw [short _ (by omega),short _ (by omega)]
    obtain ⟨m,rfl⟩ : ∃ m, t = m+(n+1) := ⟨t-(n+1),by omega⟩
    have hh := ih m (by omega) (fun x => f (combine false false x))
    have hh' := ih m (by omega) (fun x => f (combine false true x))
    have hs := symmetric m n (fun x => f (combine false false x))
    rw [whole,whole,hh,hh',hs]
    have hf (x : ℝ) : combine false false (-x) = combine true false x := by
      norm_num [combine,sgn]; ring
    have hg (x : ℝ) : combine false true x = combine true true x := by
      simp [combine,sgn]
    simp only [hf,hg]

theorem same_law (t n : ℕ) (q : ℝ) (f : ℝ → ℝ) :
    total t (fun w => f (signal false n q w)) = total t (fun w => f (signal true n q w)) :=
  same t n (fun x => f (q*x))

end Ring
end Twin
