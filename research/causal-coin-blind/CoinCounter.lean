import CoinModel

noncomputable section
namespace Needle

/-- Legal writer. Before cut w the name is the count itself.
At cut w the top two counts collide. Once the lower tail absorbs 1,
that name becomes available for the upper tail. -/
def update (w t i : ℕ) (b : Bool) : ℕ :=
  let j := i + bit b
  if t < w then min j (w-1) else
  if i = 0 then 0 else
  if i = w-1 then (if b then 1 else i) else
  if w < t ∧ i = 1 then 1 else
  if j + w ≤ t+1 then 0 else j

/-- Cells form a cover. At late cuts, count w can lie in two different cells. -/
def Cell (w t k i : ℕ) :=
  (t < w ∧ i = k) ∨
  (w ≤ t ∧ (
    (k+w ≤ t ∧ i = 0) ∨
    (t < k+w ∧ k+1 < w ∧ i = k) ∨
    (w ≤ k+1 ∧ k ≤ w ∧ i = w-1) ∨
    (w < t ∧ w ≤ k ∧ i = 1)))

theorem cell_step {w t i k : ℕ} (h : t+1+2 ≤ 2*w)
    (g : k ≤ t) (f : Cell w t k i) (b : Bool) :
    Cell w (t+1) (k+bit b) (update w t i b) := by
  unfold Cell at *
  cases b <;> simp only [update,bit,ite_true,Bool.false_eq_true,ite_false] <;>
    split_ifs <;> omega

theorem in_range {w t k i : ℕ} (h : t+2 ≤ 2*w) (g : k ≤ t) (f : Cell w t k i) :
    i < w := by
  unfold Cell at f
  omega

def liftName {w : ℕ} (v : 0 < w) (i : ℕ) : Fin w :=
  ⟨min i (w-1),by omega⟩

def rawWrite {w : ℕ} (v : 0 < w) (t : ℕ) (s : Fin w) (b : Bool) :=
  liftName v (update w t s.val b)

/-- The invariant depends only on observed bits, clock and state. -/
theorem cells_live {w : ℕ} (v : 0 < w) (D : Device (Fin w))
    (a : D.start = liftName v 0) (f : D.write = rawWrite v) (x : Word)
    (h : x.length+2 ≤ 2*w) :
    Cell w x.length (heads x) (state D x).val := by
  induction x using List.reverseRecOn with
  | nil =>
    simp only [state,walk,a]
    exact Or.inl ⟨v,by simp [heads,liftName]⟩
  | append_singleton x b ih =>
    rw [one_write,f]
    simp only [List.length_append,List.length_cons,List.length_nil] at h ⊢
    have m := cell_step h (heads_le x) (ih (by omega)) b
    have q : heads x + bit b ≤ x.length+1 := by
      have g := heads_le x
      cases b <;> simp [bit] <;> omega
    have e := in_range h q m
    simp only [heads_append,heads,add_zero,rawWrite,liftName,min_eq_left (Nat.le_sub_one_of_lt e)]
    exact m

end Needle

#print axioms Needle.cell_step
#print axioms Needle.in_range
#print axioms Needle.cells_live
