import CoinPort

noncomputable section
namespace Needle

/-- Remove the redundant counts at both ends. Names start at zero. -/
def shave (t r : ℕ) := (t-r-1)/2
def needed (t r : ℕ) := t - 2*shave t r + 1
def pack (t r k : ℕ) := min (t - 2*shave t r) (k-shave t r)
def unpack (t r i : ℕ) := i + shave t r

theorem pack_lt (t r k : ℕ) : pack t r k < needed t r := by
  unfold pack needed
  omega

theorem pack_inverse {t r i : ℕ} (a : i < needed t r) :
    unpack t r i ≤ t ∧ pack t r (unpack t r i) = i := by
  unfold unpack pack shave
  unfold needed shave at a
  omega

theorem pack_equiv {t r k j : ℕ} (a : k ≤ t) (b : j ≤ t) :
    pack t r k = pack t r j ↔
      clip r (2*(k:ℤ)-t) = clip r (2*(j:ℤ)-t) := by
  unfold pack shave clip
  omega

theorem pack_preserves {t r k : ℕ} (a : k ≤ t) :
    clip r (2*(unpack t r (pack t r k) : ℤ)-t) = clip r (2*(k:ℤ)-t) := by
  have h := pack_inverse (pack_lt t r k)
  exact (pack_equiv h.1 a).mp h.2

/-- Count a whole block starting just from the declared name. -/
def pass (t r i : ℕ) (z : Word) :=
  pack (t+z.length) (r-z.length) (unpack t r i + heads z)

theorem pass_correct {t r k : ℕ} (a : k ≤ t) (z : Word) (b : z.length ≤ r) :
    pass t r (pack t r k) z = pack (t+z.length) (r-z.length) (k+heads z) := by
  have p := (pack_inverse (pack_lt t r k)).1
  have u := heads_le z
  apply (pack_equiv (by omega) (by omega)).mpr
  have v := clip_continues (pack_preserves (r := r) a) z b
  unfold score at v
  simp only [Nat.cast_add]
  ring_nf at v ⊢
  exact v

theorem pass_composes {t r i : ℕ} (a : i < needed t r) (x y : Word)
    (l : x.length+y.length ≤ r) :
    pass (t+x.length) (r-x.length) (pass t r i x) y = pass t r i (x++y) := by
  obtain ⟨h,u⟩ := pack_inverse a
  rw [← u,pass_correct h x (by omega),
    pass_correct (Nat.add_le_add h (heads_le x)) y (by omega),pass_correct h (x++y) (by
      rw [List.length_append];omega)]
  simp only [List.length_append,heads_append,Nat.add_assoc,Nat.sub_sub]

theorem cut_formula (t r : ℕ) :
    needed t r = min (t+1) (r+2+((t+r+1)%2)) := by
  unfold needed shave
  omega

theorem peak (T : ℕ) : ∀ t ≤ T, needed t (T-t) ≤ (if T = 0 then 1 else T/2+2) := by
  intro t k
  rw [cut_formula]
  split_ifs <;> omega

end Needle

#print axioms Needle.pack_lt
#print axioms Needle.pack_inverse
#print axioms Needle.pack_equiv
#print axioms Needle.pack_preserves
#print axioms Needle.pass_correct
#print axioms Needle.pass_composes
#print axioms Needle.cut_formula
#print axioms Needle.peak
