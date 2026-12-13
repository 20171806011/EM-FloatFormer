import CoinModel

noncomputable section
namespace Needle

variable {S : Type} {T w : ℕ} {D : Device S}

/-- Only the report at this one cut must be permutation invariant. -/
def ByCount (D : Device S) (T : ℕ) :=
  ∀ x y : Word, x.length = T → y.length = T → heads x = heads y → out D x = out D y

def value (D : Device S) (T k : ℕ) := out D (row T k)

theorem heads_row (t k : ℕ) : heads (row t k) = k := by
  simp [row,heads_append,repeated,bit]

theorem by_value (c : ByCount D T) (x : Word) (l : x.length = T) :
    out D x = value D T (heads x) :=
  c x _ l (row_length ((heads_le x).trans l.le)) (heads_row _ _).symm

theorem collide [Fintype S] (D : Device S) (n : Fintype.card S ≤ w) :
    ∃ i j : ℕ, i < j ∧ j ≤ w ∧ state D (row w i) = state D (row w j) := by
  let f (i : Fin (w+1)) := state D (row w i.val)
  obtain ⟨i,j,e,t⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by rw [Fintype.card_fin]; omega)
  by_cases a : i.val < j.val
  · exact ⟨i.val,j.val,a,by omega,t⟩
  exact ⟨j.val,i.val,by omega,by omega,t.symm⟩

/-- A collision produces equality along an entire strip of the terminal count table. -/
theorem strip (c : ByCount D T) (v : w ≤ T) {i j : ℕ}
    (a : i ≤ w) (b : j ≤ w) (e : state D (row w i) = state D (row w j))
    (u : ℕ) (k : u ≤ T-w) :
    value D T (i+u) = value D T (j+u) := by
  have d := same_future ((row_length a).trans (row_length b).symm) e (row (T-w) u)
  rw [by_value c _ (by rw [List.length_append,row_length a,row_length k]; omega),
    by_value c _ (by rw [List.length_append,row_length b,row_length k]; omega)] at d
  simpa only [heads_append,heads_row] using d

theorem slide {i g N : ℕ} {V : ℕ → ℝ} (p : 0 < g)
    (q : ∀ u ≤ N, V (i+u) = V (i+g+u)) (d : ℕ) :
    ∃ r < g, ∀ u : ℕ, u+d ≤ N → V (i+u+r) = V (i+u+d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases t : d < g
    · exact ⟨d,t,fun _ _ => rfl⟩
    obtain ⟨r,e,k⟩ := ih (d-g) (by omega)
    refine ⟨r,e,fun u b => ?_⟩
    rw [k u (by omega),show i+u+(d-g) = i+(u+(d-g)) by omega,
        q (u+(d-g)) (by omega),show i+g+(u+(d-g)) = i+u+d by omega]

theorem bridge_sorted [Fintype S] (c : ByCount D T) (n : Fintype.card S ≤ w)
    {x y : Word} {m : ℕ} (e : x.length = y.length) (v : x.length+w+m = T)
    (k : heads x ≤ heads y) :
    ∃ a b : ℕ, a ≤ w ∧ b ≤ w ∧ ∀ z : Word, z.length = m →
      out D (x ++ row w a ++ z) = out D (y ++ row w b ++ z) := by
  obtain ⟨i,j,h,b,t⟩ := collide D n
  have p : ∀ u ≤ T-w, value D T (i+u) = value D T (i+(j-i)+u) := by
    rw [show i+(j-i) = j by omega]
    exact strip c (by omega) (by omega) b t
  obtain ⟨r,s,f⟩ := slide (by omega) p (heads y-heads x)
  have a : i+r ≤ w := by omega
  have b' : i ≤ w := by omega
  refine ⟨i+r,i,a,b',fun z l => ?_⟩
  rw [by_value c _ (by simp only [List.length_append,row_length a,l]; omega),
    by_value c _ (by simp only [List.length_append,row_length b',l]; omega)]
  simp only [heads_append,heads_row]
  have hy := heads_le y
  have hz := heads_le z
  convert f (heads x + heads z) (by omega) using 2 <;> omega

theorem bridge [Fintype S] (c : ByCount D T) (n : Fintype.card S ≤ w)
    {x y : Word} {m : ℕ} (e : x.length = y.length) (v : x.length+w+m = T) :
    ∃ a b : ℕ, a ≤ w ∧ b ≤ w ∧ ∀ z : Word, z.length = m →
      out D (x ++ row w a ++ z) = out D (y ++ row w b ++ z) := by
  rcases le_total (heads x) (heads y) with u|u
  · exact bridge_sorted c n e v u
  obtain ⟨a,b,h,k,f⟩ := bridge_sorted (m := m) c n e.symm (by omega) u
  exact ⟨b,a,k,h,fun z l => (f z l).symm⟩

end Needle

#print axioms Needle.heads_row
#print axioms Needle.by_value
#print axioms Needle.collide
#print axioms Needle.strip
#print axioms Needle.slide
#print axioms Needle.bridge_sorted
#print axioms Needle.bridge
