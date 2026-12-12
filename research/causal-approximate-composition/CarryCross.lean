import CarryLines

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I : Type} {a b : I → ℝ} {i j : I} {S : Finset I} {z : ℝ}

/-- A finite segment of the upper envelope, with positive increments
for both its slopes and its intercept magnitudes. -/
def Rise (a b : I → ℝ) (i : I) (S : Finset I) :=
  ∀ j ∈ S, a i < a j ∧ b i < b j

structure Crosses (a b : I → ℝ) (i : I) (S : Finset I) (j : I) (z : ℝ) : Prop where
  mem : j ∈ S
  pos : 0 < z
  eq : b j-b i = z*(a j-a i)
  high : ∀ k ∈ S, z*(a k-a i) ≤ b k-b i

theorem first_crossing (h : Rise a b i S) (s : S.Nonempty) :
    ∃ j z, Crosses a b i S j z := by
  obtain ⟨j,g,w⟩ := exists_min_image S (fun k => (b k-b i)/(a k-a i)) s
  have d := h j g
  exact ⟨j,_,g,div_pos (sub_pos.mpr d.2) (sub_pos.mpr d.1),
    (div_mul_cancel₀ _ (sub_pos.mpr d.1).ne').symm,
    fun k u => (le_div_iff₀ (sub_pos.mpr (h _ u).1)).mp (w _ u)⟩

def steeper (S : Finset I) (a : I → ℝ) (j : I) := S.filter fun k => a j < a k

theorem rest_crossing (d : Crosses a b i S j z) :
    steeper S a j ⊂ S ∧ Rise a b j (steeper S a j) := by
  have h : steeper S a j ⊆ S := filter_subset _ _
  refine ⟨(ssubset_iff_of_subset h).mpr ⟨j,d.mem,fun k => (mem_filter.mp k).2.false⟩,?_⟩
  intro k u
  have w := (mem_filter.mp u).2
  exact ⟨w,by linarith [mul_pos d.pos (sub_pos.mpr w),d.high k (h u),d.eq]⟩

def lineAt (a b : I → ℝ) (i : I) (u v : ℝ) := u*a i-v*b i

def Peak (a b : I → ℝ) (i : I) (S : Finset I) (u v y : ℝ) :=
  lineAt a b i u v ≤ y ∧ (∀ k ∈ S, lineAt a b k u v ≤ y) ∧
    (y = lineAt a b i u v ∨ ∃ k ∈ S, y = lineAt a b k u v)

theorem cross_before (d : Crosses a b i S j z) {u v : ℝ} (n : 0 ≤ v) (g : u ≤ v*z)
    {k : I} (w : k ∈ S) (e : a i ≤ a k) :
    lineAt a b k u v ≤ lineAt a b i u v := by
  unfold lineAt
  linarith [mul_le_mul_of_nonneg_right g (sub_nonneg.mpr e),
    mul_le_mul_of_nonneg_left (d.high k w) n]

theorem cross_past (d : Crosses a b i S j z) {u v : ℝ} (n : 0 ≤ v)
    {k : I} (w : k ∈ S) (e : 0 ≤ (u-v*z)*(a j-a k)) :
    lineAt a b k u v ≤ lineAt a b j u v := by
  unfold lineAt
  linarith [mul_le_mul_of_nonneg_left (d.high k w) n,
    congrArg (fun r => v*r) d.eq]

theorem cross_join (d : Crosses a b i S j z) (h : Rise a b i S)
    {u v y : ℝ} (n : 0 ≤ v) (r : Peak a b j (steeper S a j) u v y) :
    Peak a b i S u v (lineAt a b i u v +
      pp (u*(a j-a i)-v*(b j-b i)) + (y-lineAt a b j u v)) := by
  rcases le_total u (v*z) with l|l
  · have rest : y = lineAt a b j u v := by
      rcases r.2.2 with e|⟨k,w,e⟩
      · exact e
      obtain ⟨g,t⟩ := mem_filter.mp w
      exact le_antisymm (e.le.trans (cross_past d n g
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l) (sub_nonpos.mpr t.le)))) r.1
    have s := cross_before d n l d.mem (h j d.mem).1.le
    rw [pp_zero _ (by unfold lineAt at s; linarith),rest,sub_self,add_zero,add_zero]
    exact ⟨le_rfl,fun k w => cross_before d n l w (h k w).1.le,Or.inl rfl⟩
  · have s := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr (h j d.mem).1.le)
    have delta : 0 ≤ u*(a j-a i)-v*(b j-b i) := by rw [d.eq]; linarith
    rw [pp_id _ delta,show lineAt a b i u v + (u*(a j-a i)-v*(b j-b i)) +
      (y-lineAt a b j u v) = y from by unfold lineAt; ring]
    refine ⟨le_trans (by unfold lineAt; linarith) r.1,?_,?_⟩
    · intro k w
      rcases lt_or_ge (a j) (a k) with e|e
      · exact r.2.1 k (mem_filter.mpr ⟨w,e⟩)
      · exact (cross_past d n w (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr e))).trans r.1
    · rcases r.2.2 with w | ⟨k,g,t⟩
      · exact Or.inr ⟨j,d.mem,w⟩
      · exact Or.inr ⟨k,(mem_filter.mp g).1,t⟩

def incrementsAt {n : ℕ} (p q : Fin n → ℝ) (u v : ℝ) :=
  ∑ k, pp (u*p k-v*q k)

def atomCons {n : ℕ} (x : ℝ) (p : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons x p

theorem atom_pos {n : ℕ} {x : ℝ} {p : Fin n → ℝ} (h : 0 < x) (g : ∀ i, 0 < p i) :
    ∀ i, 0 < atomCons x p i := by
  intro i
  cases i using Fin.cases with
  | zero => simpa [atomCons] using h
  | succ j => simpa [atomCons] using g j

theorem peel_lines (bnd : ∀ k, b k ≤ 1) (S : Finset I) (i : I) (g : Rise a b i S) :
    ∃ (n : ℕ) (p q : Fin n → ℝ),
      (∀ k, 0 < p k) ∧ (∀ k, 0 < q k) ∧ b i + (∑ k, q k) ≤ 1 ∧
      ∀ u v : ℝ, 0 ≤ v →
        Peak a b i S u v (lineAt a b i u v + incrementsAt p q u v) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    by_cases s : S.Nonempty
    · obtain ⟨j,z,d⟩ := first_crossing g s
      obtain ⟨w,t⟩ := rest_crossing d
      obtain ⟨n,p,q,a',b',c,e⟩ := ih _ w j t
      obtain ⟨r,l⟩ := g j d.mem
      refine ⟨n+1,atomCons (a j-a i) p,atomCons (b j-b i) q,
        atom_pos (sub_pos.mpr r) a',atom_pos (sub_pos.mpr l) b',?_,?_⟩
      · rw [Fin.sum_univ_succ]
        simp only [atomCons,Fin.cons_zero,Fin.cons_succ]
        linarith
      · intro u v nv
        have k := cross_join d g nv (e u v nv)
        rw [incrementsAt,Fin.sum_univ_succ]
        simp only [atomCons,Fin.cons_zero,Fin.cons_succ,← add_assoc]
        simpa only [incrementsAt,add_sub_cancel_left] using k
    · rw [not_nonempty_iff_eq_empty.mp s]
      refine ⟨0,fun _ => 0,fun _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
        by simpa using bnd i,?_⟩
      intro u v _
      simp [Peak,incrementsAt]

end Carry

#print axioms Carry.first_crossing
#print axioms Carry.rest_crossing
#print axioms Carry.cross_before
#print axioms Carry.cross_past
#print axioms Carry.cross_join
#print axioms Carry.atom_pos
#print axioms Carry.peel_lines
