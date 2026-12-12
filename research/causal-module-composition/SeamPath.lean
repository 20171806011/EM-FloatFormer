import SeamKernel

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {I J K D Ω Ξ : Type} [Fintype J] [Fintype K] [Fintype Ω] [Fintype Ξ]

/-- An operational description. Different positive paths may lead to the same exit. -/
structure Paths (I J D Ω : Type) [Fintype Ω] where
  w : I → Ω → ℝ
  nn : ∀ i u, 0 ≤ w i u
  norm : ∀ i, ∑ u, w i u = 1
  out : I → Ω → J
  legal : I → Ω → Prop
  pay : I → Ω → ℝ
  use : I → Ω → D → ℕ

def fibre (A : Paths I J D Ω) (i : I) (j : J) : Finset Ω :=
  univ.filter fun u => 0 < A.w i u ∧ A.out i u = j

omit [Fintype J] in
theorem fibre_mem (A : Paths I J D Ω) (i : I) (j : J) (u : Ω) :
    u ∈ fibre A i j ↔ 0 < A.w i u ∧ A.out i u = j := by simp [fibre]

def marked (A : Paths I J D Ω) (i : I) (j : J) : ℝ :=
  ∑ u, if A.out i u = j then A.w i u else 0

omit [Fintype J] in
theorem mark_pos (A : Paths I J D Ω) (i : I) (j : J) :
    0 < marked A i j ↔ (fibre A i j).Nonempty := by
  unfold marked
  have nn (u : Ω) (_ : u ∈ univ) : (0 : ℝ) ≤ if A.out i u = j then A.w i u else 0 := by
    split
    · exact A.nn i u
    · exact le_rfl
  rw [sum_pos_iff_of_nonneg nn]
  simp only [mem_univ,true_and,Finset.Nonempty,fibre_mem]
  apply exists_congr
  intro u
  by_cases h : A.out i u = j <;> simp [h]

def summarize (A : Paths I J D Ω) : Kernel I J D where
  p := marked A
  nn i j := by
    apply sum_nonneg
    intro u _
    split
    · exact A.nn i u
    · exact le_rfl
  norm i := by
    unfold marked
    rw [sum_comm]
    simp [A.norm]
  ok i := ∀ u, 0 < A.w i u → A.legal i u
  loss i := ∑ u, A.w i u * A.pay i u
  peak i j d := (fibre A i j).sup fun u => A.use i u d
  empty i j d h := by
    have hm : ¬(fibre A i j).Nonempty := by
      rw [← mark_pos,h]
      exact lt_irrefl _
    rw [not_nonempty_iff_eq_empty.mp hm]
    rfl

theorem path_pos (A : Paths I J D Ω) (i : I) (j : J) :
    0 < (summarize A).p i j ↔ ∃ u, 0 < A.w i u ∧ A.out i u = j := by
  change 0 < marked A i j ↔ _
  rw [mark_pos]
  simp only [Finset.Nonempty,fibre_mem]

theorem path_peak (A : Paths I J D Ω) {i : I} {u : Ω} (d : D) (h : 0 < A.w i u) :
    A.use i u d ≤ (summarize A).peak i (A.out i u) d :=
  Finset.le_sup (f := fun u => A.use i u d) ((fibre_mem A _ _ _).mpr ⟨h,rfl⟩)

theorem path_witness (A : Paths I J D Ω) {i : I} {j : J} (d : D)
    (h : 0 < (summarize A).p i j) :
    ∃ u, 0 < A.w i u ∧ A.out i u = j ∧ (summarize A).peak i j d = A.use i u d := by
  obtain ⟨u,h₀,e⟩ := exists_mem_eq_sup _ ((mark_pos A i j).mp h) (fun u => A.use i u d)
  exact ⟨u, ((fibre_mem A i j u).mp h₀).1, ((fibre_mem A i j u).mp h₀).2, e⟩

theorem expect_marks (A : Paths I J D Ω) (i : I) (f : J → ℝ) :
    ∑ j, (summarize A).p i j * f j = ∑ u, A.w i u * f (A.out i u) := by
  simp only [summarize,marked,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

def execute (A : Paths I J D Ω) (B : Paths J K D Ξ) : Paths I K D (Ω × Ξ) where
  w i u := A.w i u.1 * B.w (A.out i u.1) u.2
  nn i u := mul_nonneg (A.nn _ _) (B.nn _ _)
  norm i := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,B.norm,mul_one,A.norm]
  out i u := B.out (A.out i u.1) u.2
  legal i u := A.legal i u.1 ∧ B.legal (A.out i u.1) u.2
  pay i u := A.pay i u.1 + B.pay (A.out i u.1) u.2
  use i u d := A.use i u.1 d + B.use (A.out i u.1) u.2 d

omit [Fintype J] [Fintype K] in
theorem execute_pos (A : Paths I J D Ω) (B : Paths J K D Ξ) (i : I) (u : Ω) (v : Ξ) :
    0 < (execute A B).w i (u,v) ↔ 0 < A.w i u ∧ 0 < B.w (A.out i u) v :=
  nonneg_product (A.nn _ _) (B.nn _ _)

omit [Fintype J] in
theorem some_path (A : Paths I J D Ω) (i : I) : ∃ u, 0 < A.w i u := by
  have h : 0 < ∑ u, A.w i u := by rw [A.norm]; norm_num
  rw [sum_pos_iff_of_nonneg (fun u _ => A.nn i u)] at h
  simpa only [mem_univ,true_and] using h

/-- Checking all paired positive branches is equivalent to the typed seam rule. -/
theorem path_safety (A : Paths I J D Ω) (B : Paths J K D Ξ) (i : I) :
    (summarize (execute A B)).ok i ↔ (summarize A ⋄ summarize B).ok i := by
  constructor
  · intro h
    constructor
    · intro u hu
      obtain ⟨v,hv⟩ := some_path B (A.out i u)
      exact (h (u,v) ((execute_pos A B _ _ _).mpr ⟨hu,hv⟩)).1
    · intro j hj v hv
      obtain ⟨u,hu,rfl⟩ := (path_pos A _ _).mp hj
      exact (h (u,v) ((execute_pos A B _ _ _).mpr ⟨hu,hv⟩)).2
  · rintro ⟨a,b⟩ ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := (execute_pos A B _ _ _).mp h
    exact ⟨a u hu, b _ ((path_pos A _ _).mpr ⟨u,hu,rfl⟩) v hv⟩

theorem path_charge (A : Paths I J D Ω) (B : Paths J K D Ξ) (i : I) (k : K) (d : D)
    (h : 0 < (summarize (execute A B)).p i k) :
    (summarize (execute A B)).peak i k d = (summarize A ⋄ summarize B).peak i k d := by
  apply le_antisymm
  · obtain ⟨⟨u,v⟩,ht,rfl,he⟩ := path_witness (execute A B) d h
    obtain ⟨hu,hv⟩ := (execute_pos A B _ _ _).mp ht
    rw [he]
    exact (Nat.add_le_add (path_peak A d hu) (path_peak B d hv)).trans
      (peak_via _ _ d ((path_pos A _ _).mpr ⟨u,hu,rfl⟩) ((path_pos B _ _).mpr ⟨v,hv,rfl⟩))
  · apply (peak_bound _ _ _ _ _ _).mpr
    intro j ha hb
    obtain ⟨u,hu,rfl,ea⟩ := path_witness A d ha
    obtain ⟨v,hv,rfl,eb⟩ := path_witness B d hb
    rw [ea,eb]
    exact path_peak (execute A B) d ((execute_pos A B _ _ _).mpr ⟨hu,hv⟩)

theorem path_pay (A : Paths I J D Ω) (B : Paths J K D Ξ) (i : I) :
    (summarize (execute A B)).loss i = (summarize A ⋄ summarize B).loss i := by
  change ∑ t, (execute A B).w i t * (execute A B).pay i t =
    (summarize A).loss i + ∑ j, (summarize A).p i j * (summarize B).loss j
  rw [Fintype.sum_prod_type,expect_marks]
  change _ = (∑ u, A.w i u * A.pay i u) + _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  simp only [execute,mul_add,sum_add_distrib]
  congr 1
  · rw [← sum_mul,← mul_sum,B.norm,mul_one]
  · simp only [summarize,mul_assoc,mul_sum]

theorem path_prob (A : Paths I J D Ω) (B : Paths J K D Ξ) (i : I) (k : K) :
    (summarize (execute A B)).p i k = (summarize A ⋄ summarize B).p i k := by
  change marked (execute A B) i k = ∑ j, (summarize A).p i j * (summarize B).p j k
  rw [expect_marks]
  simp only [marked,execute,summarize,Fintype.sum_prod_type,mul_sum,mul_ite,mul_zero]
  rfl

theorem summarize_execute (A : Paths I J D Ω) (B : Paths J K D Ξ) :
    summarize (execute A B) = summarize A ⋄ summarize B :=
  kernel_ext (path_prob A B) (path_safety A B) (path_pay A B) (path_charge A B)

end Seam

#print axioms Seam.fibre_mem
#print axioms Seam.mark_pos
#print axioms Seam.path_pos
#print axioms Seam.path_peak
#print axioms Seam.path_witness
#print axioms Seam.expect_marks
#print axioms Seam.execute_pos
#print axioms Seam.some_path
#print axioms Seam.path_safety
#print axioms Seam.path_charge
#print axioms Seam.path_pay
#print axioms Seam.path_prob
#print axioms Seam.summarize_execute
