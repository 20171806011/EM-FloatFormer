import SeamBinary

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {J : Type}

def Boundary (r s : J → ℝ) (e : ℝ) :=
  (∀ j, min (r j) (s j) ≤ e) ∧
  ∀ j k, s j < r j → r k < s k →
    (r j-e)*(s k-r k) ≤ (e-r k)*(r j-s j)

theorem affine_lower {r s t e : ℝ} (h : s < r) :
    (1-t)*r+t*s ≤ e ↔ (r-e)/(r-s) ≤ t := by
  rw [div_le_iff₀ (sub_pos.mpr h)]
  constructor <;> intro g <;> linarith

theorem affine_upper {r s t e : ℝ} (h : r < s) :
    (1-t)*r+t*s ≤ e ↔ t ≤ (e-r)/(s-r) := by
  rw [le_div_iff₀ (sub_pos.mpr h)]
  constructor <;> intro g <;> linarith

theorem affine_boundary (r s : J → ℝ) (e : ℝ)
    (w : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ ∀ j, (1-t)*r j+t*s j ≤ e) : Boundary r s e := by
  obtain ⟨t,n,h,ok⟩ := w
  constructor
  · intro j
    have b : min (r j) (s j) ≤ (1-t)*r j+t*s j := by
      nlinarith only [mul_le_mul_of_nonneg_left (min_le_left (r j) (s j)) (sub_nonneg.mpr h),
        mul_le_mul_of_nonneg_left (min_le_right (r j) (s j)) n]
    exact b.trans (ok j)
  · intro j k hj hk
    exact (div_le_div_iff₀ (sub_pos.mpr hj) (sub_pos.mpr hk)).mp
      (((affine_lower hj).mp (ok j)).trans ((affine_upper hk).mp (ok k)))

variable [Fintype J]

/-- If the left endpoint fails, use the largest forced lower bound from a falling line. -/
theorem affine_choice (r s : J → ℝ) (e : ℝ) (h : Boundary r s e) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ (∀ j, (1-t)*r j+t*s j ≤ e) ∧
      (t = 0 ∨ ∃ j, s j < r j ∧ t = (r j-e)/(r j-s j)) := by
  by_cases allok : ∀ j, r j ≤ e
  · exact ⟨0,le_rfl,by norm_num,fun j => by simpa using allok j,Or.inl rfl⟩
  push Not at allok
  obtain ⟨i,hi⟩ := allok
  let T := univ.filter fun j => s j < r j
  let val := fun j => (r j-e)/(r j-s j)
  have ih : s i < r i := by
    have g := h.1 i
    rcases min_le_iff.mp g with y|y
    · exact (not_le.mpr hi y).elim
    exact y.trans_lt hi
  have mem : i ∈ T := mem_filter.mpr ⟨mem_univ _,ih⟩
  obtain ⟨j,hj,top⟩ := exists_max_image T val ⟨i,mem⟩
  have fall : s j < r j := (mem_filter.mp hj).2
  have tlo : 0 ≤ val j :=
    (div_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr ih.le)).trans (top i mem)
  have thi : val j ≤ 1 := by
    have g := h.1 j
    rw [min_eq_right fall.le] at g
    exact (div_le_one (sub_pos.mpr fall)).mpr (sub_le_sub_left g _)
  refine ⟨val j,tlo,thi,?_,Or.inr ⟨j,fall,rfl⟩⟩
  intro k
  rcases lt_trichotomy (r k) (s k) with rise|eq|drop
  · exact (affine_upper rise).mpr
      ((div_le_div_iff₀ (sub_pos.mpr fall) (sub_pos.mpr rise)).mpr (h.2 j k fall rise))
  · have g := h.1 k
    rw [eq,min_self] at g
    rw [eq]
    linarith
  · exact (affine_lower drop).mpr (top k (mem_filter.mpr ⟨mem_univ _,drop⟩))

theorem affine_exact (r s : J → ℝ) (e : ℝ) :
    (∃ t, 0 ≤ t ∧ t ≤ 1 ∧ ∀ j, (1-t)*r j+t*s j ≤ e) ↔ Boundary r s e := by
  refine ⟨affine_boundary r s e,?_⟩
  intro g
  obtain ⟨t,n,h,a,_⟩ := affine_choice r s e g
  exact ⟨t,n,h,a⟩

variable {I X M D : Type} [Fintype X] [Fintype M]

def oddsMark (A : Kernel I (X × Bool) D) (i : I) (x : X) :=
  A.p i (x,true) / (A.p i (x,false) + A.p i (x,true))

def markFlag (A : Kernel I (X × Bool) D) (i : I) : Option X → X → Prop
  | none, _ => False
  | some y, x => oddsMark A i x ≤ oddsMark A i y

def signedLine (A : Kernel I (X × Bool) D) (i : I) (u v : ℝ) (k : Option X) :=
  ∑ x, if markFlag A i k x then deltaBit A i u v x else -deltaBit A i u v x

theorem signed_bound (A : Kernel I (X × Bool) D) (i : I) (u v : ℝ) (k : Option X) :
    signedLine A i u v k ≤ envelope A i u v := by
  apply sum_le_sum
  intro x _
  split
  · exact le_abs_self _
  · exact neg_le_abs _

theorem odds_sign (A : Kernel I (X × Bool) D) (i : I) (x : X) {u v : ℝ}
    (n : 0 ≤ u) (g : 0 < u+v) :
    0 ≤ deltaBit A i u v x ↔ oddsMark A i x ≤ u/(u+v) := by
  have a := A.nn i (x,false)
  have b := A.nn i (x,true)
  rcases (add_nonneg a b).eq_or_lt with z|p
  · have e : A.p i (x,false) = 0 := by linarith
    have f : A.p i (x,true) = 0 := by linarith
    simp [deltaBit,oddsMark,e,f,div_nonneg n g.le]
  unfold deltaBit oddsMark
  rw [div_le_div_iff₀ p g]
  constructor <;> intro h <;> linarith

theorem line_reaches (A : Kernel I (X × Bool) D) (i : I) {u v : ℝ}
    (n : 0 ≤ u) (m : 0 ≤ v) : ∃ k, signedLine A i u v k = envelope A i u v := by
  rcases (add_nonneg n m).eq_or_lt with z|g
  · have eu : u = 0 := by linarith
    have ev : v = 0 := by linarith
    exact ⟨none,by simp [signedLine,envelope,deltaBit,eu,ev]⟩
  let S := univ.filter fun x => 0 ≤ deltaBit A i u v x
  by_cases nz : S.Nonempty
  · obtain ⟨y,hy,largest⟩ := exists_max_image S (oddsMark A i) nz
    refine ⟨some y,?_⟩
    apply sum_congr rfl
    intro x _
    rcases le_or_gt 0 (deltaBit A i u v x) with p|p
    · have f : markFlag A i (some y) x := largest x (mem_filter.mpr ⟨mem_univ _,p⟩)
      rw [ite_eq_left f,abs_of_nonneg p]
    · have f : ¬markFlag A i (some y) x := by
        intro h
        have byy := (odds_sign A i y n g).mp (mem_filter.mp hy).2
        exact not_le.mpr p ((odds_sign A i x n g).mpr (le_trans h byy))
      rw [ite_eq_right f,abs_of_nonpos p.le]
  · refine ⟨none,?_⟩
    apply sum_congr rfl
    intro x _
    have p : deltaBit A i u v x < 0 :=
      lt_of_not_ge fun h => nz ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    simp [markFlag,abs_of_nonpos p.le]

def bitLines (A : Kernel I (X × Bool) D) (F : Channel Bool M) (p : M → ℝ)
    (j : I × Option X) :=
  signedLine A j.1 (massDot (F.p false) p) (miss (F.p true) p) j.2

theorem lines_exact (A : Kernel I (X × Bool) D) (F : Channel Bool M) (p : M → ℝ)
    (box : Between (floorBit A F) (roofBit A F) p) (e : ℝ) :
    (∀ i, envelope A i (massDot (F.p false) p) (miss (F.p true) p) ≤ e) ↔
      ∀ j, bitLines A F p j ≤ e := by
  constructor
  · exact fun h j => (signed_bound A j.1 _ _ j.2).trans (h _)
  obtain ⟨l,r⟩ := bit_extremes A F
  have n : 0 ≤ massDot (F.p false) p :=
    sum_nonneg fun i _ => mul_nonneg (F.nn _ _) ((l i).trans (box i).1)
  have m : 0 ≤ miss (F.p true) p :=
    sum_nonneg fun i _ => mul_nonneg (F.nn _ _) (sub_nonneg.mpr ((box i).2.trans (r i)))
  intro h i
  obtain ⟨k,eq⟩ := line_reaches A i n m
  rw [← eq]
  exact h (i,k)

theorem lines_segment (A : Kernel I (X × Bool) D) (F : Channel Bool M) (p q : M → ℝ)
    (t : ℝ) (j : I × Option X) :
    bitLines A F (codeBlend p q t) j = (1-t)*bitLines A F p j + t*bitLines A F q j := by
  simp only [bitLines,dot_segment,miss_segment,signedLine,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold deltaBit
  split <;> ring

variable [LinearOrder M]

def options (a l h : M → ℝ) : Option (Option M) → ((M → ℝ) × (M → ℝ))
  | none => (l,l)
  | some none => (leftEnd a l h,leftEnd a l h)
  | some (some k) => (priorStep l h k,postStep l h k)

omit [Fintype M] in
theorem option_box (a l h : M → ℝ) (k : Option (Option M)) (le : ∀ m, l m ≤ h m) :
    Between l h (options a l h k).1 ∧ Between l h (options a l h k).2 := by
  rcases k with _|(_|k)
  · exact ⟨fun m => ⟨le_rfl,le m⟩,fun m => ⟨le_rfl,le m⟩⟩
  · have g : Between l h (leftEnd a l h) := by
      intro m
      unfold leftEnd
      split <;> simp [le m]
    exact ⟨g,g⟩
  · exact step_box _ _ _ le

omit [Fintype M] in
theorem sweep_option (a l h p : M → ℝ) (g : Sweep a l h p) :
    ∃ k t, 0 ≤ t ∧ t ≤ 1 ∧
      p = codeBlend (options a l h k).1 (options a l h k).2 t := by
  rcases g with rfl|rfl|⟨k,t,n,b,rfl⟩
  · exact ⟨none,0,le_rfl,by norm_num,by funext i; simp [options,codeBlend]⟩
  · exact ⟨some none,0,le_rfl,by norm_num,by funext i; simp [options,codeBlend]⟩
  exact ⟨some (some k),t,n,b,rfl⟩

def FinitePrice (A : Kernel I (X × Bool) D) (F : Channel Bool M) (e : ℝ) : Prop :=
  (∀ m, floorBit A F m ≤ roofBit A F m) ∧
  ∃ k : Option (Option M),
    let z := options (F.p false) (floorBit A F) (roofBit A F) k
    Boundary (bitLines A F z.1) (bitLines A F z.2) e

variable [Fintype I]

/-- The complete threshold test uses at most m+2 pairs of endpoint tables.
For each pair there are |I|*(|X|+1) lines and only pairwise comparisons. -/
theorem finite_binary [Nonempty M] (A : Kernel I (X × Bool) D) (ok : ∀ i, A.ok i)
    (F : Channel Bool M) (order : OrderedOdds (F.p false) (F.p true)) (e : ℝ) :
    ContextMargin (freeGate X Bool D) (decoded A F Set.univ) {A} e ↔ FinitePrice A F e := by
  constructor
  · intro g
    obtain ⟨p,h,b,y⟩ := (binary_sweep A ok F order e).mp g
    obtain ⟨k,t,n,u,rfl⟩ := sweep_option _ _ _ _ h
    refine ⟨fun m => (b m).1.trans (b m).2,k,?_⟩
    apply affine_boundary
    refine ⟨t,n,u,fun j => ?_⟩
    rw [← lines_segment]
    exact (lines_exact A F _ b e).mp y j
  · rintro ⟨feas,k,c⟩
    let z := options (F.p false) (floorBit A F) (roofBit A F) k
    obtain ⟨t,n,u,y⟩ := (affine_exact (bitLines A F z.1) (bitLines A F z.2) e).mpr c
    have bounds := option_box (F.p false) _ _ k feas
    have b := segment_box bounds.1 bounds.2 n u
    apply (binary_box A ok F e).mpr
    refine ⟨_,b,(lines_exact A F _ b e).mpr (fun j => ?_)⟩
    rw [lines_segment]
    exact y j

end Seam

#print axioms Seam.affine_lower
#print axioms Seam.affine_upper
#print axioms Seam.affine_boundary
#print axioms Seam.affine_choice
#print axioms Seam.affine_exact
#print axioms Seam.signed_bound
#print axioms Seam.odds_sign
#print axioms Seam.line_reaches
#print axioms Seam.lines_exact
#print axioms Seam.lines_segment
#print axioms Seam.option_box
#print axioms Seam.sweep_option
#print axioms Seam.finite_binary
