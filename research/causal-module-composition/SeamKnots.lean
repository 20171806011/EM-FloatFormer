import SeamPivot

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {M : Type} [Fintype M]

def chord (x y t : ℝ) := (1-t)*x + t*y
def rootTime (x y : ℝ) := x / (x-y)

def splitTimes (x y : M → ℝ) : Finset ℝ :=
  insert 0 (insert 1 (univ.image fun m => rootTime (x m) (y m)))

theorem chord_between {a b t x y e : ℝ} (at₀ : a ≤ t) (tb : t ≤ b)
    (lo : chord x y a ≤ e) (hi : chord x y b ≤ e) : chord x y t ≤ e := by
  unfold chord at *
  rcases le_total x y with h|h
  · nlinarith only [hi,mul_nonneg (sub_nonneg.mpr tb) (sub_nonneg.mpr h)]
  nlinarith only [lo,mul_nonneg (sub_nonneg.mpr at₀) (sub_nonneg.mpr h)]

theorem chord_root {x y a b : ℝ} (ab : a ≤ b) (ga : chord x y a < 0) (gb : 0 < chord x y b) :
    a < rootTime x y ∧ rootTime x y < b := by
  unfold chord at ga gb
  have h : 0 < y-x := by
    by_contra! neg
    nlinarith only [ga,gb,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ab) neg]
  have eq : rootTime x y = (-x)/(y-x) := by
    have nz : x-y ≠ 0 := by linarith
    unfold rootTime
    field_simp
    ring
  rw [eq,lt_div_iff₀ h,div_lt_iff₀ h]
  constructor <;> linarith

theorem chord_agrees {x y a b : ℝ} (ab : a ≤ b) (g : ¬(a < rootTime x y ∧ rootTime x y < b)) :
    (0 ≤ chord x y a ∧ 0 ≤ chord x y b) ∨ (chord x y a ≤ 0 ∧ chord x y b ≤ 0) := by
  rcases le_or_gt 0 (chord x y a) with n|n
  · rcases le_or_gt 0 (chord x y b) with h|h
    · exact Or.inl ⟨n,h⟩
    refine Or.inr ⟨le_of_not_gt (fun bad => ?_),h.le⟩
    have ha : chord (-x) (-y) a < 0 := by unfold chord at *;linarith
    have hb : 0 < chord (-x) (-y) b := by unfold chord at *;linarith
    have eq : rootTime (-x) (-y) = rootTime x y := by
      unfold rootTime
      rw [show -x - -y = -(x-y) by ring,neg_div_neg_eq]
    exact g (eq ▸ chord_root ab ha hb)
  exact Or.inr ⟨n.le,le_of_not_gt fun h => g (chord_root ab n h)⟩

theorem bracket_times (x y : M → ℝ) {t : ℝ} (n : 0 ≤ t) (h : t ≤ 1) :
    ∃ a ∈ splitTimes x y, ∃ b ∈ splitTimes x y,
      0 ≤ a ∧ a ≤ t ∧ t ≤ b ∧ b ≤ 1 ∧
      ∀ m, (0 ≤ chord (x m) (y m) a ∧ 0 ≤ chord (x m) (y m) b) ∨
        (chord (x m) (y m) a ≤ 0 ∧ chord (x m) (y m) b ≤ 0) := by
  let L := (splitTimes x y).filter fun z => z ≤ t
  let R := (splitTimes x y).filter fun z => t ≤ z
  have z : 0 ∈ L := mem_filter.mpr ⟨by simp [splitTimes],n⟩
  have o : 1 ∈ R := mem_filter.mpr ⟨by simp [splitTimes],h⟩
  obtain ⟨a,ha,last⟩ := exists_max_image L id ⟨0,z⟩
  obtain ⟨b,hb,first⟩ := exists_min_image R id ⟨1,o⟩
  obtain ⟨sa,at'⟩ := mem_filter.mp ha
  obtain ⟨sb,tb⟩ := mem_filter.mp hb
  refine ⟨a,sa,b,sb,last 0 z,at',tb,first 1 o,?_⟩
  intro m
  apply chord_agrees (at'.trans tb)
  rintro ⟨l,r⟩
  have p : rootTime (x m) (y m) ∈ splitTimes x y :=
    mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨m,mem_univ _,rfl⟩))
  rcases le_total (rootTime (x m) (y m)) t with q|q
  · exact not_le.mpr l (last _ (mem_filter.mpr ⟨p,q⟩))
  exact not_le.mpr r (first _ (mem_filter.mpr ⟨p,q⟩))

/-- Two affine objectives on a bounded box. Between consecutive changes of a
coordinate's preferred endpoint a common corner minimizes both endpoint costs. -/
theorem knots_control (l h x y : M → ℝ) (f g : (M → ℝ) → ℝ)
    (df : ∀ p q, f p - f q = ∑ i, x i*(p i - q i))
    (dg : ∀ p q, g p - g q = ∑ i, y i*(p i - q i)) (e : ℝ)
    (sample : ∀ t ∈ splitTimes x y, 0 ≤ t → t ≤ 1 → ∃ p, Between l h p ∧ chord (f p) (g p) t ≤ e)
    (t : ℝ) (n : 0 ≤ t) (u : t ≤ 1) :
    ∃ p, Between l h p ∧ chord (f p) (g p) t ≤ e := by
  obtain ⟨a,ha,b,hb,lo,at',tb,hi,same⟩ := bracket_times x y n u
  obtain ⟨p,bp,pa⟩ := sample a ha lo (at'.trans u)
  obtain ⟨q,bq,qb⟩ := sample b hb (n.trans tb) hi
  let good := fun i => 0 ≤ chord (x i) (y i) a ∧ 0 ≤ chord (x i) (y i) b
  let r := fun i => if good i then l i else h i
  have box : Between l h r := by
    intro i
    have le := (bp i).1.trans (bp i).2
    unfold r
    split <;> simp [le]
  have best (s : ℝ) (hs : s = a ∨ s = b) (z : M → ℝ) (bz : Between l h z) :
      chord (f r) (g r) s ≤ chord (f z) (g z) s := by
    have step (i) : 0 ≤ chord (x i) (y i) s * (z i-r i) := by
      by_cases gg : good i
      · have nn : 0 ≤ chord (x i) (y i) s := hs.elim (fun h => h ▸ gg.1) (fun h => h ▸ gg.2)
        rw [show r i = l i from ite_eq_left gg]
        exact mul_nonneg nn (sub_nonneg.mpr (bz i).1)
      have neg := (same i).resolve_left gg
      have le : chord (x i) (y i) s ≤ 0 := hs.elim (fun h => h ▸ neg.1) (fun h => h ▸ neg.2)
      rw [show r i = h i from ite_eq_right gg]
      exact mul_nonneg_of_nonpos_of_nonpos le (sub_nonpos.mpr (bz i).2)
    have low : 0 ≤ (1-s)*(f z-f r)+s*(g z-g r) := by
      rw [df,dg,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_nonneg
      intro i _
      convert step i using 1
      unfold chord
      ring
    unfold chord
    linarith
  exact ⟨r,box,chord_between at' tb ((best a (Or.inl rfl) p bp).trans pa)
    ((best b (Or.inr rfl) q bq).trans qb)⟩

end Seam

#print axioms Seam.chord_between
#print axioms Seam.chord_root
#print axioms Seam.chord_agrees
#print axioms Seam.bracket_times
#print axioms Seam.knots_control
