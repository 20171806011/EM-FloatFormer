import SeamPanel

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {J : Type} [Fintype J]

theorem flat_support (w a : J → ℝ) (n : ∀ j, 0 ≤ w j)
    (b : ∀ j, 0 < w j → a j ≤ 0) (z : ∑ j, w j * a j = 0) :
    ∀ j, 0 < w j → a j = 0 := by
  have le (j : J) (_ : j ∈ univ) : 0 ≤ -(w j*a j) := by
    rcases (n j).eq_or_lt with e|e
    · simp [← e]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos e.le (b j e))
  intro j hj
  have g := single_le_sum le (mem_univ j)
  rw [sum_neg_distrib,z,neg_zero] at g
  exact le_antisymm (b j hj) (nonneg_of_mul_nonneg_right (neg_nonpos.mp g) hj)

theorem centered_side (w a : J → ℝ) (n : ∀ j, 0 ≤ w j) (pos : 0 < ∑ j, w j)
    (z : ∑ j, w j*a j = 0) : ∃ j, 0 < w j ∧ 0 ≤ a j := by
  by_contra! h
  obtain ⟨j,_,p⟩ := (sum_pos_iff_of_nonneg (fun j _ => n j)).mp pos
  exact not_le.mpr (h j p) (flat_support w a n (fun k hk => (h k hk).le) z j p).ge

/-- A point in the planar convex hull is dominated at the same first coordinate by
a chord between two points. This version is translated to a zero weighted mean. -/
theorem centered_chord (w a b : J → ℝ) (n : ∀ j, 0 ≤ w j) (pos : 0 < ∑ j, w j)
    (z : ∑ j, w j*a j = 0) (s : ∑ j, w j*b j = 0) :
    ∃ j k t, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*a j+t*a k = 0 ∧ 0 ≤ (1-t)*b j+t*b k := by
  let T := univ.filter fun j => 0 < w j ∧ 0 < a j
  by_cases nz : T.Nonempty
  · obtain ⟨j,hj,top⟩ := exists_max_image T (fun j => b j / a j) nz
    have p := (mem_filter.mp hj).2.2
    let c := b j / a j
    have g (k) (hk : 0 < w k) (pk : 0 < a k) : b k - c * a k ≤ 0 :=
      sub_nonpos.mpr ((div_le_iff₀ pk).mp (top k (mem_filter.mpr ⟨mem_univ _,hk,pk⟩)))
    have u : ∃ k, a k ≤ 0 ∧ 0 ≤ b k - c * a k := by
      by_contra! h
      have bound (k) (hk : 0 < w k) : b k - c*a k ≤ 0 := by
        rcases le_or_gt (a k) 0 with pk|pk
        · exact (h k pk).le
        exact g k hk pk
      have q : ∑ k, w k*(b k - c*a k) = 0 := by
        simp only [mul_sub,sum_sub_distrib,s]
        have v : ∑ k, w k * (c*a k) = c * ∑ k, w k*a k := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        rw [v,z,mul_zero,sub_zero]
      obtain ⟨k,hk,ak⟩ := centered_side w (fun i => -a i) n pos (by simpa using congrArg Neg.neg z)
      have eq := flat_support w (fun i => b i - c*a i) n bound q k hk
      exact not_le.mpr (h k (neg_nonneg.mp ak)) eq.ge
    obtain ⟨k,hk,hc⟩ := u
    have d : 0 < a j - a k := by linarith
    refine ⟨j,k,a j/(a j-a k),div_nonneg p.le d.le,
      (div_le_one d).mpr (by linarith),?_,?_⟩
    · field_simp
      ring
    · dsimp only [c] at hc
      field_simp at hc ⊢
      linarith
  · obtain ⟨j,hj,h⟩ := centered_side w b n pos s
    have le (k) (hk : 0 < w k) : a k ≤ 0 :=
      le_of_not_gt fun g => nz ⟨k,mem_filter.mpr ⟨mem_univ _,hk,g⟩⟩
    have eq := flat_support w a n le z j hj
    exact ⟨j,j,0,le_rfl,by norm_num,by simp [eq],by simpa using h⟩

theorem zero_mean (w a : J → ℝ) :
    ∑ j, w j*((∑ i, w i)*a j - (∑ i, w i*a i)) = 0 := by
  simp only [mul_sub,sum_sub_distrib]
  have z : ∑ j, w j*((∑ i, w i)*a j) = (∑ i, w i)*(∑ j, w j*a j) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [z,← sum_mul,sub_self]

theorem two_profiles [Nonempty J] (w a b : J → ℝ) (n : ∀ j, 0 ≤ w j) :
    ∃ j k t, 0 ≤ t ∧ t ≤ 1 ∧ ∀ u v e : ℝ, 0 ≤ v →
      (1-t)*(a j*u+b j*v)+t*(a k*u+b k*v) ≤ e →
      ∑ i, w i*(a i*u+b i*v-e) ≤ 0 := by
  let W := ∑ j, w j
  have z : 0 ≤ W := sum_nonneg fun i _ => n i
  rcases z.eq_or_lt with hz|pos
  · let j := Classical.arbitrary J
    refine ⟨j,j,0,le_rfl,by norm_num,?_⟩
    intro u v e _ _
    have all (i) : w i = 0 :=
      le_antisymm ((single_le_sum (fun k _ => n k) (mem_univ i)).trans hz.ge) (n i)
    simp [all]
  obtain ⟨j,k,t,l,h,x,y⟩ := centered_chord w _ _ n pos (zero_mean w a) (zero_mean w b)
  refine ⟨j,k,t,l,h,?_⟩
  intro u v e nn bound
  have eq : (∑ i, w i*(a i*u+b i*v-e)) =
      (∑ i, w i * a i)*u + (∑ i, w i*b i)*v - W*e := by
    unfold W
    rw [sum_mul,sum_mul,sum_mul,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  unfold W at *
  linarith only [mul_le_mul_of_nonneg_left bound z,congrArg (fun q => q*u) x,mul_nonneg y nn]

variable {I X M D : Type} [Fintype X] [Fintype M]

def lineA (A : Kernel I (X × Bool) D) (j : Panel I X) := signedLine A j.1 1 0 j.2
def lineB (A : Kernel I (X × Bool) D) (j : Panel I X) := signedLine A j.1 0 1 j.2

theorem planar_line (A : Kernel I (X × Bool) D) (j : Panel I X) (u v : ℝ) :
    signedLine A j.1 u v j.2 = lineA A j * u + lineB A j * v := by
  simp only [lineA,lineB,signedLine,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold deltaBit
  split <;> ring

def TwoLines (A : Kernel I (X × Bool) D) (F : Channel Bool M) (e : ℝ) :=
  ∀ j k : Panel I X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∃ p, Between (floorBit A F) (roofBit A F) p ∧
      (1-t)*bitLines A F p j+t*bitLines A F p k ≤ e

variable [Fintype I] [Nonempty I]

theorem two_exact (A : Kernel I (X × Bool) D) (ok : ∀ i, A.ok i) (F : Channel Bool M) (e : ℝ) :
    ContextMargin (freeGate X Bool D) (decoded A F Set.univ) {A} e ↔ TwoLines A F e := by
  constructor
  · intro h j k t n b
    obtain ⟨p,g,le⟩ := (binary_box A ok F e).mp h
    have ly := (lines_exact A F p g e).mp le
    exact ⟨p,g,by nlinarith only [mul_le_mul_of_nonneg_left (ly j) (sub_nonneg.mpr b),
      mul_le_mul_of_nonneg_left (ly k) n]⟩
  intro tests
  apply (panel_exact A ok F e).mpr
  intro w nn
  obtain ⟨j,k,t,n,b,c⟩ := two_profiles w (lineA A) (lineB A) nn
  obtain ⟨p,h,g⟩ := tests j k t n b
  obtain ⟨G,hg,rfl⟩ := channel_from_box h
  refine ⟨G,hg,?_⟩
  have nv : 0 ≤ miss (F.p true) (probOne G) := sum_nonneg fun i _ =>
    mul_nonneg (F.nn _ _) (sub_nonneg.mpr (probOne_le G i))
  simp only [flag_diff,bitLines,planar_line] at g ⊢
  exact c _ _ _ nv g

end Seam

#print axioms Seam.flat_support
#print axioms Seam.centered_side
#print axioms Seam.centered_chord
#print axioms Seam.zero_mean
#print axioms Seam.two_profiles
#print axioms Seam.planar_line
#print axioms Seam.two_exact
