import SeamKernel

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {M : Type} [Fintype M]

def massDot (f g : M → ℝ) := ∑ i, f i * g i
def miss (b g : M → ℝ) := ∑ i, b i * (1-g i)
def Between (l h g : M → ℝ) := ∀ i, l i ≤ g i ∧ g i ≤ h i

omit [Fintype M] in
def codeBlend (p q : M → ℝ) (t : ℝ) := fun i => (1-t) * p i + t * q i

theorem dot_le {f p q : M → ℝ} (nn : ∀ i, 0 ≤ f i) (le : ∀ i, p i ≤ q i) :
    massDot f p ≤ massDot f q :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (nn i)

theorem dot_segment (w p q : M → ℝ) (t : ℝ) :
    massDot w (codeBlend p q t) = (1-t)*massDot w p + t*massDot w q := by
  simp only [codeBlend,massDot,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem miss_segment (w p q : M → ℝ) (t : ℝ) :
    miss w (codeBlend p q t) = (1-t)*miss w p + t*miss w q := by
  simp only [codeBlend,miss,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype M] in
theorem segment_box {l h p q : M → ℝ} {t : ℝ} (a : Between l h p) (b : Between l h q)
    (n : 0 ≤ t) (u : t ≤ 1) : Between l h (codeBlend p q t) := by
  intro i
  constructor
  · unfold codeBlend
    nlinarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (a i).1),
      mul_nonneg n (sub_nonneg.mpr (b i).1)]
  · unfold codeBlend
    nlinarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (a i).2),
      mul_nonneg n (sub_nonneg.mpr (b i).2)]

variable [LinearOrder M]

def priorStep (l h : M → ℝ) (k : M) := fun i => if i < k then h i else l i
def postStep (l h : M → ℝ) (k : M) := fun i => if i ≤ k then h i else l i

omit [Fintype M] in
theorem step_box (l h : M → ℝ) (k : M) (le : ∀ i, l i ≤ h i) :
    Between l h (priorStep l h k) ∧ Between l h (postStep l h k) := by
  constructor <;> intro i
  · unfold priorStep
    split <;> simp [le i]
  · unfold postStep
    split <;> simp [le i]

theorem step_gain (l h w : M → ℝ) (k : M) :
    massDot w (postStep l h k) - massDot w (priorStep l h k) = w k * (h k - l k) := by
  unfold massDot
  rw [← sum_sub_distrib, sum_eq_single k]
  · simp [priorStep,postStep,mul_sub]
  · intro i _ ne
    rcases lt_or_gt_of_ne ne with e|e
    · simp [priorStep,postStep,e,e.le]
    simp [priorStep,postStep,not_lt.mpr e.le,not_le.mpr e]
  · simp

theorem straddle [Nonempty M] (l h w : M → ℝ) (s : ℝ)
    (below : massDot w l < s) (above : s ≤ massDot w h) :
    ∃ k, massDot w (priorStep l h k) < s ∧ s ≤ massDot w (postStep l h k) := by
  let T := univ.filter fun k => s ≤ massDot w (postStep l h k)
  obtain ⟨j,_,top⟩ := exists_max_image univ (id : M → M) univ_nonempty
  have sat : postStep l h j = h := by
    funext i
    exact ite_eq_left (show i ≤ j from top i (mem_univ i))
  have tj : j ∈ T := mem_filter.mpr ⟨mem_univ _,by rw [sat];exact above⟩
  obtain ⟨k,hk,mn⟩ := exists_min_image T id ⟨j,tj⟩
  refine ⟨k,?_,(mem_filter.mp hk).2⟩
  let S := univ.filter fun i => i < k
  by_cases nz : S.Nonempty
  · obtain ⟨i,hi,prev⟩ := exists_max_image S id nz
    have ik : i < k := (mem_filter.mp hi).2
    have eq : priorStep l h k = postStep l h i := by
      funext a
      have aux : a < k ↔ a ≤ i := ⟨fun e => prev a (mem_filter.mpr ⟨mem_univ _,e⟩),
        fun e => e.trans_lt ik⟩
      simp only [priorStep,postStep,aux]
    rw [eq]
    exact lt_of_not_ge fun g => not_le.mpr ik (mn i (mem_filter.mpr ⟨mem_univ _,g⟩))
  · have eq : priorStep l h k = l := by
      funext i
      exact ite_eq_right (fun e => nz ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
    rw [eq]
    exact below

def pivotRule (l h : M → ℝ) (k : M) (t : ℝ) :=
  codeBlend (priorStep l h k) (postStep l h k) t

def OrderedOdds (a b : M → ℝ) := ∀ i j, i < j → a i * b j ≤ a j * b i

theorem crossing [Nonempty M] (l h w : M → ℝ) (s : ℝ)
    (le : ∀ i, l i ≤ h i) (below : massDot w l < s) (above : s ≤ massDot w h) :
    ∃ k t, 0 < w k ∧ 0 ≤ t ∧ t ≤ 1 ∧ massDot w (pivotRule l h k t) = s := by
  obtain ⟨k,lo,hi⟩ := straddle l h w s below above
  let u := massDot w (priorStep l h k)
  let v := massDot w (postStep l h k)
  have dv : 0 < v-u := sub_pos.mpr (lo.trans_le hi)
  refine ⟨k,(s-u)/(v-u),?_,div_nonneg (sub_nonneg.mpr lo.le) dv.le,
    (div_le_one dv).mpr (sub_le_sub_right hi u),?_⟩
  · apply lt_of_not_ge
    intro z
    have bad := mul_nonpos_of_nonpos_of_nonneg z (sub_nonneg.mpr (le k))
    rw [← step_gain] at bad
    exact not_le.mpr dv bad
  · rw [pivotRule,dot_segment]
    change (1-(s-u)/(v-u))*u+(s-u)/(v-u)*v=s
    field_simp
    ring

omit [Fintype M] in
theorem pivot_prior {i k : M} (l h : M → ℝ) (t : ℝ) (lt : i < k) :
    pivotRule l h k t i = h i := by
  simp only [pivotRule,codeBlend,priorStep,postStep,ite_eq_left lt,ite_eq_left lt.le]
  ring

omit [Fintype M] in
theorem pivot_post {i k : M} (l h : M → ℝ) (t : ℝ) (lt : k < i) :
    pivotRule l h k t i = l i := by
  simp only [pivotRule,codeBlend,priorStep,postStep,ite_eq_right (not_lt.mpr lt.le),
    ite_eq_right (not_le.mpr lt)]
  ring

theorem supporting_line {a b l h p : M → ℝ} (sorted : OrderedOdds a b) (hp : Between l h p)
    (k : M) (t : ℝ) :
    0 ≤ b k * (massDot a p - massDot a (pivotRule l h k t)) +
      a k * (miss b p - miss b (pivotRule l h k t)) := by
  simp only [massDot,miss,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  apply sum_nonneg
  intro i _
  rcases lt_trichotomy i k with e|e|e
  · rw [pivot_prior _ _ _ e]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (sorted i k e)) (sub_nonneg.mpr (hp i).2)]
  · subst i
    exact le_of_eq (by ring)
  · rw [pivot_post _ _ _ e]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (sorted k i e)) (sub_nonneg.mpr (hp i).1)]

omit [LinearOrder M] in
theorem radial_relation (a b p q : M → ℝ)
    (eq : massDot (fun i => miss b p * a i + massDot a p * b i) q =
          massDot (fun i => miss b p * a i + massDot a p * b i) p) :
    miss b p * massDot a q = massDot a p * miss b q := by
  have val (r : M → ℝ) :
      massDot (fun i => miss b p * a i + massDot a p * b i) r =
      miss b p * massDot a r + massDot a p * ((∑ i, b i) - miss b r) := by
    conv_rhs => simp only [massDot,miss,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    unfold massDot miss
    exact sum_congr rfl fun _ _ => by ring
  rw [val,val] at eq
  linarith

/-- The left endpoint obtained by raising only the rows invisible to source 0. -/
def leftEnd (a l h : M → ℝ) := fun i => if a i = 0 then h i else l i

omit [LinearOrder M] in
theorem zero_end {a b l h p : M → ℝ} (pa : ∀ i, 0 ≤ a i) (pb : ∀ i, 0 ≤ b i)
    (nn : ∀ i, 0 ≤ l i) (hp : Between l h p) (z : massDot a p = 0) :
    Between l h (leftEnd a l h) ∧ massDot a (leftEnd a l h) = 0 ∧
      miss b (leftEnd a l h) ≤ miss b p := by
  have le (i) : l i ≤ h i := (hp i).1.trans (hp i).2
  have g (i) : a i = 0 ∨ p i = 0 := by
    have hi : a i * p i ≤ massDot a p :=
      single_le_sum (f := fun j => a j * p j)
        (fun j _ => mul_nonneg (pa j) ((nn j).trans (hp j).1)) (mem_univ i)
    rw [z] at hi
    exact mul_eq_zero.mp (le_antisymm hi (mul_nonneg (pa i) ((nn i).trans (hp i).1)))
  have eq (i) (h₀ : a i ≠ 0) : p i = l i :=
    le_antisymm (by rw [(g i).resolve_left h₀];exact nn i) (hp i).1
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold leftEnd
    split <;> simp [le i]
  · rw [← z]
    apply sum_congr rfl
    intro i _
    by_cases t : a i = 0
    · simp [t]
    simp [leftEnd,t,eq i t]
  · apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (pb i)
    apply sub_le_sub_left
    by_cases t : a i = 0
    · simp [leftEnd,t,(hp i).2]
    simp [leftEnd,t,eq i t]

def Sweep (a l h q : M → ℝ) : Prop :=
  q = l ∨ q = leftEnd a l h ∨ ∃ k t, 0 ≤ t ∧ t ≤ 1 ∧ q = pivotRule l h k t

theorem ray_cut [Nonempty M] {a b l h p : M → ℝ}
    (pa : ∀ i, 0 ≤ a i) (pb : ∀ i, 0 ≤ b i)
    (nn : ∀ i, 0 ≤ l i) (hp : Between l h p) (hi : ∀ i, h i ≤ 1)
    (sorted : OrderedOdds a b) :
    ∃ q, Sweep a l h q ∧ Between l h q ∧ massDot a q ≤ massDot a p ∧
      miss b p * massDot a q = massDot a p * miss b q ∧ miss b q ≤ miss b p := by
  have le (i) : l i ≤ h i := (hp i).1.trans (hp i).2
  have u : 0 ≤ massDot a p := sum_nonneg fun i _ => mul_nonneg (pa i) ((nn i).trans (hp i).1)
  have v : 0 ≤ miss b p :=
    sum_nonneg fun i _ => mul_nonneg (pb i) (sub_nonneg.mpr ((hp i).2.trans (hi i)))
  rcases u.eq_or_lt with z|pos
  · obtain ⟨box,e,g⟩ := zero_end pa pb nn hp z.symm
    exact ⟨_,Or.inr (Or.inl rfl),box,e.le.trans u,by rw [← z,e,mul_zero,zero_mul],g⟩
  let w := fun i => miss b p * a i + massDot a p * b i
  have wn (i) : 0 ≤ w i := add_nonneg (mul_nonneg v (pa i)) (mul_nonneg u (pb i))
  have low : massDot w l ≤ massDot w p := dot_le wn (fun i => (hp i).1)
  rcases low.eq_or_lt with eq|lt
  · have rel := radial_relation a b p l eq
    have s := dot_le pa (p := l) (q := p) (fun i => (hp i).1)
    refine ⟨l,Or.inl rfl,fun i => ⟨le_rfl,le i⟩,s,rel,?_⟩
    apply le_of_mul_le_mul_left _ pos
    rw [← rel,mul_comm (massDot a p)]
    exact mul_le_mul_of_nonneg_left s v
  obtain ⟨k,t,wk,n,m,matchW⟩ := crossing l h w (massDot w p) le lt
      (dot_le wn (fun i => (hp i).2))
  let q := pivotRule l h k t
  have rel : miss b p * massDot a q = massDot a p * miss b q :=
    radial_relation a b p q matchW
  have box := step_box l h k le
  have sep : 0 ≤ b k * (massDot a p - massDot a q) + a k * (miss b p - miss b q) :=
    supporting_line sorted hp k t
  have s : massDot a q ≤ massDot a p := by
    apply le_of_mul_le_mul_left _ wk
    dsimp only [w]
    nlinarith only [mul_nonneg u sep,congrArg (fun z => a k*z) rel]
  refine ⟨q,Or.inr (Or.inr ⟨k,t,n,m,rfl⟩),segment_box box.1 box.2 n m,s,rel,?_⟩
  apply le_of_mul_le_mul_left _ pos
  rw [← rel,mul_comm (massDot a p)]
  exact mul_le_mul_of_nonneg_left s v

theorem ray_witness [Nonempty M] {a b l h p : M → ℝ}
    (pa : ∀ i, 0 ≤ a i) (pb : ∀ i, 0 ≤ b i)
    (nn : ∀ i, 0 ≤ l i) (hp : Between l h p) (hi : ∀ i, h i ≤ 1)
    (sorted : OrderedOdds a b) :
    ∃ q, Sweep a l h q ∧ Between l h q ∧ ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      massDot a q = c * massDot a p ∧ miss b q = c * miss b p := by
  obtain ⟨q,sweep,box,le,rel,le'⟩ := ray_cut pa pb nn hp hi sorted
  have n : 0 ≤ massDot a q := sum_nonneg fun i _ => mul_nonneg (pa i) ((nn i).trans (box i).1)
  have m : 0 ≤ miss b q :=
    sum_nonneg fun i _ => mul_nonneg (pb i) (sub_nonneg.mpr ((box i).2.trans (hi i)))
  refine ⟨q,sweep,box,?_⟩
  rcases (n.trans le).eq_or_lt with z|pos
  · have g : massDot a q = 0 := le_antisymm (le.trans z.ge) n
    rcases (m.trans le').eq_or_lt with z'|pos'
    · have f : miss b q = 0 := le_antisymm (le'.trans z'.ge) m
      exact ⟨0,le_rfl,by norm_num,by rw [g,zero_mul],by rw [f,zero_mul]⟩
    exact ⟨miss b q/miss b p,div_nonneg m pos'.le,(div_le_one pos').mpr le',
      by rw [g,← z,mul_zero],(div_mul_cancel₀ _ pos'.ne').symm⟩
  refine ⟨massDot a q/massDot a p,div_nonneg n pos.le,(div_le_one pos).mpr le,
    (div_mul_cancel₀ _ pos.ne').symm,?_⟩
  field_simp
  linarith

end Seam

#print axioms Seam.dot_le
#print axioms Seam.dot_segment
#print axioms Seam.miss_segment
#print axioms Seam.segment_box
#print axioms Seam.step_box
#print axioms Seam.step_gain
#print axioms Seam.straddle
#print axioms Seam.crossing
#print axioms Seam.pivot_prior
#print axioms Seam.pivot_post
#print axioms Seam.supporting_line
#print axioms Seam.radial_relation
#print axioms Seam.zero_end
#print axioms Seam.ray_cut
#print axioms Seam.ray_witness
