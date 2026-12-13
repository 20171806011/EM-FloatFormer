import Residues
noncomputable section
namespace Reference

variable {w u v a b ρ : ℝ} {z z' : XY} {K : ℕ}

theorem coeff (h : Cal w) (r : Bool) : 0 ≤ coord w r ∧ coord w r ≤ 1 := by
  obtain ⟨p,q⟩ := h
  cases r <;> simp only [coord,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith

theorem mix_le (h : 0 ≤ w ∧ w ≤ 1) (x : |a| ≤ ρ) (y : |b| ≤ ρ) :
    |w*a+(1-w)*b| ≤ ρ := by
  calc
    _ ≤ |w*a|+|(1-w)*b| := abs_add_le _ _
    _ = w*|a|+(1-w)*|b| := by
      rw [abs_mul,abs_mul,abs_of_nonneg h.1,abs_of_nonneg (sub_nonneg.mpr h.2)]
    _ ≤ w*ρ+(1-w)*ρ := add_le_add (mul_le_mul_of_nonneg_left x h.1)
      (mul_le_mul_of_nonneg_left y (sub_nonneg.mpr h.2))
    _ = ρ := by ring

theorem projected (h : Cal w) (e : Close z z' ρ) (r s : Bool) :
    |linear w r s z-linear w r s z'| ≤ ρ := by
  have a : |orient s z-orient s z'| ≤ ρ := by
    cases s
    · exact e.2
    change |1-z.2-(1-z'.2)| ≤ ρ
    rw [show 1-z.2-(1-z'.2)=-(z.2-z'.2) by ring,abs_neg]; exact e.2
  unfold linear
  convert mix_le (coeff h r) e.1 a using 2
  ring

theorem invert (h : Cal w) (p : |u-1/2| ≤ 1/4) (q : |v-1/2| ≤ 1/4) :
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
    coordinate w false (x,y)=u ∧ coordinate w true (x,y)=v := by
  let d := w^2+(1-w)^2
  have large : 1/2 ≤ d := by unfold d; nlinarith [sq_nonneg (w-1/2)]
  have dp : 0 < d := by linarith
  have bound (t : ℝ) (b : |t| ≤ 1/4) :
      0 ≤ 1/2+t/d ∧ 1/2+t/d ≤ 1 := by
    obtain ⟨i,j⟩ := abs_le.mp b
    constructor <;> field_simp <;> linarith
  let m := w*(u-1/2)+(1-w)*(v-1/2)
  let n := (1-w)*(u-1/2)+w*(-(v-1/2))
  obtain ⟨a,b⟩ := bound m (mix_le (coeff h false) p q)
  obtain ⟨c,e⟩ := bound n (by
    have t := mix_le (coeff h false) (show |-(v-1/2)| ≤ 1/4 by rwa [abs_neg]) p
    unfold n; rw [add_comm]; exact t)
  refine ⟨_,_,a,b,c,e,?_⟩
  constructor <;> simp only [coordinate,linear,orient,coord,Bool.false_eq_true,ite_false,ite_true]
    <;> field_simp <;> unfold m n d <;> ring

def lane (w : ℝ) (k : Fin K) : Fin 16 :=
  ⟨⌊16*frac w k.val⌋₊,by
    have := (frac_range w k.val).2
    rw [Nat.floor_lt (by have := (frac_range w k.val).1; positivity)]
    push_cast; linarith⟩

def base (w : ℝ) (k : Fin K) : Fin K :=
  Classical.choose (show ∃ l : Fin K, lane w l = lane w k from ⟨k,rfl⟩)

theorem base_lane (w : ℝ) (k : Fin K) : lane w (base w k) = lane w k :=
  Classical.choose_spec (show ∃ l : Fin K, lane w l = lane w k from ⟨k,rfl⟩)

theorem same_base {k l : Fin K} (h : lane w k = lane w l) : base w k = base w l := by
  unfold base
  simp only [h]

def line (w : ℝ) (k : Fin K) (r : Bool) := target w k.val (base w k).val r

theorem central (w : ℝ) (k : Fin K) (r : Bool) (p : 0 < ρ) (q : ρ ≤ 1/32) :
    |line w k r+ρ/4-1/2| ≤ 1/4 := by
  have bound (i : Fin K) : ((lane w i).val:ℝ) ≤ 16*frac w i.val ∧
      16*frac w i.val < (lane w i).val+1 :=
    ⟨Nat.floor_le (by have := (frac_range w i.val).1; positivity),Nat.lt_floor_add_one _⟩
  obtain ⟨a,b⟩ := bound k
  obtain ⟨c,d⟩ := bound (base w k)
  rw [base_lane] at c d
  cases r <;> simp only [line,target,cut,Bool.false_eq_true,ite_false,ite_true]
    <;> rw [abs_le] <;> constructor <;> linarith

def Near (w ρ : ℝ) (k : Fin K) (r : Bool) (a : Word) :=
  line w k r+ρ/8 ≤ coordinate w r (state a) ∧
  coordinate w r (state a) ≤ line w k r+3*ρ/8

theorem place (h : Cal w) (p : 0 < ρ) (q : ρ ≤ 1/32) (k l : Fin K) :
    ∃ a, Near w ρ k false a ∧ Near w ρ l true a := by
  obtain ⟨x,y,f,g,i,j,b,c⟩ := invert h (central w k false p q) (central w l true p q)
  obtain ⟨u,e⟩ := dense f g i j (show 0 < ρ/8 by positivity)
  have m (r : Bool) : |coordinate w r (state u)-coordinate w r (x,y)| ≤ ρ/8 :=
    projected h e r r
  obtain ⟨a,d⟩ := abs_le.mp (m false)
  obtain ⟨t,n⟩ := abs_le.mp (m true)
  refine ⟨u,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

end Reference

#print axioms Reference.coeff
#print axioms Reference.mix_le
#print axioms Reference.projected
#print axioms Reference.invert
#print axioms Reference.base_lane
#print axioms Reference.same_base
#print axioms Reference.central
#print axioms Reference.place
