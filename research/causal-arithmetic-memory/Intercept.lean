import Arrangement
import Packing
noncomputable section
namespace Reference

variable {w : ℝ} {z z' : XY}

def scale (a : Word) := 2^a.length
def unit (b : Bool) : ℤ := if b then 1 else 0

theorem nat_bit (b : Bool) : 0 ≤ unit b ∧ unit b ≤ 1 ∧ (unit b:ℝ)=bit b := by
  cases b <;> norm_num [bit,unit]

theorem growing (v : Word) : 0 < scale v := by unfold scale; positivity

theorem digits (v : Word) :
    ∃ (s : Bool) (i j : ℤ), 0 ≤ i ∧ i < scale v ∧ 0 ≤ j ∧ j < scale v ∧
    ∀ x, drive x v = ((x.1+i)/scale v,(orient s x+j)/scale v) := by
  induction v with
  | nil => exact ⟨false,0,0,le_rfl,by decide,le_rfl,by decide,fun z => by simp [drive,orient,scale]⟩
  | cons o a ih =>
    obtain ⟨s,i,j,il,iu,jl,ju,e⟩ := ih
    have p : (0:ℝ) < scale a := by exact_mod_cast growing a
    have m : scale (o::a) = 2*scale a := by simp [scale,pow_succ,mul_comm]
    obtain ⟨_,_,u⟩ := nat_bit o.1
    obtain ⟨_,_,v⟩ := nat_bit o.2
    have q (b : Bool) : 0 ≤ unit b*scale a ∧ unit b*scale a ≤ (scale a:ℤ) := by
      cases b <;> simp [unit]
    have t := q o.1
    have k := q o.2
    rw [m]
    refine ⟨!s,i+unit o.1*scale a,(scale a:ℤ)-1-j+unit o.2*scale a,by omega,by omega,
      by omega,by omega,?_⟩
    intro x
    have b : orient (!s) x=1-orient s x := by cases s <;> simp [orient]
    rw [drive,e,step,b]
    push_cast
    rw [u,v]
    apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem interior (h : Cal w) (e : Inside z) (r s : Bool) :
    0 < linear w r s z ∧ linear w r s z < 1 := by
  obtain ⟨a,b,c,d⟩ := e
  have t : 0 < orient s z ∧ orient s z < 1 := by
    cases s
    · exact ⟨c,d⟩
    exact ⟨sub_pos.mpr d,sub_lt_self _ c⟩
  obtain ⟨p,q⟩ := coeff h r
  have l := sub_nonneg.mpr q
  by_cases f : coord w r=0
  · simpa [linear,f] using t
  have u := lt_of_le_of_ne p (Ne.symm f)
  unfold linear
  exact ⟨add_pos_of_pos_of_nonneg (mul_pos u a) (mul_nonneg l t.1.le),
    by linarith [mul_lt_mul_of_pos_left b u,mul_le_mul_of_nonneg_left t.2.le l]⟩

def test (w : ℝ) (r s : Bool) (t : ℝ) (x : XY) := linear w r s x-t

theorem test_aff (w : ℝ) (r s : Bool) (t : ℝ) : Aff (test w r s t) := by
  cases s
  · exact ⟨coord w r,1-coord w r,-t,fun _ => by simp [test,linear,orient,sub_eq_add_neg]⟩
  exact ⟨coord w r,coord w r-1,1-coord w r-t,fun _ => by simp [test,linear,orient]; ring⟩

theorem intercept (w : ℝ) (v : Word) (r q : Bool) :
    ∃ (s : Bool) (k m : ℤ) (t : ℝ),
      -(scale v:ℤ) ≤ k ∧ k ≤ scale v ∧ 3*t=m-3*coord w r*k ∧
      ∀ x, answer w (drive x v) r q = sign (test w r s t x) := by
  obtain ⟨s,i,j,a,b,c,d,e⟩ := digits v
  have p : (0:ℝ) < scale v := by exact_mod_cast growing v
  let t := (scale v:ℝ)*threshold q-j-coord w r*((i:ℝ)-j)
  refine ⟨s,i-j,(scale v:ℤ)*(1+unit q)-3*j,t,by omega,by omega,?_,?_⟩
  · unfold t
    cases q <;> simp [unit,threshold] <;> ring
  intro x
  rw [e,answer,act,sign,readAt]
  simp only [linear,orient,Bool.false_eq_true,ite_false,test,t]
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    apply decide_eq_decide.mpr <;> field_simp <;> constructor <;> intro h <;> linarith

def MatchAt (w : ℝ) (x y : XY) (v : Word) := answer w (drive x v)=answer w (drive y v)

theorem suffices_active (h : Cal w) (a : Inside z) (b : Inside z') (v : Word)
    (u : ∀ r s k m t, -(scale v:ℤ) ≤ k → k ≤ (scale v:ℤ) →
      3*t=(m:ℤ)-3*coord w r*k → 0 < t → t < 1 →
      sign (test w r s t z)=sign (test w r s t z')) : MatchAt w z z' v := by
  funext r q
  obtain ⟨s,k,m,t,i,j,e,f⟩ := intercept w v r q
  rw [f,f]
  obtain ⟨x,y⟩ := interior h a r s
  obtain ⟨x',y'⟩ := interior h b r s
  rcases lt_or_ge 0 t with p|p
  · rcases lt_or_ge t 1 with l|l
    · exact u r s k m t i j e p l
    rw [sign,sign,test,test,decide_eq_false (by linarith),decide_eq_false (by linarith)]
  rw [sign,sign,test,test,decide_eq_true (by linarith),decide_eq_true (by linarith)]

end Reference

#print axioms Reference.nat_bit
#print axioms Reference.growing
#print axioms Reference.digits
#print axioms Reference.interior
#print axioms Reference.test_aff
#print axioms Reference.intercept
#print axioms Reference.suffices_active
