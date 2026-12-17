import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace PrivateEBQ

def chi : ℝ := (Real.sqrt 5 - 1) / 2

def target : ℝ := (5 - Real.sqrt 5) / 32

def rate : ℝ := (1+chi)/2

theorem chi_bounds : 1/2 ≤ chi ∧ chi ≤ 3/4 ∧ chi^2 = 1 - chi := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg (5:ℝ)
  unfold chi
  constructor
  · nlinarith
  constructor
  · nlinarith
  · linarith

theorem rate_bounds : 3/4 ≤ rate ∧ 5/8 ≤ rate^2 ∧ (1-rate^2)/4 = target := by
  obtain ⟨hl,hu,he⟩ := chi_bounds
  unfold rate
  refine ⟨by linarith, by linarith, ?_⟩
  unfold target chi
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

-- Costs are in excess of the physical reference 7/4.
def bill (n x y u v w z : ℝ) :=
  (2+n*(u^2+v^2)+(2-n)*(w^2+z^2)-2*(x*(u-w)+y*(v-z)))/8

theorem completed (n x y u v w z : ℝ) :
    n*(2-n)*(8*bill n x y u v w z-2) + 2*(x^2+y^2) =
    (2-n)*((n*u-x)^2+(n*v-y)^2) +
    n*(((2-n)*w+x)^2+((2-n)*z+y)^2) := by
  unfold bill
  ring

theorem cost_floor {n x y : ℝ} (hn : 0≤n) (hn' : n≤2)
    (hs : x^2+y^2 ≤ rate^2*n*(2-n)) (u v w z : ℝ) :
    target ≤ bill n x y u v w z := by
  rw [← rate_bounds.2.2]
  rcases eq_or_lt_of_le hn with he|hp
  · subst n
    have hx : x=0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg y,sq_nonneg x])
    have hy : y=0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x,sq_nonneg y])
    rw [hx,hy]
    unfold bill
    nlinarith only [sq_nonneg rate, sq_nonneg w,sq_nonneg z]
  rcases eq_or_lt_of_le hn' with he|hq
  · subst n
    have hx : x=0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg y,sq_nonneg x])
    have hy : y=0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x,sq_nonneg y])
    rw [hx,hy]
    unfold bill
    nlinarith only [sq_nonneg rate, sq_nonneg u,sq_nonneg v]
  have h : 0 ≤ n*(2-n)*(8*bill n x y u v w z-2) + 2*(x^2+y^2) := by
    rw [completed]
    have : 0 < 2-n := by linarith
    positivity
  apply le_of_mul_le_mul_left _ (mul_pos hp (sub_pos.mpr hq))
  linarith only [hs,h]

theorem single_slot {s r : ℝ} (hs : 0≤s) (hr : s≤r) (hu : r≤1) (hc : s≤3/4) :
    s^2 ≤ rate^2*r*(2-r) := by
  have hp : 0 ≤ r*(2-r) := mul_nonneg (by linarith) (by linarith)
  have hq : s*(2-s) ≤ r*(2-r) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0≤2-r-s by linarith)]
  have h : s^2 ≤ 3/5 * (s*(2-s)) := by
    linarith only [mul_nonneg hs (sub_nonneg.mpr hc)]
  linarith only [h,hq,hp,mul_le_mul_of_nonneg_right rate_bounds.2.1 hp]

theorem mixed_slots {s t : ℝ} (hs : 0≤s) (ht : 0≤t) (hp : s≤3/4)
    (hq : t≤3/4) (hr : s+t≤1) : s^2+t^2 ≤ 5/8 := by
  rcases le_total s (1/4) with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤1/4+s by linarith),
                    mul_nonneg (sub_nonneg.mpr hq) (show 0≤3/4+t by linarith)]
  · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hp),
                    mul_nonneg (sub_nonneg.mpr hr) (show 0≤1-s+t by linarith)]

-- The four possibilities: neither slot splits the signs, only one of
-- them does, or both split (same axis versus opposite axes).
def Tally (n x y r t s h : ℝ) : Prop :=
  x^2+y^2=0 ∨
  ((n=r ∨ n=2-r) ∧ x^2+y^2≤s^2) ∨
  ((n=t ∨ n=2-t) ∧ x^2+y^2≤h^2) ∨
  (n=1 ∧ ((x^2+y^2≤(s+h)^2 ∧ s+h≤rate) ∨ x^2+y^2≤s^2+h^2))

theorem slot_lower {n x y r t s h : ℝ}
    (hn : 0≤n) (hn' : n≤2) (hr : r+t=1)
    (hs : 0≤s) (hsr : s≤r) (hsc : s≤3/4)
    (hh : 0≤h) (hht : h≤t) (hhc : h≤3/4)
    (hb : Tally n x y r t s h) (u v w z : ℝ) :
    target ≤ bill n x y u v w z := by
  apply cost_floor hn hn'
  rcases hb with he|⟨he,hx⟩|⟨he,hx⟩|⟨rfl,hx|hx⟩
  · rw [he]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hn) (by linarith)
  · have hi := single_slot hs hsr (by linarith) hsc
    rcases he with rfl|he <;> first | exact hx.trans hi | (rw [he];linarith only [hi,hx])
  · have hi := single_slot hh hht (by linarith) hhc
    rcases he with rfl|he <;> first | exact hx.trans hi | (rw [he];linarith only [hi,hx])
  · have aux : (s+h)^2 ≤ rate^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ rate+(s+h) by
        linarith [rate_bounds.1])]
    linarith only [hx.1,aux]
  · linarith only [hx,mixed_slots hs hh hsc hhc (by linarith),rate_bounds.2.1]

-- Neither a deterministic sign writer nor a constant writer can do better.
inductive Wire where | left | right | plus | minus
open Wire

def counts : Wire → ℝ
  | left => 2
  | right => 0
  | plus | minus => 1

def dir : Wire → ℝ
  | left | right => 0
  | plus => 1
  | minus => -1

def strength (same : Bool) (u v : ℝ) :=
  if same then (u+v)^2 else u^2+v^2

theorem classify {r t s h x y : ℝ}
    (hr : r+t=1) (hs : 0≤s) (hh : 0≤h)
    (same : Bool) (axis : same=true → s+h≤rate)
    (a b : Wire)
    (eq : x^2+y^2 = strength same (dir a*s) (dir b*h)) :
    Tally (counts a*r + counts b*t) x y r t s h := by
  have upper {u v : ℝ} (hu : u^2=s^2) (hv : v^2=h^2)
      (he : x^2+y^2 = strength same u v) :
      Tally (1*r+1*t) x y r t s h := by
    refine Or.inr (Or.inr (Or.inr ⟨by linarith,?_⟩))
    cases same
    · right
      simp only [strength,Bool.false_eq_true, ↓reduceIte] at he
      linarith
    · left
      simp only [strength,↓reduceIte] at he
      have hs' : u=s ∨ u= -s := sq_eq_sq_iff_eq_or_eq_neg.mp hu
      have hh' : v=h ∨ v= -h := sq_eq_sq_iff_eq_or_eq_neg.mp hv
      refine ⟨?_,axis rfl⟩
      rcases hs' with rfl|hu' <;> rcases hh' with rfl|hv' <;> subst_vars <;>
        nlinarith only [he,mul_nonneg hs hh]
  have only0 {n : ℝ} (hn : n=r ∨ n=2-r) (he : x^2+y^2=s^2) :
      Tally n x y r t s h := Or.inr (Or.inl ⟨hn,he.le⟩)
  have only1 {n : ℝ} (hn : n=t ∨ n=2-t) (he : x^2+y^2=h^2) :
      Tally n x y r t s h := Or.inr (Or.inr (Or.inl ⟨hn,he.le⟩))
  cases a <;> cases b <;> simp only [dir,counts] at eq ⊢
  all_goals first
    | exact upper (by ring) (by ring) eq
    | (left; cases same <;> simpa [strength] using eq)
    | (apply only0; first | left;linarith | right;linarith
       cases same <;> simpa [strength] using eq)
    | (apply only1; first | left;linarith | right;linarith
       cases same <;> simpa [strength] using eq)

theorem physical_slot {r t s h x y : ℝ}
    (hr : r+t=1)
    (hs : 0≤s) (hsr : s≤r) (hsc : s≤3/4)
    (hh : 0≤h) (hht : h≤t) (hhc : h≤3/4)
    (same : Bool) (axis : same=true → s+h≤rate)
    (a b : Wire)
    (eq : x^2+y^2 = strength same (dir a*s) (dir b*h)) (u v w z : ℝ) :
    target ≤ bill (counts a*r + counts b*t) x y u v w z := by
  have hw (d : Wire) : 0 ≤ counts d ∧ counts d ≤ 2 := by cases d <;> norm_num [counts]
  have h0 : 0≤r := le_trans hs hsr
  have h1 : 0≤t := le_trans hh hht
  apply slot_lower _ _ hr hs hsr hsc hh hht hhc (classify hr hs hh same axis a b eq)
  · exact add_nonneg (mul_nonneg (hw a).1 h0) (mul_nonneg (hw b).1 h1)
  · linarith only [mul_le_mul_of_nonneg_right (hw a).2 h0,
                    mul_le_mul_of_nonneg_right (hw b).2 h1,hr]

-- A sign-specific charge is averaged over the two questions; r,s are
-- the total and usable mass, not the same normalization as n.
def charge (r s : ℝ) (axis : Bool) (sign u v : ℝ) :=
  (r*(1+u^2+v^2)-2*sign*s*(if axis then v else u))/4

def visit (r s : ℝ) (axis : Bool) (a : Wire) (u v w z : ℝ) :=
  match a with
  | left => (charge r s axis (-1) u v+charge r s axis 1 u v)/2
  | right => (charge r s axis (-1) w z+charge r s axis 1 w z)/2
  | plus => (charge r s axis (-1) w z+charge r s axis 1 u v)/2
  | minus => (charge r s axis (-1) u v+charge r s axis 1 w z)/2

def first (A : Bool) (c : ℝ) := if A then 0 else c
def second (A : Bool) (c : ℝ) := if A then c else 0

theorem visit_bill (r s : ℝ) (axis : Bool) (a : Wire) (u v w z : ℝ) :
    visit r s axis a u v w z =
    (2*r+counts a*r*(u^2+v^2)+(2-counts a)*r*(w^2+z^2)-
      2*(first axis (dir a*s)*(u-w)+second axis (dir a*s)*(v-z)))/8 := by
  cases a <;> cases axis <;> simp only [visit,charge,first,second,dir,counts,
    Bool.false_eq_true, ↓reduceIte] <;> ring

theorem orthogonal (A B : Bool) (d e : ℝ) :
    (first A d+first B e)^2+(second A d+second B e)^2=strength (A==B) d e := by
  cases A <;> cases B <;> simp [first,second,strength]
  ring

theorem realized {r t s h : ℝ} (hr : r+t=1)
    (hs : 0≤s) (hsr : s≤r) (hsc : s≤3/4)
    (hh : 0≤h) (hht : h≤t) (hhc : h≤3/4)
    (A B : Bool) (axis : A=B → s+h≤rate)
    (a b : Wire) (u v w z : ℝ) :
    target ≤ visit r s A a u v w z + visit t h B b u v w z := by
  apply le_trans (physical_slot hr hs hsr hsc hh hht hhc (A==B)
     (fun ha => axis (by simpa using ha)) a b (orthogonal A B (dir a*s) (dir b*h)) u v w z)
  apply le_of_eq
  rw [visit_bill,visit_bill]
  unfold bill
  linear_combination (-(1+w^2+z^2)/4) * hr

-- Physical support in the order 0-,0+,1-,1+,2-,2+. Only the hard device.
inductive Arm where | A | B | C | D | E deriving DecidableEq
open Arm

def isY : Arm → Bool
  | A | B | C => false
  | D | E => true

def hit : Fin 3 → Bool → Arm → ℕ
  | 0, false, A => 1
  | 0, true, B | 0, true, E => 1
  | 1, false, B | 1, false, C | 1, false, D | 1, false, E => 1
  | 1, true, A | 1, true, B | 1, true, D => 1
  | 2, false, A | 2, false, C | 2, false, D => 1
  | 2, true, A | 2, true, C | 2, true, E => 1
  | _, _, _ => 0

theorem merged : ∀ i : Fin 3, i≠0 → ∀ a b, isY a=isY b →
    hit 0 false a+hit 0 true b+hit i false a+hit i true b≤3 := by
  intro i hi a b
  have hu : i=1 ∨ i=2 := (by decide : ∀ k : Fin 3, k≠0 → k=1 ∨ k=2) i hi
  rcases hu with rfl|rfl <;> cases a <;> cases b <;> decide

theorem same_arm : ∀ a,hit 0 false a+hit 0 true a≤1 := by
  intro a
  cases a <;> decide

def pair (k : Fin 3) (u v : ℝ) (a : Arm) :=
  (u*((hit 0 false a : ℝ)+(hit k false a : ℝ))+
   v*((hit 0 true a : ℝ)+(hit k true a : ℝ)))/2

theorem pair_caps {k : Fin 3} (hk : k≠0) {u v : ℝ}
    (hu : 0≤u) (hu' : u≤1) (hv : 0≤v) (hv' : v≤1)
    (a b : Arm) (he : isY a=isY b) :
    pair k u v a+pair k (1-u) (1-v) b ≤ 3/2 := by
  let val (a b : Arm) : ℝ := (hit 0 false a : ℝ)+(hit k false a : ℝ) +
      (hit 0 true b : ℝ)+(hit k true b : ℝ)
  have bound (i j : Arm) (h : isY i=isY j) : val i j ≤ 3 := by
    have hn := merged k hk i j h
    unfold val
    exact_mod_cast (show hit 0 false i+hit k false i+hit 0 true j+hit k true j ≤ 3 by omega)
  have h0 : 0 ≤ 1-u := by linarith
  have h1 : 0 ≤ 1-v := by linarith
  have h00 := mul_le_mul_of_nonneg_left (bound a a rfl) (mul_nonneg hu hv)
  have h01 := mul_le_mul_of_nonneg_left (bound a b he) (mul_nonneg hu h1)
  have h10 := mul_le_mul_of_nonneg_left (bound b a he.symm) (mul_nonneg h0 hv)
  have h11 := mul_le_mul_of_nonneg_left (bound b b rfl) (mul_nonneg h0 h1)
  dsimp only [val] at h00 h01 h10 h11
  unfold pair
  linarith only [h00,h01,h10,h11]

-- Histories 1,2 merged. Slot 0 receives 0-, slot 1 receives 0+.
-- z,w are the probabilities of writing slot 1 from histories 1,2.
-- The following are TWICE the two usable masses.
def lo (a b c z w : ℝ) : Arm → ℝ
  | A => a+b*(1-w)+c*(2-z-w)
  | B => b*(2-z-w)
  | C => b*(1-z)+c*(2-z-w)
  | D => b*(2-z-w)+c*(1-z)
  | E => b*(1-z)+c*(1-w)

def hi (a b c z w : ℝ) : Arm → ℝ
  | A => b*w+c*(z+w)
  | B => a+b*(z+w)
  | C => b*z+c*(z+w)
  | D => b*(z+w)+c*z
  | E => a+b*z+c*w

def from_table (a b c u v z w : ℝ) (i : Arm) :=
    a*(u*hit 0 false i+v*hit 0 true i) +
    b*(z*hit 1 false i+w*hit 1 true i) +
    c*(z*hit 2 false i+w*hit 2 true i)

theorem table_map (a b c z w : ℝ) (i : Arm) :
    lo a b c z w i=from_table a b c 1 0 (1-z) (1-w) i ∧
    hi a b c z w i=from_table a b c 0 1 z w i := by
  cases i <;> norm_num [lo,hi,from_table,hit] <;> constructor! <;> ring

def Caps (a b c z w : ℝ) : Prop :=
  (∀ i, lo a b c z w i ≤ 3/2 ∧ hi a b c z w i ≤ 3/2) ∧
  ∀ i j, isY i=isY j → lo a b c z w i + hi a b c z w j ≤ 1+chi

theorem small_prob {z w : ℝ} (hz : 0≤z) (h' : z≤chi) (hw : 0≤w) (hw' : w≤1) :
    Caps ((1-chi)/2) (1/2) (chi/2) z w := by
  obtain ⟨hlo,hhi,he⟩ := chi_bounds
  have hp : 0≤chi := by linarith
  have hq : 0≤1-chi := by linarith
  have x0 := mul_nonneg hp hz
  have x1 := mul_nonneg hp hw
  have x2 := mul_le_mul_of_nonneg_left h' hp
  have x3 := mul_le_mul_of_nonneg_left hw' hp
  have x4 := mul_le_mul_of_nonneg_left h' hq
  have x5 := mul_nonneg hq hz
  have x6 := mul_le_mul_of_nonneg_left hw' hq
  have x7 := mul_nonneg hq hw
  constructor
  · intro i
    cases i <;> simp only [lo,hi] <;> constructor <;> linarith
  · intro i j h
    cases i <;> cases j <;> simp [isY,lo,hi] at h ⊢ <;> linarith

theorem large_prob {z w : ℝ} (hz : chi≤z) (h' : z≤1) (hw : 0≤w) (hw' : w≤1) :
    Caps (1-chi) 0 chi z w := by
  obtain ⟨hlo,hhi,he⟩ := chi_bounds
  have hp : 0≤chi := by linarith
  have x0 := mul_le_mul_of_nonneg_left hz hp
  have x1 := mul_nonneg hp hw
  have x2 := mul_le_mul_of_nonneg_left h' hp
  have x3 := mul_le_mul_of_nonneg_left hw' hp
  constructor
  · intro i
    cases i <;> simp only [lo,hi] <;> constructor <;> linarith
  · intro i j h
    cases i <;> cases j <;> simp [isY,lo,hi] at h ⊢ <;> linarith

theorem prior {z w : ℝ} (hz : 0≤z) (h' : z≤1) (hw : 0≤w) (hw' : w≤1) :
    ∃ a b c : ℝ, 0≤a ∧ 0≤b ∧ 0≤c ∧ a+b+c=1 ∧ Caps a b c z w := by
  have hl := chi_bounds.1
  have hu := chi_bounds.2.1
  rcases le_total z chi with h|h
  · exact ⟨(1-chi)/2,1/2,chi/2,by linarith,by norm_num,by linarith,
            by ring,small_prob hz h hw hw'⟩
  · exact ⟨1-chi,0,chi,by linarith,by norm_num,by linarith,by ring,
            large_prob h h' hw hw'⟩

-- One fixed prior for every downstream table, never a prior picked after
-- the realized random table. Finite reference populations and finite tables.
theorem same_prior {H Ω : Type} [Fintype H] [Fintype Ω]
    {p : H → ℝ} {v : Ω → ℝ} (risk : H → Ω → ℝ) {R : ℝ}
    (hp : ∀ h,0≤p h) (hv : ∀ i,0≤v i)
    (sp : ∑ h,p h=1) (sv : ∑ i,v i=1)
    (hl : ∀ i,target ≤ ∑ h,p h*risk h i)
    (hu : ∀ h,∑ i,v i*risk h i≤R) : target≤R := by
  calc
    target = ∑ i,v i * target := by rw [← Finset.sum_mul,sv,one_mul]
    _ ≤ ∑ i,v i * ∑ h,p h*risk h i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (hv i)
    _ = ∑ h,p h * ∑ i,v i*risk h i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun i _ => by ring))
    _ ≤ ∑ h,p h * R := Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hu h) (hp h)
    _ = R := by rw [← Finset.sum_mul,sp,one_mul]

theorem shrink (p v : ℝ) :
    1/4 + v^2 - p*v = (1-p^2)/4+(v-p/2)^2 := by ring

theorem matched :
    (1 + chi)/2=rate ∧ (1 + (1-chi*chi))/2=rate ∧
    1/4 + (rate/2)^2 - rate*(rate/2) = target := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold rate
    linarith only [chi_bounds.2.2]
  · rw [←rate_bounds.2.2]
    ring

theorem private_gap : 11/144 + 1/1024 < target ∧ target < 7/64 := by
  unfold target
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg (5:ℝ)
  constructor <;> nlinarith

end PrivateEBQ
end
#print axioms PrivateEBQ.chi_bounds
#print axioms PrivateEBQ.rate_bounds
#print axioms PrivateEBQ.completed
#print axioms PrivateEBQ.cost_floor
#print axioms PrivateEBQ.single_slot
#print axioms PrivateEBQ.mixed_slots
#print axioms PrivateEBQ.slot_lower
#print axioms PrivateEBQ.classify
#print axioms PrivateEBQ.physical_slot
#print axioms PrivateEBQ.visit_bill
#print axioms PrivateEBQ.orthogonal
#print axioms PrivateEBQ.realized
#print axioms PrivateEBQ.merged
#print axioms PrivateEBQ.same_arm
#print axioms PrivateEBQ.pair_caps
#print axioms PrivateEBQ.table_map
#print axioms PrivateEBQ.small_prob
#print axioms PrivateEBQ.large_prob
#print axioms PrivateEBQ.prior
#print axioms PrivateEBQ.same_prior
#print axioms PrivateEBQ.shrink
#print axioms PrivateEBQ.matched
#print axioms PrivateEBQ.private_gap
