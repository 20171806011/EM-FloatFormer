import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Q5: the missing bit is *between* blocks. A deterministic one-bit prefix
partition of the four complete old observations yields a fixed profile.
The post-prefix mode controls reliabilities, not which old values occurred.
-/

noncomputable section
open scoped BigOperators
namespace Q5

def bit (a : Bool) : ℝ := if a then 1 else 0

/- Truth table for the prefix partition in sign order --,-+,+-,++. -/
def x0 (a b c d : Bool) : ℝ := -bit a-bit b+bit c+bit d
def b0 (a b c d : Bool) : ℝ := -bit a+bit b-bit c+bit d

theorem prefix_partition_types (a b c d : Bool) :
    let x:=|x0 a b c d|
    let y:=|b0 a b c d|
    (x=0 ∧ y=0) ∨ (x=2 ∧ y=0) ∨ (x=0 ∧ y=2) ∨ (x=1 ∧ y=1) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [bit,x0,b0]

def diagonalAfterPrefix (r t x y : ℝ) : ℝ := max (r*|y|) (t*|x|)/2

theorem first_axis_profile (r t : ℝ) (ht : 0≤t) :
    diagonalAfterPrefix r t 2 0=t := by
  simp [diagonalAfterPrefix]
  rw [max_eq_right (by linarith)]
  ring

theorem second_axis_profile (r t : ℝ) (hr : 0≤r) :
    diagonalAfterPrefix r t 0 2=r := by
  simp [diagonalAfterPrefix]
  rw [max_eq_left (by linarith)]
  ring

theorem singleton_profile (r t : ℝ) :
    diagonalAfterPrefix r t 1 1=max r t/2 := by
  simp [diagonalAfterPrefix]

theorem mean_balance_identity (r t x y : ℝ) :
    (max (r*|y|) (t*|x|)+max (r*|-y|) (t*|-x|))/4
     = diagonalAfterPrefix r t x y := by
  simp only [abs_neg,diagonalAfterPrefix]
  ring

def avg {ι : Type*} (m : Finset ι) (p r : ι→ℝ) : ℝ := ∑ i ∈ m, p i*r i

theorem mixed_alpha_bound {ι : Type*} (m : Finset ι) (p r t : ι→ℝ)
    (hp : ∀ i ∈ m,0≤p i) (hr : ∀ i ∈ m,0≤r i) (ht : ∀ i ∈ m,0≤t i) :
    avg m p (fun i => max (r i) (t i)/2) ≤ max (avg m p r) (avg m p t) := by
  have H : avg m p (fun i => max (r i) (t i)/2) ≤
      avg m p (fun i => (r i+t i)/2) := by
    unfold avg
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hp i hi)
    apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).2
    exact max_le (by linarith [ht i hi]) (by linarith [hr i hi])
  have he : avg m p (fun i => (r i+t i)/2)=(avg m p r+avg m p t)/2 := by
    unfold avg
    calc
      _ = (∑ i ∈ m, (p i*r i+p i*t i)*(1/2)) := by
        apply Finset.sum_congr rfl
        intro i _; ring
      _ = _ := by
        rw [← Finset.sum_mul,Finset.sum_add_distrib]
        ring
  rw [he] at H
  exact H.trans (by linarith [le_max_left (avg m p r) (avg m p t),
                             le_max_right (avg m p r) (avg m p t)])

theorem arbitrary_one_bit_prefix_diagonal {ι : Type*} (m : Finset ι) (p r t : ι→ℝ)
    (hp : ∀ i ∈ m,0≤p i) (hr : ∀ i ∈ m,0≤r i) (ht : ∀ i ∈ m,0≤t i)
    (a b c d : Bool) :
    avg m p (fun i => diagonalAfterPrefix (r i) (t i) (x0 a b c d) (b0 a b c d))
      ≤ max (avg m p r) (avg m p t) := by
  rcases prefix_partition_types a b c d with h|h|h|h
  · have e : avg m p (fun i => diagonalAfterPrefix (r i) (t i) (x0 a b c d) (b0 a b c d))=0 := by
      simp [avg,diagonalAfterPrefix,h.1,h.2]
    rw [e]
    apply le_trans _ (le_max_left _ _)
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (hp i hi) (hr i hi))
  · have e : avg m p (fun i => diagonalAfterPrefix (r i) (t i) (x0 a b c d) (b0 a b c d)) =
        avg m p t := by
      unfold avg
      apply Finset.sum_congr rfl
      intro i hi; congr 1
      unfold diagonalAfterPrefix
      rw [h.1,h.2]
      simpa [diagonalAfterPrefix] using first_axis_profile (r i) (t i) (ht i hi)
    rw [e]
    exact le_max_right _ _
  · have e : avg m p (fun i => diagonalAfterPrefix (r i) (t i) (x0 a b c d) (b0 a b c d)) =
        avg m p r := by
      unfold avg
      apply Finset.sum_congr rfl
      intro i hi; congr 1
      unfold diagonalAfterPrefix
      rw [h.1,h.2]
      simpa [diagonalAfterPrefix] using second_axis_profile (r i) (t i) (hr i hi)
    rw [e]
    exact le_max_left _ _
  · have e : avg m p (fun i => diagonalAfterPrefix (r i) (t i) (x0 a b c d) (b0 a b c d)) =
        avg m p (fun i => max (r i) (t i)/2) := by
      simp [avg,diagonalAfterPrefix,h.1,h.2]
    rw [e]
    exact mixed_alpha_bound m p r t hp hr ht

theorem prefix_axes_attain (r t : ℝ) (hr : 0≤r) (ht : 0≤t) :
    diagonalAfterPrefix r t (x0 false false true true) (b0 false false true true)=t ∧
    diagonalAfterPrefix r t (x0 false true false true) (b0 false true false true)=r := by
  constructor
  · convert first_axis_profile r t ht using 1; norm_num [bit,x0,b0]
  · convert second_axis_profile r t hr using 1; norm_num [bit,x0,b0]

/- Unnormalized prefix conditional moment bounds for adjacent codewords.
   Weights order --,-+,+-,++. κ is the signed reliability of the unchanged coordinate. -/
theorem tilt_x (a b c d k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hk : |k|≤1) :
    |-a-b+c+d+k*(a-b-c+d)| ≤ a+b+c+d+k*(-a+b-c+d) := by
  have hk0 := (abs_le.mp hk).1
  have hk1 := (abs_le.mp hk).2
  have hm : 0≤1-k := by linarith
  have hp : 0≤1+k := by linarith
  have A := mul_nonneg ha hm
  have B := mul_nonneg hb hp
  have C := mul_nonneg hc hm
  have D := mul_nonneg hd hp
  apply abs_le.mpr
  constructor <;> nlinarith only [A,B,C,D]

theorem tilt_b (a b c d k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hk : |k|≤1) :
    |-a+b-c+d+k*(a-b-c+d)| ≤ a+b+c+d+k*(-a-b+c+d) := by
  have h := tilt_x a c b d k ha hc hb hd hk
  rw [show -a-c+b+d+k*(a-c-b+d) = -a+b-c+d+k*(a-b-c+d) by ring,
      show a+c+b+d+k*(-a+c-b+d) = a+b+c+d+k*(-a-b+c+d) by ring] at h
  exact h

theorem joint_diagonal_cell_score (center u v : ℝ) :
    max ((center+u+v)/4) ((center-u-v)/4)=(center+|u+v|)/4 := by
  by_cases h : 0≤u+v
  · have hp : (center-u-v)/4 ≤ (center+u+v)/4 := by linarith
    rw [max_eq_left hp,abs_of_nonneg h]
    ring
  · have hp : (center+u+v)/4 ≤ (center-u-v)/4 := by linarith
    rw [max_eq_right hp,abs_of_nonpos (le_of_not_ge h)]
    ring

theorem conditional_adjacent_bound (r mass tilt split : ℝ)
    (hr : 0≤r) (he : |split|≤mass+tilt) :
    (mass+tilt+r*|split|)/4 ≤ (1+r)*(mass+tilt)/4 := by
  have h := mul_le_mul_of_nonneg_left he hr
  linarith

theorem two_modes_witness :
    1/2+((max (1/2 : ℝ) 0+max (1/2 : ℝ) 1)/2)/4=11/16 ∧
    1/2+max (1/2 : ℝ) ((0+1)/2)/4=5/8 ∧
    1/4+((max (1/2 : ℝ) 0+max (1/2 : ℝ) 1)/2)/4=7/16 ∧
    1/4+max (1/2 : ℝ) ((0+1)/2)/4=3/8 := by
  norm_num [max_eq_left,max_eq_right]

theorem max_chord (r t : ℝ) (hr : 0≤r) (hr1 : r≤1) (ht : 0≤t) (ht1 : t≤1) :
    max r t≤r+(1-r)*t := by
  have h0 := mul_nonneg (show 0≤1-r by linarith) ht
  have h1 := mul_nonneg hr (show 0≤1-t by linarith)
  apply max_le <;> nlinarith only [h0,h1]

theorem constant_short_gap_cap (r t e : ℝ) (hr : 0≤r) (hr1 : r≤1) (h : e≤r+(1-r)*t) :
    (e-max r t)/4 ≤ 1/16 := by
  have sq := sq_nonneg (r-1/2)
  by_cases hr' : t≤r
  · rw [max_eq_left hr']
    have hd := mul_le_mul_of_nonneg_left hr' (show 0≤1-r by linarith)
    nlinarith only [hd,h,sq]
  · have hr'' := le_of_not_ge hr'
    rw [max_eq_right hr'']
    have hd := mul_le_mul_of_nonneg_left hr'' hr
    nlinarith only [hd,h,sq]

namespace Concrete
def signs : List Bool := [false,true]
def pairs : List (Bool×Bool) := signs.flatMap (fun x => signs.map (fun b => (x,b)))
def cells : List (Bool×Bool×Bool) :=
  signs.flatMap fun s => signs.flatMap fun c => signs.map fun q => (s,c,q)
def maps : List (Bool×Bool×Bool×Bool) :=
  signs.flatMap fun a => signs.flatMap fun b => signs.flatMap fun c => signs.map fun d => (a,b,c,d)

def cut (f : Bool×Bool×Bool×Bool) (x b : Bool) : Bool :=
  if x then if b then f.2.2.2 else f.2.2.1
  else if b then f.2.1 else f.1

def hits (g : Bool×Bool) (x b c q : Bool) : Nat×Nat :=
  let S := if g.1=b then 3 else 1
  let R := if q then if g.2=(x==c) then 4 else 0 else 2
  (S+R,S*R)

def bucket (f : Bool×Bool×Bool×Bool) (g : Bool×Bool) (cell : Bool×Bool×Bool) : Nat×Nat :=
  let hits' := (pairs.filter (fun u => cut f u.1 u.2 == cell.1)).map
    (fun u => hits g u.1 u.2 cell.2.1 cell.2.2)
  ((hits'.map Prod.fst).sum,(hits'.map Prod.snd).sum)

def bestCodes (f : Bool×Bool×Bool×Bool) (g h : Bool×Bool) : Nat×Nat :=
  let pairs' := cells.map fun z =>
    let u := bucket f g z
    let v := bucket f h z
    (max u.1 v.1,max u.2 v.2)
  ((pairs'.map Prod.fst).sum,(pairs'.map Prod.snd).sum)

/- With the four old visible prefixes fair, the two late modes fair, and
   each late visible sign fair, the score denominators are 128 and 256. -/
theorem concrete_upper_for_every_codebook :
    maps.all (fun f => pairs.all (fun g => pairs.all (fun h =>
      let z := bestCodes f g h
      z.1 ≤ 80 && z.2 ≤ 96))) = true := by decide

theorem concrete_attainment :
    bestCodes (false,true,false,true) (true,true) (false,false) = (80,96) := by decide

end Concrete

#print axioms prefix_partition_types
#print axioms first_axis_profile
#print axioms second_axis_profile
#print axioms singleton_profile
#print axioms mean_balance_identity
#print axioms mixed_alpha_bound
#print axioms arbitrary_one_bit_prefix_diagonal
#print axioms prefix_axes_attain
#print axioms tilt_x
#print axioms tilt_b
#print axioms joint_diagonal_cell_score
#print axioms conditional_adjacent_bound
#print axioms two_modes_witness
#print axioms max_chord
#print axioms constant_short_gap_cap
#print axioms Concrete.concrete_upper_for_every_codebook
#print axioms Concrete.concrete_attainment
end Q5
