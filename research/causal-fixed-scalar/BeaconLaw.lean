import Columns
namespace Beacon
open Rolling

variable {r k d a i j : Nat}

structure Fit (r k d : Nat) : Prop extends Size r k d where
  matchCols : d=2*(k*r)+2

theorem long (s : Fit r k d) : 3≤k*r := by
  have := s.matchCols
  have := big s.toSize
  omega

theorem npos (s : Fit r k d) : 0<k*r := Nat.lt_of_lt_of_le (by decide) (long s)

abbrev Rule := Nat → Nat → Nat
def track (A : Rule) : Word → Nat
  | [] => 0
  | a::w => A (track A w) a

def mix (r k d x a : Nat) := turn r (x/d^(k-1)) ^^^ a
def hx (r k d : Nat) : Rule := fun x a => Xstep d k x (mix r k d x a)
def hy (r k : Nat) : Rule := fun y a => turn (k*r) y ^^^ col (k*r) a

theorem mix_bound (s : Fit r k d) (x : Nat) (h : a<d) : mix r k d x a <d := by
  rw [s.radix] at h ⊢
  exact Nat.xor_lt_two_pow (turn_bounded (by have := s.bits; omega) _) h

theorem unmix (r k d x a : Nat) : mix r k d x (mix r k d x a)=a := xor_cancel _ _

theorem both_bounded (s : Fit r k d) {w : Word} (l : Legal d w) :
    track (hx r k d) w<2^(k*r) ∧ track (hy r k) w<2^(k*r) := by
  cases w with
  | nil => exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _⟩
  | cons i w =>
    constructor
    · rw [←radix_exp s.toSize]
      exact (X_change s.toSize (mix_bound s _ l.2) _).1
    · exact Nat.xor_lt_two_pow (turn_bounded (npos s) _) (col_bound s.matchCols l.2)

theorem branching (s : Fit r k d) (x y : Nat) (u : i<d) (v : j<d) :
    (hx r k d x i=hx r k d x j ↔ i=j) ∧ (hy r k y i=hy r k y j ↔ i=j) := by
  constructor
  · refine ⟨fun e => ?_,fun e => by rw [e]⟩
    have eq := (letters s.toSize x 0 (mix_bound s x u) (mix_bound s x v)).1.mp e
    rw [←unmix r k d x i,eq,unmix]
  · refine ⟨fun e => ?_,fun e => by rw [e]⟩
    have h := congrArg (fun z => turn (k*r) y ^^^ z) e
    simp only [hy,xor_cancel] at h
    exact col_unique (long s) s.matchCols u v h

theorem xlow (s : Fit r k d) (x : Nat) (u : i<d) :
    (hx r k d x i).testBit 0 =
    ((turn r (x/d^(k-1))).testBit 0 ^^ i.testBit 0) := by
  have h := mix_bound s x u
  rw [hx,Xstep,s.radix,Nat.testBit_two_pow_mul_add _ (by rwa [s.radix] at h),
    ite_eq_left (show 0<r by have := s.bits; omega),mix,Nat.testBit_xor]

theorem ylow (s : Fit r k d) (x i : Nat) :
    (hy r k x i).testBit 0 = ((turn (k*r) x).testBit 0 ^^ i.testBit 0) := by
  rw [hy,Nat.testBit_xor,col_low (npos s)]

def units (x : Nat) := if x.testBit 0 then 3 else 1
def forecast (x : Nat) : Rat := if x.testBit 0 then 3/8 else 1/8

theorem units_le (x : Nat) : units x=1 ∨ units x=3 := by unfold units; split <;> omega

theorem same_bin (x y : Nat) : forecast x=forecast y ↔ x.testBit 0=y.testBit 0 := by
  unfold forecast
  cases x.testBit 0 <;> cases y.testBit 0 <;> simp <;> grind

theorem immediate (s : Fit r k d) (x y : Nat) (u : i<d) (v : j<d) :
    (forecast (hx r k d x i)=forecast (hx r k d x j) ↔ i%2=j%2) ∧
    (forecast (hy r k y i)=forecast (hy r k y j) ↔ i%2=j%2) := by
  rw [same_bin,same_bin,xlow s x u,xlow s x v,ylow s y,ylow s y]
  have p : i.testBit 0=j.testBit 0 ↔ i%2=j%2 := by simp [Nat.testBit_zero]; omega
  rw [←p]
  generalize (turn r (x/d^(k-1))).testBit 0 = e
  generalize (turn (k*r) y).testBit 0 = f
  cases e <;> cases f <;> simp

def wt (d x y a : Nat) :=
  if a=0 then (d-2)*units x else if a=1 then (d-2)*units y else 8-units x-units y

theorem unit_mass (p : 2<d) (x : Nat) :
    (((d-2)*units x:Nat):Rat) / ((8*(d-2):Nat):Rat) = forecast x := by
  let c : Rat := ((d-2:Nat):Rat)
  have cp : 0<c := Rat.natCast_lt_natCast.mpr (by omega : 0<d-2)
  rw [Rat.natCast_mul,Rat.natCast_mul]
  change c * ((units x:Nat):Rat) / (8*c) = _
  have nc : (8:Rat)*c ≠ 0 := by grind
  have eq := Rat.div_mul_cancel (a:=c * ((units x:Nat):Rat)) nc
  unfold forecast units at *
  cases x.testBit 0 <;> simp_all <;> grind

theorem kernel (s : Fit r k d) (x y : Nat) :
    (∀ a, 0<wt d x y a) ∧ total d (wt d x y)=8*(d-2) ∧
    (wt d x y 0:Rat)/((8*(d-2):Nat):Rat)=forecast x ∧
    (wt d x y 1:Rat)/((8*(d-2):Nat):Rat)=forecast y := by
  have l := big s.toSize
  have p := units_le x
  have q := units_le y
  refine ⟨?_,?_,unit_mass (by omega) x,unit_mass (by omega) y⟩
  · intro a
    unfold wt
    rcases p with p|p <;> rcases q with q|q <;> rw [p,q] <;> grind
  · have fill (n : Nat) : total (2+n) (wt d x y) =
        (d-2)*units x+(d-2)*units y+n*(8-units x-units y) := by
      induction n with
      | zero => simp [total,wt]
      | succ n ih =>
        rw [←Nat.add_assoc,total,ih,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
        have last : wt d x y (2+n)=8-units x-units y := by unfold wt;grind
        rw [last]
    have e := fill (d-2)
    rw [show 2+(d-2)=d by omega] at e
    rw [e,←Nat.mul_add,←Nat.mul_add,show units x+units y+(8-units x-units y)=8 by omega,Nat.mul_comm]

end Beacon

#print axioms Beacon.long
#print axioms Beacon.npos
#print axioms Beacon.mix_bound
#print axioms Beacon.unmix
#print axioms Beacon.both_bounded
#print axioms Beacon.branching
#print axioms Beacon.xlow
#print axioms Beacon.ylow
#print axioms Beacon.units_le
#print axioms Beacon.same_bin
#print axioms Beacon.immediate
#print axioms Beacon.unit_mass
#print axioms Beacon.kernel
