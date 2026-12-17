import BeaconLaw
namespace Beacon
open Rolling

variable {r k d n i t x y : Nat} {A : Rule}

/-- Some common input suffix supports identical low-bit reports for t
ticks including now. The final arrival is immaterial and may be padded. -/
def Agree (d : Nat) (A : Rule) : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | n+1, x, y => x.testBit 0=y.testBit 0 ∧
      ∃ a, a<d ∧ Agree d A n (A x a) (A y a)

def Seen (d : Nat) (A : Rule) (t i : Nat) :=
  ∀ x y, Agree d A t x y → x.testBit i=y.testBit i

def Scans (d : Nat) (A : Rule) (n : Nat) :=
  ∀ x y, x<2^n → y<2^n → Agree d A n x y → x=y

theorem shorter (m : n≤t) (p : Agree d A t x y) : Agree d A n x y := by
  induction n generalizing t x y with
  | zero => trivial
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨lo,a,b,c⟩ := p
      exact ⟨lo,a,b,ih (by omega) c⟩

theorem earlier (a : Seen d A n i) (h : n≤t) : Seen d A t i :=
  fun _ _ p => a _ _ (shorter h p)

theorem low_seen (d : Nat) (A : Rule) : Seen d A 1 0 :=
  fun _ _ p => p.1

theorem undo_xor {b c z : Bool} (e : (b ^^ z)=(c ^^ z)) : b=c := by
  cases b <;> cases c <;> cases z <;> simp_all

theorem y_seen (_s : Fit r k d) (l : i<k*r) : Seen d (hy r k) (i+1) i := by
  induction i with
  | zero => exact low_seen _ _
  | succ i ih =>
    intro x y e
    obtain ⟨_,a,_,p⟩ := e
    have z := ih (by omega) _ _ p
    have h : i<k*r := by omega
    rw [hy,hy,Nat.testBit_xor,Nat.testBit_xor,turn_at _ h,turn_at _ h,
      ite_eq_right (show i+1≠k*r by omega)] at z
    exact undo_xor z

theorem y_scan (s : Fit r k d) : Scans d (hy r k) (k*r) := by
  intro x y u v e
  exact bounded_ext u v fun i h => earlier (y_seen s h) h _ _ e

theorem hi_at (s : Fit r k d) (x : Nat) {a j : Nat} (l : a<d) (p : j<(k-1)*r) :
    (hx r k d x a).testBit (j+r)=x.testBit j := by
  have h := mix_bound s x l
  rw [hx,Xstep,s.radix,Nat.testBit_two_pow_mul_add _ (by rwa [s.radix] at h)]
  rw [ite_eq_right (by omega : ¬j+r<r),Nat.add_sub_cancel,
     ←Nat.pow_mul,Nat.mul_comm r (k-1),Nat.testBit_mod_two_pow]
  simp [p]

theorem lo_at (s : Fit r k d) (x : Nat) {a j : Nat} (l : a<d) (p : j<r) :
    (hx r k d x a).testBit j =
    (x.testBit ((k-1)*r+(if j+1=r then 0 else j+1)) ^^ a.testBit j) := by
  have h := mix_bound s x l
  rw [hx,Xstep,s.radix,Nat.testBit_two_pow_mul_add _ (by rwa [s.radix] at h),
    ite_eq_left p,mix,Nat.testBit_xor,turn_at _ p,←Nat.pow_mul,
    Nat.mul_comm r (k-1), Nat.testBit_div_two_pow,Nat.add_comm _ ((k-1)*r)]

theorem x_shift (s : Fit r k d) {j : Nat} (p : j<(k-1)*r)
    (v : Seen d (hx r k d) t (j+r)) : Seen d (hx r k d) (t+1) j := by
  intro x y e
  obtain ⟨_,a,l,z⟩ := e
  have g := v _ _ z
  rwa [hi_at s _ l p, hi_at s _ l p] at g

theorem x_from_tail (s : Fit r k d) {j gap slot : Nat} (h : j<r) (f : slot+gap=k-1)
    (v : Seen d (hx r k d) t j) :
    Seen d (hx r k d) (t+gap+1) (slot*r+(if j+1=r then 0 else j+1)) := by
  induction gap generalizing slot with
  | zero =>
    intro x y e
    obtain ⟨_,a,l,p⟩ := e
    have g := v _ _ p
    rw [lo_at s _ l h,lo_at s _ l h] at g
    rw [show slot=k-1 by omega]
    exact undo_xor g
  | succ gap ih =>
    have m := ih (slot:=slot+1) (by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.add_right_comm (slot*r)] at m
    have p := Nat.mul_le_mul_right r (show slot+1≤k-1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at p
    exact x_shift s (by split <;> omega) m

theorem x_front (s : Fit r k d) (l : i<r) : Seen d (hx r k d) (i*k+1) i := by
  induction i with
  | zero => simpa using low_seen d (hx r k d)
  | succ i ih =>
    have m := x_from_tail s (slot:=0) (gap:=k-1) (by omega) (by omega) (ih (by omega))
    have := s.slots
    rw [Nat.zero_mul,Nat.zero_add,ite_eq_right (by omega : i+1≠r),
        show i*k+1+(k-1)+1 = i.succ*k+1 by rw [Nat.succ_mul];omega] at m
    exact m

theorem x_bit (s : Fit r k d) {slot j : Nat} (l : slot<k) (h : j<r) :
    Seen d (hx r k d) (k*r) (slot*r+j) := by
  have hp := s.bits
  have hs := s.slots
  have front (a : Nat) (b : a<r) : a*k+k≤k*r := by
    have z := Nat.mul_le_mul_right k (show a+1≤r by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm r k] at z
    exact z
  by_cases z : slot=0
  · have := front j h
    rw [z,Nat.zero_mul,Nat.zero_add]
    exact earlier (x_front s h) (by omega)
  let u := if j=0 then r-1 else j-1
  have v : u<r := by unfold u; split <;> omega
  have e : (if u+1=r then 0 else u+1)=j := by unfold u; grind
  have a := x_from_tail s (slot:=slot) (gap:=k-1-slot) v (by omega) (x_front s v)
  rw [e] at a
  have := front u v
  exact earlier a (by omega)

theorem x_scan (s : Fit r k d) : Scans d (hx r k d) (k*r) := by
  intro x y u v e
  apply bounded_ext u v
  intro i h
  have p : 0<r := by have := s.bits; omega
  have a := x_bit s ((Nat.div_lt_iff_lt_mul p).mpr h) (Nat.mod_lt i p)
  rw [Nat.mul_comm (i/r),Nat.div_add_mod] at a
  exact a x y e

end Beacon

#print axioms Beacon.shorter
#print axioms Beacon.earlier
#print axioms Beacon.low_seen
#print axioms Beacon.undo_xor
#print axioms Beacon.y_seen
#print axioms Beacon.y_scan
#print axioms Beacon.hi_at
#print axioms Beacon.lo_at
#print axioms Beacon.x_shift
#print axioms Beacon.x_from_tail
#print axioms Beacon.x_front
#print axioms Beacon.x_bit
#print axioms Beacon.x_scan
