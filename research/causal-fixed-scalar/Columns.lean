import Ribbon
namespace Beacon
open Rolling

variable {n d u v i j a : Nat} {s t : Bool}

/-- u=0 is the empty singleton. t optionally takes the complement. -/
def glyph (n u : Nat) (t : Bool) :=
  (if t then 2^n-1 else 0) ^^^ (if u=0 then 0 else 2^(u-1))

def col (n a : Nat) := glyph n (a/2) (a.testBit 0 ^^ decide (a/2=1))

theorem glyph_at (u : Nat) (t : Bool) (p : i<n) :
    (glyph n u t).testBit i=(t ^^ decide (u=i+1)) := by
  unfold glyph
  rw [Nat.testBit_xor]
  have left : (if t then 2^n-1 else 0).testBit i=t := by
    cases t <;> simp [p]
  have right : (if u=0 then 0 else 2^(u-1)).testBit i=decide (u=i+1) := by
    by_cases e : u=0
    · simp [e]
    · rw [ite_eq_right e,Nat.testBit_two_pow]
      simp [show u-1=i ↔ u=i+1 by omega]
  rw [left,right]

theorem glyph_bound (w : u≤n) (t : Bool) : glyph n u t <2^n := by
  have h := Nat.two_pow_pos n
  apply Nat.xor_lt_two_pow
  · split <;> omega
  · split
    · exact h
    · exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem glyph_unique (p : 3≤n) (hu : u≤n) (hv : v≤n)
    (e : glyph n u t=glyph n v s) : u=v ∧ t=s := by
  have bits (i : Nat) (l : i<n) : (t ^^ decide (u=i+1))=(s ^^ decide (v=i+1)) := by
    rw [←glyph_at _ _ l,←glyph_at _ _ l,e]
  have room : ∃ j, j<n ∧ u≠j+1 ∧ v≠j+1 := by
    by_cases z : u≠1 ∧ v≠1
    · exact ⟨0,by omega⟩
    by_cases a : u≠2 ∧ v≠2
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  obtain ⟨j,h,uj,vj⟩ := room
  have ts := bits j h
  simp [uj,vj] at ts
  refine ⟨?_,ts⟩
  subst s
  apply Classical.byContradiction
  intro z
  by_cases a : u=0
  · have c := bits (v-1) (by omega)
    simp [show v-1+1=v by omega,a] at c
    cases t <;> simp_all
  · have c := bits (u-1) (by omega)
    simp [show u-1+1=u by omega,Ne.symm z] at c

theorem col_low (p : 0<n) (a : Nat) : (col n a).testBit 0 = a.testBit 0 := by
  rw [col,glyph_at _ _ p,Bool.xor_assoc,Bool.xor_self]
  simp

theorem col_zero (n : Nat) : col n 0=0 := by simp [col,glyph]

theorem col_bound (e : d=2*n+2) (l : a<d) : col n a<2^n :=
  glyph_bound (by omega : a/2≤n) _

theorem col_unique (p : 3≤n) (e : d=2*n+2) (u : i<d) (v : j<d)
    (eq : col n i=col n j) : i=j := by
  have a := glyph_unique p (by omega : i/2≤n) (by omega : j/2≤n) eq
  have b : i.testBit 0=j.testBit 0 := by
    rw [←col_low (by omega : 0<n) i,eq,col_low (by omega : 0<n)]
  simp [Nat.testBit_zero] at b
  omega

theorem pick (e : d=2*n+2) (l : u≤n) (t : Bool) :
    ∃ a, a<d ∧ col n a=glyph n u t := by
  let j := t ^^ decide (u=1)
  have p : j.toNat≤1 := by cases j <;> decide
  refine ⟨2*u+j.toNat,by omega,?_⟩
  have k : (2*u+j.toNat).testBit 0=j := by
    rw [Nat.testBit_zero]
    cases a : j <;> simp <;> omega
  rw [col,k,show (2*u+j.toNat)/2=u by omega]
  unfold j
  rw [Bool.xor_assoc,Bool.xor_self]
  simp

theorem unit_col (e : d=2*n+2) (p : j<n) : ∃ a, a<d ∧ col n a=2^j := by
  simpa [glyph] using pick e (by omega : j+1≤n) false

theorem glyph_turn (p : 0<n) (l : u≤n) (t : Bool) :
    turn n (glyph n u t)=glyph n (if u=0 then 0 else if u=1 then n else u-1) t := by
  apply bounded_ext (turn_bounded p _) (glyph_bound (by grind) _)
  intro j h
  rw [turn_at _ h,glyph_at _ _ (n:=n) (by split <;> omega),glyph_at _ _ h]
  have eq : (u=(if j+1=n then 0 else j+1)+1) ↔
    (if u=0 then 0 else if u=1 then n else u-1)=j+1 := by grind
  simp only [eq]

theorem turn_exists (e : d=2*n+2) (p : 0<n) (h : a<d) :
    ∃ i, i<d ∧ col n i=turn n (col n a) := by
  unfold col
  rw [glyph_turn p (by omega : a/2≤n)]
  exact pick e (by grind) _

theorem turn_onto (e : d=2*n+2) (p : 0<n) (h : a<d) :
    ∃ i, i<d ∧ turn n (col n i)=col n a := by
  let u := a/2
  have l : u≤n := by unfold u; omega
  let w := if u=0 then 0 else if u=n then 1 else u+1
  have z : w≤n := by unfold w; grind
  have z' : (if w=0 then 0 else if w=1 then n else w-1)=u := by
    unfold w
    grind
  obtain ⟨i,b,c⟩ := pick e z (a.testBit 0 ^^ decide (a/2=1))
  exact ⟨i,b,by rw [c,glyph_turn p z,z'];rfl⟩

end Beacon

#print axioms Beacon.glyph_at
#print axioms Beacon.glyph_bound
#print axioms Beacon.glyph_unique
#print axioms Beacon.col_low
#print axioms Beacon.col_zero
#print axioms Beacon.col_bound
#print axioms Beacon.col_unique
#print axioms Beacon.pick
#print axioms Beacon.unit_col
#print axioms Beacon.glyph_turn
#print axioms Beacon.turn_exists
#print axioms Beacon.turn_onto
