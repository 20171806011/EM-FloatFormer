import Std
/-! From the actual floor constraints to bounded signed quotient fields
and an injective mixed-radix representation of the eight stored fields. -/
namespace M3WordBounds
open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Ring.intCast

private theorem cast_mono (i j : Int) (h : i ≤ j) : (i:R) ≤ (j:R) := by
  have p := OrderedRing.nonneg_intCast_of_nonneg (R := R) (j-i) (by omega)
  rw [Ring.intCast_sub] at p
  grind

/-- Universal floor specification, including negative input coordinates. -/
theorem floor_between (i lo hi : Int) (x s : R) (hp : 0<s)
    (hf : s*(i:R) ≤ x ∧ x < s*((i:R)+1))
    (hx : s*(lo:R) ≤ x ∧ x < s*(hi:R)) : lo ≤ i ∧ i < hi := by
  obtain ⟨xl,xu⟩ := hx
  obtain ⟨fl,fu⟩ := hf
  constructor
  · by_cases h : lo ≤ i
    · exact h
    · have p := cast_mono (R := R) (i+1) lo (by omega)
      rw [Ring.intCast_add,Ring.intCast_one] at p
      have q := OrderedRing.mul_le_mul_of_nonneg_left p (le_of_lt hp)
      grind
  · by_cases h : i < hi
    · exact h
    · have p := cast_mono (R := R) hi i (by omega)
      have q := OrderedRing.mul_le_mul_of_nonneg_left p (le_of_lt hp)
      grind

/-- Stride inequalities are g≥δ/2, 2v≥δd, and 100dK=1. These give
signed ranges for all three actual Euclidean quotients. -/
theorem signed_ranges (K L P W : Int) (x y z σp g v δ d : R)
    (hk : 0<K) (hδ : 0<δ) (hkd : 100*d*(K:R)=1)
    (hg : 0<g ∧ δ ≤ 2*g) (hv : 0<v ∧ δ*d ≤ 2*v)
    (hx : -(4*(K:R)*δ) ≤ x ∧ x < 4*(K:R)*δ)
    (hy : -(4*(K:R)*δ) ≤ y ∧ y < 64*(K:R)*δ)
    (hz : 0 ≤ z ∧ z < 4*(K:R)*δ) (hs : 0 ≤ σp ∧ σp ≤ 1)
    (fL : g*(L:R) ≤ x ∧ x < g*((L:R)+1))
    (fP : v*(P:R) ≤ y ∧ y < v*((P:R)+1))
    (fW : δ*(W:R) ≤ z-δ*σp ∧ z-δ*σp < δ*((W:R)+1)) :
    (-8 ≤ L/K ∧ L/K < 8) ∧
    (-800*K ≤ P/K ∧ P/K < 12800*K) ∧
    (-1 ≤ W/K ∧ W/K < 4) := by
  have kz := OrderedRing.nonneg_intCast_of_nonneg (R := R) K (by omega)
  have gg := OrderedRing.mul_le_mul_of_nonneg_right hg.2 kz
  have hh : (-8*K:Int) ≤ L ∧ L < 8*K := by
    apply floor_between L (-8*K) (8*K) x g hg.1 fL
    simp only [Ring.intCast_mul,Ring.intCast_neg]
    constructor <;> grind
  have kk := OrderedRing.mul_nonneg kz kz
  have vv := OrderedRing.mul_le_mul_of_nonneg_right hv.2 kk
  have pEq := congrArg (fun q:R => q*((K:R)*δ)) hkd
  have pp : (-800*K)*K ≤ P ∧ P < (12800*K)*K := by
    apply floor_between P ((-800*K)*K) ((12800*K)*K) y v hv.1 fP
    simp only [Ring.intCast_mul,Ring.intCast_neg]
    constructor <;> grind
  have s0 := OrderedRing.mul_nonneg (le_of_lt hδ) hs.1
  have s1 := OrderedRing.mul_le_mul_of_nonneg_left hs.2 (le_of_lt hδ)
  have ww : -1 ≤ W ∧ W < 4*K := by
    apply floor_between W (-1) (4*K) (z-δ*σp) δ hδ fW
    simp only [Ring.intCast_mul,Ring.intCast_neg,Ring.intCast_one]
    constructor <;> grind
  exact ⟨⟨Int.le_ediv_of_mul_le hk hh.1,Int.ediv_lt_of_lt_mul hk hh.2⟩,
    ⟨Int.le_ediv_of_mul_le hk pp.1,Int.ediv_lt_of_lt_mul hk pp.2⟩,
    ⟨Int.le_ediv_of_mul_le hk (by omega),Int.ediv_lt_of_lt_mul hk ww.2⟩⟩

/-- A bounded field list with possibly different radices (zero-size
alphabets have no values). -/
inductive Box : List Nat → Type where
  | nil : Box []
  | field {b : Nat} {bs : List Nat} : Fin b → Box bs → Box (b::bs)

def pack {bs : List Nat} : Box bs → Nat
  | .nil => 0
  | @Box.field b _ x rest => x.val + b * pack rest

theorem pack_lt {bs : List Nat} (x : Box bs) : pack x < bs.prod := by
  induction x with
  | nil => decide
  | @field b bs f xs ih =>
    have hp : 0<b := Nat.lt_of_le_of_lt (Nat.zero_le _) f.isLt
    have h := Nat.mul_le_mul_left b (show pack xs+1 ≤ bs.prod by omega)
    simp only [pack,List.prod_cons]
    rw [Nat.mul_add,Nat.mul_one] at h
    have hv := f.isLt
    omega

theorem pack_inj {bs : List Nat} (x y : Box bs) (h : pack x = pack y) : x=y := by
  induction x with
  | nil => cases y; rfl
  | @field b bs f xs ih =>
    cases y with
    | field g ys =>
      have hp : 0<b := Nat.lt_of_le_of_lt (Nat.zero_le _) f.isLt
      simp only [pack] at h
      have hf := congrArg (fun n => n%b) h
      simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt f.isLt,Nat.mod_eq_of_lt g.isLt] at hf
      have fe : f=g := Fin.ext hf
      subst g
      have hv : pack xs=pack ys := by
        apply Nat.eq_of_mul_eq_mul_left hp
        omega
      have hy := ih ys hv
      rw [hy]

/-- Eight-field word radices: two anchor counts, signed quotients (ranges
of lengths 16,13600K,5), two equal fine remainder counts F and one
coarse count 1536. F may be ceil(δ/f). -/
def radices (Au Az K F : Nat) : List Nat := [Au,Az,16,13600*K,5,F,1536,F]

theorem word_alphabet (Au Az K F : Nat) (w : Box (radices Au Az K F)) :
    pack w < 1671168000 * Au * Az * K * F^2 := by
  have h := pack_lt w
  simp [radices] at h
  have heq : (16*13600*5*1536:Nat) = 1671168000 := by decide
  rw [←heq, Nat.pow_succ, Nat.pow_one]
  apply Nat.lt_of_lt_of_eq h
  ac_rfl

/-- If mesh*count covers the whole remainder interval, floor output fits
[0,count). Use count=ceil(δ/f) for both fine fills and 1536 for coarse. -/
theorem remainder_range (i count : Int) (x mesh span : R) (hp : 0<mesh)
    (hf : mesh*(i:R) ≤ x ∧ x < mesh*((i:R)+1))
    (hspan : 0 ≤ x ∧ x < span) (hcount : span ≤ mesh*(count:R)) :
    0 ≤ i ∧ i < count := by
  apply floor_between i 0 count x mesh hp hf
  rw [Ring.intCast_zero,Semiring.mul_zero]
  exact ⟨hspan.1,lt_of_lt_of_le hspan.2 hcount⟩

/-- Construct the eight-field word in the reported box. The signed fields
are placed in their positions by translation; all other fields are regular
bounded indices. -/
def ofFields (Au Az K F : Nat) (u : Fin Au) (z : Fin Az)
    (ql qp qw : Int) (rx : Fin F) (ry : Fin 1536) (rz : Fin F)
    (hl : -8 ≤ ql ∧ ql < 8) (hp : -800*(K:Int) ≤ qp ∧ qp < 12800*(K:Int))
    (hw : -1 ≤ qw ∧ qw < 4) : Box (radices Au Az K F) :=
  .field u (.field z (.field ⟨(ql+8).toNat,by omega⟩
    (.field ⟨(qp+800*(K:Int)).toNat,by omega⟩ (.field ⟨(qw+1).toNat,by omega⟩
      (.field rx (.field ry (.field rz .nil)))))))

/-- Signed fields can be recovered after translation to unsigned indices. -/
theorem recover_shift (x bias : Int) (h : -bias ≤ x) :
    (((x+bias).toNat:Int)-bias) = x := by omega


#print axioms remainder_range
#print axioms recover_shift
#print axioms floor_between
#print axioms signed_ranges
#print axioms pack_lt
#print axioms pack_inj
#print axioms word_alphabet
end M3WordBounds
