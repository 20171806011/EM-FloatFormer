import WriteRate
namespace Switching
open Rolling Bridge Beacon Window

variable {k b : Nat} {u v h : Word}

/-- One tick can replace the register by any binary word. -/
abbrev Writer (b : Nat) := Nat → Reg b → Nat → Reg b

def atW (E : Writer b) : Word → Reg b
  | [] => initial b
  | a::w => E w.length (atW E w) a

def charge (E : Writer b) (h : Word) : Word → Nat
  | [] => 0
  | a::w => charge E h w + dist (atW E (w++h)) (atW E ((a::w)++h)) b

theorem cost_dominates (E : Writer b) (h u : Word) :
    dist (atW E h) (atW E (u++h)) b ≤ charge E h u := by
  induction u with
  | nil => rw [List.nil_append,dist_zero,charge];exact Nat.le_refl _
  | cons i u ih =>
    rw [charge]
    exact Nat.le_trans (triangle _ (atW E (u++h)) _ _) (Nat.add_le_add_right ih _)

theorem sync {E : Writer b} (a : atW E u=atW E v) (l : u.length=v.length) (w : Word) :
    atW E (w++u)=atW E (w++v) := by
  induction w with
  | nil => exact a
  | cons i w ih => simp only [List.cons_append,atW,ih,List.length_append,l]

def kept (k : Nat) (E : Writer b) (h : Word) (i : Nat) := atW E (pastBlock k i++h)
def billAt (k : Nat) (E : Writer b) (h : Word) (i : Nat) := charge E h (pastBlock k i)

def lossMask (k : Nat) (E : Writer b) (out : Verdict b) (u w : Word) : Reg (3*k) :=
  fun i =>
    let old := seen (3*k) u w i.val
    out old.length (atW E old) ^^ (track (hard k) old).testBit 0

def signs (k : Nat) (E : Writer b) (out : Verdict b) (h : Word) (i : Nat) :=
  lossMask k E out (pastBlock k i++h) (continuation k i)

theorem match_bits {E : Writer b} {out : Verdict b} {w : Word}
    (l : u.length=v.length) (a : atW E u=atW E v)
    (z : lossMask k E out u w=lossMask k E out v w) (j : Nat) (hj : j<3*k) :
    (track (hard k) (w.drop (3*k-j)++u)).testBit 0 =
    (track (hard k) (w.drop (3*k-j)++v)).testBit 0 := by
  have x := congrFun z ⟨j,hj⟩
  simp only [lossMask,seen,sync a l,List.length_append,l] at x
  exact Bool.xor_right_inj.mp x

theorem burst_triple (p : 0<k) (a : Legal 8 h) (E : Writer b) (out : Verdict b) :
    Joint (8^(4*k)) (sideinfo k) (kept k E h) (signs k E out h) := by
  intro i j l r sideZ regZ errZ
  obtain ⟨fi,pi,li,ni⟩ := split_time k i
  obtain ⟨fj,pj,lj,nj⟩ := split_time k j
  have eq := side_unique fi fj li lj sideZ
  have len : (pastBlock k i++h).length=(pastBlock k j++h).length := by
    rw [List.length_append,List.length_append,ni,nj]
  unfold signs at errZ
  rw [eq] at errZ
  have prior := recover_bits p (legal_cat pi a) (legal_cat pj a) fj lj
    (match_bits len regZ errZ)
  have old := fixed_past_injective p pi pj ni nj prior
  apply digits_diff (by decide :0<8) l r
  rw [←combine i k,←combine j k,eq,old]

end Switching

#print axioms Switching.cost_dominates
#print axioms Switching.sync
#print axioms Switching.match_bits
#print axioms Switching.burst_triple
