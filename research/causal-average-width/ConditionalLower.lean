import FrameBits
namespace Window
open Rolling Bridge Beacon

variable {k b : Nat} {E : Encoder b} {h : Word}

def sideinfo (k i : Nat) := side (3*k) (continuation k i)
def saved (k : Nat) (E : Encoder b) (h : Word) (i : Nat) := run E (pastBlock k i++h)
def mask (k : Nat) (E : Encoder b) (out : Verdict b) (h : Word) (i : Nat) :=
  mistakes k E out (pastBlock k i++h) (continuation k i)

/-- The controller is not granted the continuation; the converse decoder is. -/
theorem triple (p : 0<k) (a : Legal 8 h) (E : Encoder b) (out : Verdict b) :
    Joint (8^(4*k)) (sideinfo k) (saved k E h) (mask k E out h) := by
  intro i j l r sideZ regZ errZ
  obtain ⟨fi,pi,li,ni⟩ := split_time k i
  obtain ⟨fj,pj,lj,nj⟩ := split_time k j
  have eq := side_unique fi fj li lj sideZ
  have len : (pastBlock k i++h).length=(pastBlock k j++h).length := by
    rw [List.length_append,List.length_append,ni,nj]
  unfold mask at errZ
  rw [eq] at errZ
  have prior := recover_bits p (legal_cat pi a) (legal_cat pj a) fj lj
    (same_mistakes len regZ errZ)
  have old := fixed_past_injective p pi pj ni nj prior
  apply digits_diff (by decide :0<8) l r
  rw [←combine i k,←combine j k,eq,old]

theorem bit_risk (p : 0<k) (cap : 10*b≤31*k) (a : Legal 8 h)
    (ad : Admissible 8 E) (out : Verdict b) :
    k*96^(4*k) < 160*total (8^(4*k)) (fun i =>
      actual k h (4*k) i*bad (mask k E out h i)) := by
  have m (i : Nat) (_ : i<8^(4*k)) :
      2^b≤2^k*weight 1 2 (run E h) (saved k E h i) b :=
    after_block ad a (split_time k i).2.1 (split_time k i).2.2.2
  have z := paid_lower p cap (normalization k h (4*k)) (joint_square k h (4*k))
    (run E h) (sideinfo k) (saved k E h) (mask k E out h) (triple p a E out) m
  rw [normalization] at z
  exact z

end Window

#print axioms Window.triple
#print axioms Window.bit_risk
