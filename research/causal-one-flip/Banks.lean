import Necessary
namespace FlipBudget

variable {d b x i : Nat}

abbrev Encoder (b : Nat) := Nat → Reg b → Nat → Nat

def run (enc : Encoder b) : Word → Reg b
  | [] => initial b
  | i::w => flip (run enc w) (enc w.length (run enc w) i)

/-- The first three physical cells belong to the low bank; the remaining
d-1 to the high bank. Extra capacity, if any, is never touched. -/
def low (i : Nat) := if i≤3 then i else 0
def high (i : Nat) := i-3
def place (k : Nat) := if k=0 then 0 else k+3
def getX (p : Reg b) := 4*read high p + read low p

def writeX (t : Nat) (p : Reg b) (i : Nat) :=
  if t%2=0 then read low p ^^^ (i%4) else place (read high p ^^^ i)

def writeY (t : Nat) (_ : Reg b) (i : Nat) := select t i

theorem low_step (p : Reg b) (u : Nat) (e : u<4) (h : 3≤b)
    (t : read low p<4) :
    (read low p ^^^ u)≤b ∧ read low (flip p (read low p ^^^ u))=u ∧
    read high (flip p (read low p ^^^ u))=read high p := by
  have z := xor_closed (d:=4) ⟨2,rfl⟩ t e
  have a : read low p ^^^ u≤b := by omega
  have u0 : low (read low p ^^^ u)=(read low p ^^^ u) := by
    change (if (read low p ^^^ u)≤3 then (read low p ^^^ u) else 0)=(read low p ^^^ u)
    rw [ite_eq_left (show (read low p ^^^ u)≤3 by omega)]
  have u1 : high (read low p ^^^ u)=0 := by unfold high; omega
  rw [read_update low rfl p a,read_update high rfl p a,u0,u1,xor_cancel,Nat.xor_zero]
  exact ⟨a,rfl,rfl⟩

theorem high_step (p : Reg b) (u : Nat) (e : u<d) (h : d+2≤b)
    (t : read high p<d) (z : Size d) :
    place (read high p ^^^ u)≤b ∧
    read low (flip p (place (read high p ^^^ u)))=read low p ∧
    read high (flip p (place (read high p ^^^ u)))=u := by
  have cap := xor_closed z.power t e
  have a : place (read high p ^^^ u)≤b := by unfold place; split <;> omega
  have u0 : low (place (read high p ^^^ u))=0 := by unfold low place; repeat' first | split | omega
  have u1 : high (place (read high p ^^^ u))=(read high p ^^^ u) := by
    unfold high place; split <;> omega
  rw [read_update low rfl p a,read_update high rfl p a,u0,u1,xor_cancel,Nat.xor_zero]
  exact ⟨a,rfl,rfl⟩

theorem update_X (z : Size d) (h : d+2≤b) (t : Nat) (p : Reg b)
    (i x : Nat) (e : i<d) (hx : x<4*d)
    (inv : read low p=x%4 ∧ read high p=x/4) :
    writeX t p i≤b ∧ read low (flip p (writeX t p i))=Xstep t x i%4 ∧
    read high (flip p (writeX t p i))=Xstep t x i/4 := by
  have big := z.big
  unfold writeX Xstep
  by_cases s : t%2=0
  · simp only [ite_eq_left s]
    obtain ⟨a,l,r⟩ := low_step p (i%4) (by omega) (by omega) (by omega)
    exact ⟨a,by omega,by omega⟩
  · simp only [ite_eq_right s]
    obtain ⟨a,l,r⟩ := high_step p i e h (by omega) z
    exact ⟨a,by omega,by omega⟩

theorem banks (z : Size d) (h : d+2≤b) {w : Word} (g : Legal d w) :
    read low (run (writeX (b:=b)) w)=X w%4 ∧
    read high (run (writeX (b:=b)) w)=X w/4 := by
  induction w with
  | nil => simp [X,run,read_initial]
  | cons i w ih =>
    exact (update_X z h w.length _ i (X w) g.2 (x_bound z g.1) (ih g.1)).2

theorem achieve_X (z : Size d) (h : d+2≤b) : Strong d X b := by
  refine ⟨run writeX,writeX,fun _ => getX,?_,?_⟩
  · intro w i g e
    exact ⟨(update_X z h w.length _ i (X w) e (x_bound z g) (banks z h g)).1,rfl⟩
  · intro w g
    obtain ⟨l,u⟩ := banks z h g
    change getX (run (writeX (b:=b)) w)=X w
    unfold getX
    rw [l,u]
    omega

theorem achieve_Y (z : Size d) (h : d-1≤b) : Strong d Y b := by
  refine ⟨run writeY,writeY,fun _ => read dir,?_,?_⟩
  · intro w i _ e
    have := select_bound z e w.length
    exact ⟨by unfold writeY; omega,rfl⟩
  · intro w g
    induction w with
    | nil => simp [Y,run,read_initial]
    | cons i w ih =>
      have j := select_bound z g.2 w.length
      change read dir (run (writeY (b:=b)) (i::w))=Y (i::w)
      change Legal d w → read dir (run (writeY (b:=b)) w)=Y w at ih
      rw [run,Y]
      rw [show writeY w.length (run (writeY (b:=b)) w) i=select w.length i by rfl]
      unfold Ystep
      rw [read_update dir dir_zero _ (by omega),ih g.1]

theorem widths (z : Size d) (b : Nat) :
    (Strong d X b ↔ d+2≤b) ∧ (Strong d Y b ↔ d-1≤b) ∧
    (Weak d X b ↔ d+2≤b) ∧ (Weak d Y b ↔ d-1≤b) :=
  ⟨⟨fun e => necessary_X z (relax e),achieve_X z⟩,
   ⟨fun e => necessary_Y z (relax e),achieve_Y z⟩,
   ⟨necessary_X z,fun h => relax (achieve_X z h)⟩,
   ⟨necessary_Y z,fun h => relax (achieve_Y z h)⟩⟩

end FlipBudget

#print axioms FlipBudget.low_step
#print axioms FlipBudget.high_step
#print axioms FlipBudget.update_X
#print axioms FlipBudget.banks
#print axioms FlipBudget.achieve_X
#print axioms FlipBudget.achieve_Y
#print axioms FlipBudget.widths
