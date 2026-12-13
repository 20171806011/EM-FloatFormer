import Lower
namespace Rolling

variable {d k r b i j u t : Nat}

/-- Slot j uses physical bits j*(d-1)+1 through (j+1)*(d-1).
Global move zero is shared and means 'stay'. -/
def col (d j i : Nat) :=
  if j*(d-1)<i ∧ i≤(j+1)*(d-1) then i-j*(d-1) else 0

def addr (d j u : Nat) := if u=0 then 0 else j*(d-1)+u

theorem col_zero (d j : Nat) : col d j 0=0 := by simp [col]

theorem col_bound (s : Size r k d) (j i : Nat) : col d j i<d := by
  have := pos s
  unfold col
  rw [Nat.succ_mul]
  split <;> omega

theorem addr_bound (c : k*(d-1)≤b) (g : j<k) (e : u<d) : addr d j u≤b := by
  have h := Nat.mul_le_mul_right (d-1) (show j+1≤k by omega)
  rw [Nat.succ_mul] at h
  unfold addr
  split <;> omega

theorem col_here (j : Nat) (e : u<d) : col d j (addr d j u)=u := by
  by_cases a : u=0
  · simp [a,addr,col_zero]
  · unfold col addr
    rw [ite_eq_right a,Nat.succ_mul]
    split <;> omega

theorem col_away (g : i≠j) (e : u<d) : col d i (addr d j u)=0 := by
  by_cases a : u=0
  · simp [a,addr,col_zero]
  · unfold col addr
    rw [ite_eq_right a]
    rcases Nat.lt_or_gt_of_ne g with h|h
    · have := Nat.mul_le_mul_right (d-1) (show i+1≤j by omega)
      split <;> omega
    · have t := Nat.mul_le_mul_right (d-1) (show j+1≤i by omega)
      rw [Nat.succ_mul] at t
      split <;> omega

theorem xor_closed (s : Size r k d) (x : i<d) (y : j<d) : i ^^^ j<d := by
  rw [s.radix] at x y ⊢
  exact Nat.xor_lt_two_pow x y

theorem reg_bound (s : Size r k d) (p : Reg b) (j : Nat) : read (col d j) p<d := by
  have bound (n : Nat) : partialXor (col d j) p n<d := by
    induction n with
    | zero => exact pos s
    | succ n ih =>
      rw [partialXor]
      apply xor_closed s ih
      split
      · exact col_bound s j _
      · exact pos s
  exact bound b

def writeX (d k t : Nat) (p : Reg b) (a : Nat) :=
  addr d (t%k) (read (col d (t%k)) p ^^^ a)

theorem bank_step (s : Size r k d) (c : k*(d-1)≤b) (p : Reg b)
    (t a : Nat) (e : a<d) :
    writeX d k t p a ≤ b ∧
    read (col d (t%k)) (flip p (writeX d k t p a)) = a ∧
    ∀ i, i≠t%k → read (col d i) (flip p (writeX d k t p a))=read (col d i) p := by
  have delta := xor_closed s (reg_bound s p (t%k)) e
  have bound : writeX d k t p a≤b :=
    addr_bound c (Nat.mod_lt _ (show 0<k by have := s.slots; omega)) delta
  refine ⟨bound,?_,?_⟩
  · rw [read_update _ (col_zero _ _) p bound,writeX,col_here _ delta,xor_cancel]
  · intro i ne
    rw [read_update _ (col_zero _ _) p bound,writeX,col_away ne delta,Nat.xor_zero]

/-- Pack n slots ending just before absolute tick T, newest least significant. -/
def snapshot (d k : Nat) (p : Reg b) : Nat → Nat → Nat
  | _,0 => 0
  | T,n+1 => d*snapshot d k p (T-1) n + read (col d ((T-1)%k)) p

theorem cut_digit {m a : Nat} (h : a<d) (x : Nat) :
    (d*x+a)%(m*d)=d*(x%m)+a := by
  have dp : 0<d := by omega
  rw [Nat.mul_comm m d]
  have n := Nat.div_add_mod ((d*x+a)%(d*m)) d
  rw [Nat.mod_mul_right_div_self,Nat.mul_add_div dp,Nat.div_eq_of_lt h,Nat.add_zero,
      Nat.mod_mul_right_mod,Nat.add_comm (d*x) a,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h] at n
  rw [Nat.add_comm (d*x) a]
  exact n.symm

theorem trim (s : Size r k d) (p : Reg b) (T n : Nat) :
    snapshot d k p T (n+1) % d^n = snapshot d k p T n := by
  induction n generalizing T with
  | zero => simp [snapshot]; omega
  | succ n ih =>
    rw [Nat.pow_succ,snapshot,cut_digit (reg_bound s _ _),ih]
    rfl

theorem residue (a z m : Nat) (x : a<z) (y : z<a+m) : z%m≠a%m := by
  intro h
  obtain ⟨j,k,e⟩ := Nat.mod_eq_mod_iff.mp h
  by_cases p : k≤j
  · have := Nat.mul_le_mul_right m p
    omega
  · have g := Nat.mul_le_mul_right m (show j+1≤k by omega)
    rw [Nat.succ_mul] at g
    omega

theorem unaffected (d k : Nat) (p q : Reg b) (T n : Nat)
    (same : ∀ j, T-n≤j → j<T → read (col d (j%k)) p=read (col d (j%k)) q)
    (bound : n≤T) :
    snapshot d k p T n=snapshot d k q T n := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    rw [snapshot,snapshot,ih (T-1) (fun i x y => same i (by omega) (by omega)) (by omega),
        same (T-1) (by omega) (by omega)]

def readX (d k t : Nat) (p : Reg b) := snapshot d k p (k+t) k

theorem slide (s : Size r k d) (c : k*(d-1)≤b) (p : Reg b)
    (t a : Nat) (e : a<d) :
    readX d k (t+1) (flip p (writeX d k t p a))=Xstep d k (readX d k t p) a := by
  obtain ⟨_,now,saved⟩ := bank_step s c p t a e
  have kd := s.slots
  have stable : snapshot d k (flip p (writeX d k t p a)) (k+t) (k-1) =
      snapshot d k p (k+t) (k-1) := by
    apply unaffected
    · intro j h g; exact saved _ (residue t j k (by omega) (by omega))
    · omega
  have old := trim s p (k+t) (k-1)
  rw [show k-1+1=k by omega] at old
  have advance (p : Reg b) : snapshot d k p (k+(t+1)) k =
      d*snapshot d k p (k+t) (k-1)+read (col d (t%k)) p := by
    have q (n : Nat) : snapshot d k p (k+(t+1)) (n+1) =
        d*snapshot d k p (k+t) n+read (col d (t%k)) p := by
      rw [snapshot,show k+(t+1)-1=k+t by omega, Nat.add_comm k t,Nat.add_mod_right]
    have y := q (k-1)
    rwa [show k-1+1=k by omega] at y
  rw [readX,advance,stable,now,Xstep,readX,old]

theorem empty_snapshot (d k b T n : Nat) : snapshot d k (initial b) T n=0 := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih => simp [snapshot,ih,read_initial]

theorem realize_X (s : Size r k d) (c : k*(d-1)≤b) : Realize d (X d k) b := by
  refine ⟨writeX d k,readX d k,?_,?_⟩
  · exact fun _ _ _ e => (bank_step s c _ _ _ e).1
  · intro w g
    induction w with
    | nil => simp [X,run,readX,empty_snapshot]
    | cons i w ih =>
      rw [run,List.length_cons,slide s c _ _ _ g.2,ih g.1,X]

end Rolling

#print axioms Rolling.col_zero
#print axioms Rolling.col_bound
#print axioms Rolling.addr_bound
#print axioms Rolling.col_here
#print axioms Rolling.col_away
#print axioms Rolling.xor_closed
#print axioms Rolling.reg_bound
#print axioms Rolling.bank_step
#print axioms Rolling.cut_digit
#print axioms Rolling.trim
#print axioms Rolling.residue
#print axioms Rolling.unaffected
#print axioms Rolling.slide
#print axioms Rolling.empty_snapshot
#print axioms Rolling.realize_X
