import Slots
namespace Bridge
open Rolling

variable {L d t a : Nat}

structure Machine where
  start : Nat
  step : Nat → Nat → Nat → Nat

def state (P : Machine) : Word → Nat
  | [] => P.start
  | i::w => P.step w.length (state P w) i

def base (L t : Nat) := t-t%L

theorem tick_split (L t : Nat) : base L t+t%L=t := by
  unfold base
  have h := Nat.mod_le t L
  omega

theorem aligned (_p : 0<L) (t : Nat) : base L t=0 ∨ L≤base L t := by
  unfold base
  by_cases u : t<L
  · rw [Nat.mod_eq_of_lt u];omega
  · have h : t%L≤t-L := by
      have k := Nat.mod_le (t-L) L
      rwa [Nat.mod_eq_sub_mod (by omega : t≥L)]
    omega

theorem advances (p : 0<L) (t : Nat) :
    ((t+1)%L=t%L+1 ∧ base L (t+1)=base L t) ∨
    ((t+1)%L=0 ∧ base L (t+1)=base L t+L ∧ t%L+1=L) := by
  have m := Nat.mod_lt t p
  have eq := Nat.mod_add_mod t L 1
  have a := tick_split L t
  have b := tick_split L (t+1)
  by_cases e : t%L+1<L
  · rw [Nat.mod_eq_of_lt e] at eq;omega
  · rw [show t%L+1=L by omega,Nat.mod_self] at eq;omega

abbrev Tape := Nat → Nat

def snap (L : Nat) (v : Tape) (j : Nat) := pack (fun i => (v (j+i)).testBit 0) L

/-- Replay the actual old inputs, in order and with their original times. -/
def replay (P : Machine) (v : Tape) (j x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => P.step (j+n) (replay P v j x n) (v (j+n)/2)

def origin (P : Machine) (L j : Nat) (v : Tape) :=
  if j=0 then P.start else replay P v (j-L) (snap L v (j-L)) L

def answer (P : Machine) (L t : Nat) (v : Tape) :=
  replay P v (base L t) (origin P L (base L t) v) (t%L)

def request (P : Machine) (L t : Nat) (v : Tape) (a : Nat) :=
  pair a ((origin P L (base L t) v).testBit (t%L))

structure Good (P : Machine) (L t : Nat) (v : Tape) (x : Nat) : Prop where
  bounded : origin P L (base L t) v < 2^L
  bits : ∀ i, i<t%L → (v (base L t+i)).testBit 0=(origin P L (base L t) v).testBit i
  correct : answer P L t v=x

theorem replay_same (P : Machine) (j x n : Nat) {u v : Tape}
    (same : ∀ i, i<n → u (j+i)=v (j+i)) :
    replay P u j x n=replay P v j x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [replay,replay,ih (fun i h => same i (by omega)),same n (by omega)]

theorem snap_same (j : Nat) {u v : Tape}
    (same : ∀ i, i<L → u (j+i)=v (j+i)) : snap L u j=snap L v j := by
  apply eq_bits (pack_bound _ _) (pack_bound _ _)
  intro i h
  rw [pack_at _ h,pack_at _ h]
  rw [same i h]

theorem origin_same (P : Machine) (p : 0<L) (t : Nat) {u v : Tape}
    (same : ∀ i, i<t → t<i+2*L → u i=v i) :
    origin P L (base L t) u=origin P L (base L t) v := by
  have m := Nat.mod_lt t p
  have y := tick_split L t
  rcases aligned p t with e|e
  · simp [origin,e]
  have eq (i : Nat) (h : i<L) : u (base L t-L+i)=v (base L t-L+i) :=
    same _ (by omega) (by omega)
  rw [origin,origin,ite_eq_right (by omega : base L t≠0),ite_eq_right (by omega : base L t≠0),
    snap_same _ eq]
  exact replay_same _ _ _ _ eq

end Bridge

#print axioms Bridge.tick_split
#print axioms Bridge.aligned
#print axioms Bridge.advances
#print axioms Bridge.replay_same
#print axioms Bridge.snap_same
#print axioms Bridge.origin_same
