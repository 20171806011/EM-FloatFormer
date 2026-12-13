import Arithmetic
namespace Rolling

variable {r k d i j t z : Nat}

structure Size (r k d : Nat) : Prop where
  bits : 3≤r
  slots : 2≤k
  radix : d=2^r
  room : k*r≤d-1

theorem big (s : Size r k d) : 8≤d := by
  rw [s.radix]
  exact Nat.pow_le_pow_right (by decide : 0<2) s.bits

theorem pos (s : Size r k d) : 0<d := by have := big s; omega

theorem enough (s : Size r k d) : k≤k*r := by
  have h := Nat.mul_le_mul_left k (Nat.le_trans (by decide : 1≤3) s.bits)
  rwa [Nat.mul_one] at h

theorem radix_exp (s : Size r k d) : d^k=2^(k*r) := by
  rw [s.radix,Nat.mul_comm k r,Nat.pow_mul]

theorem exp_pred (s : Size r k d) : d^(k-1)*d=d^k := by
  have := s.slots
  rw [←Nat.pow_succ,show (k-1).succ=k by omega]

def dir (r k a : Nat) :=
  if a=0 then 0 else if a≤k*r then 2^(a-1) else 2*(a-k*r)+1

theorem dir_zero (r k : Nat) : dir r k 0=0 := by simp [dir]

theorem dir_basis (e : i<k*r) : dir r k (i+1)=2^i := by
  simp [dir,show i+1≤k*r by omega]

theorem dir_bound (s : Size r k d) (e : i<d) : dir r k i<d^k := by
  have gd := big s
  have kd := s.slots
  have q : d*d≤d^k := by
    simpa [Nat.pow_succ] using Nat.pow_le_pow_right (pos s) kd
  have t := Nat.mul_le_mul_right d (show 2≤d by omega)
  unfold dir
  split
  · exact Nat.pow_pos (pos s)
  · split
    · rw [radix_exp s]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    · omega

theorem dir_not_odd (a u : Nat) (e : 0<u) : 2^a≠2*u+1 := by
  cases a with
  | zero => simp; omega
  | succ a => rw [Nat.pow_succ]; omega

theorem dir_eq (e : dir r k i=dir r k j) : i=j := by
  have p := Nat.pow_pos (n:=i-1) (by decide : 0<2)
  have q := Nat.pow_pos (n:=j-1) (by decide : 0<2)
  by_cases h : i=j
  · exact h
  · have a (h : 2^(i-1)=2^(j-1)) : i-1=j-1 := by
      by_cases c : i-1=j-1
      · exact c
      · rcases Nat.lt_or_gt_of_ne c with c|c
        · have := Nat.pow_lt_pow_right (by decide : 1<2) c; omega
        · have := Nat.pow_lt_pow_right (by decide : 1<2) c; omega
    have b := dir_not_odd (i-1) (j-k*r)
    have c := dir_not_odd (j-1) (i-k*r)
    unfold dir at e
    split at e <;> repeat' first | split at e | solve | omega | grind

abbrev Word := List Nat
def Legal (d : Nat) : Word → Prop
  | [] => True
  | a::w => Legal d w ∧ a<d

def Xstep (d k x a : Nat) := d*(x%d^(k-1))+a
def Ystep (r k y a : Nat) := y ^^^ dir r k a

def X (d k : Nat) : Word → Nat
  | [] => 0
  | a::w => Xstep d k (X d k w) a

def Y (r k : Nat) : Word → Nat
  | [] => 0
  | a::w => Ystep r k (Y r k w) a

theorem X_change (s : Size r k d) (a : i<d) (x : Nat) :
    Xstep d k x i<d^k ∧ Xstep d k x i%d=i := by
  have m := Nat.mod_lt x (Nat.pow_pos (n:=k-1) (pos s))
  have qr := (Nat.div_mod_unique (a:=Xstep d k x i) (d:=x%d^(k-1)) (c:=i) (pos s)).mpr
    ⟨by unfold Xstep; rw [Nat.add_comm],a⟩
  have h := (Nat.div_lt_iff_lt_mul (pos s)).mp (show Xstep d k x i/d<d^(k-1) by rw [qr.1]; exact m)
  rw [exp_pred s] at h
  exact ⟨h,qr.2⟩

theorem X_bound (s : Size r k d) {w : Word} (a : Legal d w) : X d k w<d^k := by
  cases w with
  | nil => exact Nat.pow_pos (pos s)
  | cons i w => exact (X_change s a.2 _).1

theorem Y_bound (s : Size r k d) {w : Word} (a : Legal d w) : Y r k w<d^k := by
  induction w with
  | nil => exact Nat.pow_pos (pos s)
  | cons i w ih =>
    have x := ih a.1
    have y := dir_bound s a.2
    rw [radix_exp s] at x y ⊢
    exact Nat.xor_lt_two_pow x y

theorem letters (s : Size r k d) (x y : Nat) (u : i<d) (v : j<d) :
    (Xstep d k x i=Xstep d k x j ↔ i=j) ∧
    (Ystep r k y i=Ystep r k y j ↔ i=j) := by
  constructor
  · constructor
    · intro e
      rw [← (X_change s u x).2,e,(X_change s v x).2]
    · intro e; rw [e]
  · constructor
    · intro e
      have h : y ^^^ (y ^^^ dir r k i)=y ^^^ (y ^^^ dir r k j) := congrArg (fun z => y ^^^ z) e
      rw [xor_cancel,xor_cancel] at h
      exact dir_eq h
    · intro e; rw [e]

def mass (Q x y a : Nat) :=
  if a=0 then 2*Q+x else if a=1 then 2*Q+y else
  if a=2 then 2*Q-x else if a=3 then 2*Q-y else 2*Q

theorem kernel (s : Size r k d) {w : Word} (g : Legal d w) :
    let Q := d^k
    let x := X d k w
    let y := Y r k w
    (∀ i, Q<mass Q x y i ∧ mass Q x y i<3*Q) ∧
    total d (mass Q x y)=d*(2*Q) ∧
    mass Q x y 0=2*Q+x ∧ mass Q x y 1=2*Q+y := by
  have bx := X_bound s g
  have byy := Y_bound s g
  dsimp only
  refine ⟨?_,?_,rfl,rfl⟩
  · intro i
    unfold mass
    repeat' first | split | omega
  · have base : total 4 (mass (d^k) (X d k w) (Y r k w))=4*(2*d^k) := by
      simp [total,mass]
      omega
    have t (n : Nat) : total (4+n) (mass (d^k) (X d k w) (Y r k w))=(4+n)*(2*d^k) := by
      induction n with
      | zero => exact base
      | succ n ih =>
        rw [←Nat.add_assoc,total,ih,Nat.add_mul (4+n) 1,Nat.one_mul]
        have q : mass (d^k) (X d k w) (Y r k w) (4+n)=2*d^k := by
          unfold mass
          repeat' first | split | omega
        rw [q]
    have eq := t (d-4)
    have := big s
    rwa [show 4+(d-4)=d by omega] at eq

end Rolling

#print axioms Rolling.big
#print axioms Rolling.pos
#print axioms Rolling.enough
#print axioms Rolling.radix_exp
#print axioms Rolling.exp_pred
#print axioms Rolling.dir_zero
#print axioms Rolling.dir_basis
#print axioms Rolling.dir_bound
#print axioms Rolling.dir_not_odd
#print axioms Rolling.dir_eq
#print axioms Rolling.X_change
#print axioms Rolling.X_bound
#print axioms Rolling.Y_bound
#print axioms Rolling.letters
#print axioms Rolling.kernel
