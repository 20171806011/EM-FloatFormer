import Cube
namespace Rolling

variable {d r k b t : Nat}

theorem bernoulli (a n : Nat) : (a+n)*a^n≤a*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have diff : (a+n+1)*a≤(a+n)*(a+1) := by
      rw [Nat.add_mul (a+n) 1 a,Nat.mul_add (a+n) a 1,Nat.one_mul,Nat.mul_one]
      omega
    rw [Nat.pow_succ,Nat.pow_succ,←Nat.add_assoc]
    calc
      _ = ((a+n+1)*a)*a^n := by ac_rfl
      _ ≤ ((a+n)*(a+1))*a^n := Nat.mul_le_mul_right _ diff
      _ = ((a+n)*a^n)*(a+1) := by ac_rfl
      _ ≤ a*(a+1)^n*(a+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

theorem reverse_bernoulli (a n : Nat) :
    a*(a+1)^n ≤ a*a^n+n*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have more : a*(a+1)^n≤(a+1)^(n+1) := by
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    calc
      _ = a*(a+1)^n*a+a*(a+1)^n := by
        rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_add,Nat.mul_one]
      _ ≤ (a*a^n+n*(a+1)^n)*a+(a+1)^(n+1) := Nat.add_le_add (Nat.mul_le_mul_right a ih) more
      _ = a*a^(n+1)+n*((a+1)^n*a)+(a+1)^(n+1) := by
        rw [Nat.pow_succ a n,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
      _ ≤ a*a^(n+1)+n*( (a+1)^(n+1))+(a+1)^(n+1) := by
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left n
          (by rw [Nat.mul_comm]; exact more)) _) _
      _ = _ := by rw [Nat.succ_mul,Nat.add_assoc]

theorem rise (b k : Nat) (h : 0<t) :
    (b+k)*(t*b)^(t*k) ≤ b*(t*b+1)^(t*k) := by
  have q := bernoulli (t*b) (t*k)
  rw [←Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc t b] at q
  exact Nat.le_of_mul_le_mul_left q h

theorem fall (t : Nat) (h : 0<b) (m : 1≤t) :
    (t-1)*(t*b+1)^b ≤ t*(t*b)^b := by
  have q := reverse_bernoulli (t*b) b
  rw [Nat.mul_comm t b,Nat.mul_assoc,Nat.mul_assoc b t,←Nat.mul_add] at q
  have z := Nat.le_of_mul_le_mul_left q h
  rw [Nat.mul_comm b t] at z
  have e : t*(t*b+1)^b=(t-1)*(t*b+1)^b+(t*b+1)^b := by
    rw [←Nat.succ_mul,show (t-1).succ=t by omega]
  rw [e] at z
  omega

/-- Rational upper envelopes for the exponential term, for all t≥2.
No limits, real arithmetic, or approximation oracle are used here. -/
theorem envelope (k : Nat) (h : 0<b) (ht : 2≤t) :
    (b+k)^b*(t-1)^(t*k) ≤ b^b*t^(t*k) := by
  have tp : 0<t := by omega
  have z := Nat.pow_le_pow_left (rise b k tp) b
  have y := Nat.pow_le_pow_left (fall t h (by omega)) (t*k)
  rw [Nat.mul_pow _ _ b,Nat.mul_pow b _ b,←Nat.pow_mul,←Nat.pow_mul] at z
  rw [Nat.mul_pow _ _ (t*k),Nat.mul_pow t _ (t*k),←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm b (t*k)] at y
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=t*k*b) (Nat.mul_pos tp h))
  calc
    _ = (t-1)^(t*k)*((b+k)^b*(t*b)^(t*k*b)) := by ac_rfl
    _ ≤ (t-1)^(t*k)*(b^b*(t*b+1)^(t*k*b)) := Nat.mul_le_mul_left _ z
    _ = b^b*((t-1)^(t*k)*(t*b+1)^(t*k*b)) := by ac_rfl
    _ ≤ b^b*(t^(t*k)*(t*b)^(t*k*b)) := Nat.mul_le_mul_left _ y
    _ = _ := by ac_rfl

theorem rolling_bound (s : Size r k d) (ctrl : Weak d (X d k) b) (ht : 2≤t) :
    d*k*(t-1)^t ≤ b*t^t := by
  have p := x_fanout s ctrl
  have q := s.room
  have u := enough s
  have v := s.slots
  have kb : k≤b := by omega
  have h : 0<b := by omega
  have z := weighted_bound (two_times s).1 ctrl kb
  have y := envelope k h ht
  apply (Nat.pow_le_pow_iff_left (show k≠0 by omega)).mp
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=b) h)
  calc
    _ = (t-1)^(t*k)*(d^k*(b^b*k^k)) := by ac_rfl
    _ ≤ (t-1)^(t*k)*(b^k*(b+k)^b) := Nat.mul_le_mul_left _ z
    _ = b^k*((b+k)^b*(t-1)^(t*k)) := by ac_rfl
    _ ≤ b^k*(b^b*t^(t*k)) := Nat.mul_le_mul_left _ y
    _ = _ := by ac_rfl

theorem third (s : Size r k d) (ctrl : Weak d (X d k) b) :
    d*k < 3*b := by
  have q := rolling_bound s ctrl (t:=6) (by decide)
  change d*k*15625 ≤ b*46656 at q
  have p := Nat.mul_pos (pos s) (show 0<k by have := s.slots; omega)
  omega

theorem square_room (n : Nat) : (n+5)*(n+5) < 2^(n+5) := by
  induction n with
  | zero => decide
  | succ n ih =>
    let a := n+5
    have h : a*a<2^a := ih
    have t : 5*a≤a*a := Nat.mul_le_mul_right a (by unfold a; omega)
    have p : 5≤a := by unfold a; omega
    change (a+1)*(a+1)<2^(a+1)
    rw [Nat.pow_succ,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem witness_size (m : Nat) : Size (3*m+5) (3*m+5) (2^(3*m+5)) :=
  ⟨by omega,by omega,rfl,by have := square_room (3*m); omega⟩

theorem unbounded (m b : Nat) (ctrl : Weak (2^(3*m+5)) (X (2^(3*m+5)) (3*m+5)) b) :
    m*(2^(3*m+5)-1) < b := by
  have q := third (witness_size m) ctrl
  let d := 2^(3*m+5)
  change d*(3*m+5)<3*b at q
  have z := Nat.mul_le_mul_left m (Nat.sub_le d 1)
  rw [Nat.mul_add,Nat.mul_comm d (3*m),Nat.mul_assoc] at q
  change m*(d-1)<b
  omega

end Rolling

#print axioms Rolling.bernoulli
#print axioms Rolling.reverse_bernoulli
#print axioms Rolling.rise
#print axioms Rolling.fall
#print axioms Rolling.envelope
#print axioms Rolling.rolling_bound
#print axioms Rolling.third
#print axioms Rolling.square_room
#print axioms Rolling.witness_size
#print axioms Rolling.unbounded
