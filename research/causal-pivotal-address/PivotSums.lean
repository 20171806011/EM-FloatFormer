import Init
namespace Pivotal

def sigma : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => sigma n f + f n

variable {m n : Nat} {f g : Nat → Nat}

theorem same (h : ∀ i, i<n → f i=g i) : sigma n f = sigma n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sigma,sigma,ih (fun i t => h i (by omega)),h n (by omega)]

theorem mono (h : ∀ i, i<n → f i≤g i) : sigma n f ≤ sigma n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sigma,sigma]
    exact Nat.add_le_add (ih (fun i t => h i (by omega))) (h n (by omega))

theorem constant (n v : Nat) : sigma n (fun _ => v)=n*v := by
  induction n with
  | zero => simp [sigma]
  | succ n ih => rw [sigma,ih,Nat.succ_mul]

theorem linear (n v : Nat) (f : Nat → Nat) :
    sigma n (fun i => v*f i)=v*sigma n f := by
  induction n with
  | zero => simp [sigma]
  | succ n ih => rw [sigma,ih,sigma,Nat.mul_add]

theorem unionSum (n : Nat) (f g : Nat → Nat) :
    sigma n (fun i => f i + g i)=sigma n f + sigma n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sigma,sigma,sigma,ih]; omega

theorem exchange (n m : Nat) (f : Nat → Nat → Nat) :
    sigma n (fun i => sigma m (f i))=sigma m (fun j => sigma n (fun i => f i j)) := by
  induction n with
  | zero => simp [sigma,constant]
  | succ n ih =>
    rw [sigma,ih]
    simp only [sigma,unionSum]

theorem slice (n m : Nat) (f : Nat → Nat) :
    sigma (n+m) f=sigma n f + sigma m (fun i => f (n+i)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [←Nat.add_assoc,sigma,ih,sigma,Nat.add_assoc]

theorem rectangle (d n : Nat) (f : Nat → Nat) :
    sigma (d*n) f=sigma n (fun i => sigma d (fun j => f (d*i+j))) := by
  induction n with
  | zero => simp [sigma]
  | succ n ih => rw [Nat.mul_succ,slice,ih]; rfl

theorem leading (n : Nat) (f : Nat → Nat) :
    sigma (n+1) f=f 0+sigma n (fun i => f (i+1)) := by
  rw [Nat.add_comm n 1,slice]
  simp only [sigma,Nat.zero_add,Nat.add_comm 1]

theorem item {i : Nat} (l : i<n) (f : Nat → Nat) : f i≤sigma n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sigma]
    by_cases q : i=n
    · rw [q];omega
    · have := ih (by omega);omega

end Pivotal

#print axioms Pivotal.same
#print axioms Pivotal.mono
#print axioms Pivotal.constant
#print axioms Pivotal.linear
#print axioms Pivotal.unionSum
#print axioms Pivotal.exchange
#print axioms Pivotal.slice
#print axioms Pivotal.rectangle
#print axioms Pivotal.leading
#print axioms Pivotal.item
