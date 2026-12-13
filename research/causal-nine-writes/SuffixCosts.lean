import SplitExpectation
namespace Nine
open Rolling Beacon Bridge Window Switching

variable {k b m n : Nat} {u : Word} {E : Writer b} {out : Report b} {c : Rat → Bool → Rat}

theorem scale_law (k n : Nat) (h : Word) (z : Rat) (f : Word → Rat) :
    weighed k h n (fun u => z*f u)=z*weighed k h n f := by
  unfold weighed
  rw [←scaled_sum]
  apply same_sum
  intro i _
  rw [←Rat.mul_assoc,Rat.mul_comm _ z,Rat.mul_assoc]

theorem fixed_law (k n : Nat) (h : Word) (z : Rat) :
    weighed k h n (fun _ => z)= (↑(96^n:Nat):Rat)*z := by
  have q : weighed k h n (fun _ => z) =
      addRat (8^n) (fun i => z*(actual k h n i:Rat)) :=
    same_sum (fun _ _ => Rat.mul_comm _ _)
  rw [q,scaled_sum,cast_sum,normalization,Rat.mul_comm]

theorem pruned (k m n : Nat) (h : Word) (f : Word → Rat) :
    weighed k h (m+n) (fun w => f (w.drop n)) = (↑(96^n:Nat):Rat)*weighed k h m f := by
  have t := split_law k m n h (fun u _ => f u)
  simp only [fixed_law,scale_law] at t
  exact t

def fullPair (k : Nat) (E : Writer b) (out : Report b) (c : Rat → Bool → Rat) (u v : Word) :=
  addRat k (burstTimed k E out c k [] u)+
    addRat (3*k) (burstTimed k E out c (3*k) (u++[]) v)

def after (k : Nat) (E : Writer b) (out : Report b) (c : Rat → Bool → Rat) (u : Word) :=
  weighed k u (3*k) (fullPair k E out c u)

theorem slotted (k : Nat) (E : Writer b) (out : Report b) (c : Rat → Bool → Rat) :
    fullLoss k E out c [] = weighed k [] k (after k E out c) := by
  have t := split_law k k (3*k) [] (fullPair k E out c)
  rw [show k+3*k=4*k by omega] at t
  simp only [List.append_nil] at t
  exact t

theorem tick_le (E : Writer b) (out : Report b) (s : Separating c) (u w : Word)
    (q : n<3*k) :
    eachCost k E out c (w.drop (3*k-n)++u) ≤ fullPair k E out c u w := by
  have p := (below_sum k (burstTimed k E out c k [] u) (fun _ _ => s.1 _ _)).1
  have r := (below_sum (3*k) (burstTimed k E out c (3*k) (u++[]) w) (fun _ _ => s.1 _ _)).2 n q
  rw [fullPair]
  apply Rat.le_trans _ (show addRat (3*k) (burstTimed k E out c (3*k) (u++[]) w) ≤ _
       from by grind)
  rw [List.append_nil] at r ⊢
  exact r

end Nine

#print axioms Nine.scale_law
#print axioms Nine.fixed_law
#print axioms Nine.pruned
#print axioms Nine.slotted
#print axioms Nine.tick_le
