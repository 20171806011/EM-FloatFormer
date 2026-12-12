import Interval
namespace Reveal
open Finset
variable {J : Type} {a b c x y : Truth J}

theorem equal_left (x y : Truth J) : Between x y x := fun _ _ => rfl
theorem equal_right (x y : Truth J) : Between x y y := fun _ e => e.symm

theorem two_values : ∀ i j k : Bool, (i=j → k=i) → k=i ∨ k=j := by decide +kernel
theorem opposite : ∀ i j k : Bool, i≠j → i≠k → j=k := by decide +kernel

theorem order_trans (h : Between x b a) (g : Between x c b) : Between x c a :=
  fun j e => h j (g j e).symm

theorem order_mid (h : Between x b a) (g : Between x c b) : Between a c b := by
  intro j e
  rcases two_values _ _ _ (g j) with same|same
  · exact same.trans (h j same.symm).symm
  · exact same.trans e.symm

theorem turn (inside : Between x y a) (un : Between y a b) : Between x b a := by
  intro j e
  rcases two_values _ _ _ (inside j) with same|same
  · exact same
  · exact same.trans ((un j same.symm).symm.trans e.symm)

theorem minimal (split : Between a b x) (left : Between x a c) (right : Between x b c) :
    c=x := by
  funext j
  rcases two_values _ _ _ (split j) with p|p
  · exact left j p
  · exact right j p

theorem unique_corner (ba : Between x y b) (ca : Between x y c)
    (u : Between a b x) (v : Between a b y)
    (u' : Between a c x) (v' : Between a c y) : b=c := by
  funext j
  by_cases eq : x j=y j
  · exact (ba j eq).trans (ca j eq).symm
  apply opposite (a j)
  · exact fun e => eq ((u j e).trans (v j e).symm)
  · exact fun e => eq ((u' j e).trans (v' j e).symm)

def Axis (x a b : Truth J) := Between x b a ∨ Between x a b

def Chain (C : Book J) :=
  ∃ x∈C, ∀ a∈C, ∀ b∈C, Axis x a b

variable {C : Book J}
theorem chain_rule (ok : Chain C) : Triple C := by
  obtain ⟨u,_,h⟩ := ok
  intro a ha b hb c hc
  rcases h a ha b hb with ab|ba <;>
    rcases h b hb c hc with bc|cb <;>
    rcases h a ha c hc with ac|ca
  · exact Or.inr (Or.inl (order_mid ab bc))
  · exact Or.inr (Or.inl (order_mid ab bc))
  · exact Or.inl (order_mid ac cb)
  · exact Or.inr (Or.inr (swap.mp (order_mid ca ab)))
  · exact Or.inr (Or.inr (order_mid ba ac))
  · exact Or.inl (swap.mp (order_mid bc ca))
  · exact Or.inr (Or.inl (swap.mp (order_mid cb ba)))
  · exact Or.inr (Or.inl (swap.mp (order_mid cb ba)))

theorem corners (ok : Triple C) (u : x∈C) (v : y∈C)
    (all : ∀ w∈C, Between x y w) (ha : a∈C) (hb : b∈C) (off : ¬Axis x a b) :
    Between a b x ∧ Between a b y := by
  constructor
  · rcases ok x u a ha b hb with h|h|h
    · exact (off (Or.inr h)).elim
    · exact (off (Or.inl h)).elim
    · exact h
  · rcases ok y v a ha b hb with h|h|h
    · exact (off (Or.inl (turn (all a ha) h))).elim
    · exact (off (Or.inr (turn (all b hb) h))).elim
    · exact h

theorem only_four (ok : Triple C) (u : x∈C) (v : y∈C)
    (all : ∀ w∈C, Between x y w) (ha : a∈C) (hb : b∈C) (off : ¬Axis x a b)
    (hc : c∈C) : c=x ∨ c=y ∨ c=a ∨ c=b := by
  obtain ⟨m,n⟩ := corners ok u v all ha hb off
  by_cases h : Axis x a c
  · by_cases g : Axis x b c
    · rcases h with h|h <;> rcases g with g|g
      · have inside := swap.mp (all c hc)
        exact Or.inr (Or.inl (minimal n (turn inside h) (turn inside g)))
      · exact (off (Or.inl (order_trans h g))).elim
      · exact (off (Or.inr (order_trans g h))).elim
      · exact Or.inl (minimal m h g)
    · obtain ⟨p,q⟩ := corners ok u v all hb hc g
      exact Or.inr (Or.inr (Or.inl (unique_corner (all c hc) (all a ha) p q
        (swap.mp m) (swap.mp n))))
  · obtain ⟨p,q⟩ := corners ok u v all ha hc h
    exact Or.inr (Or.inr (Or.inr (unique_corner (all c hc) (all b hb) p q m n)))

#print axioms equal_left
#print axioms equal_right
#print axioms two_values
#print axioms opposite
#print axioms order_trans
#print axioms order_mid
#print axioms turn
#print axioms minimal
#print axioms unique_corner
#print axioms chain_rule
#print axioms corners
#print axioms only_four
end Reveal
