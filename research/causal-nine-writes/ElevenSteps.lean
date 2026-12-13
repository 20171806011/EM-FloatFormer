import BridgeWords
namespace Nine
open Rolling Beacon Bridge Window Switching

variable {k n : Nat} {u v : Word}

def minMass (k : Nat) (u v : Word) (n i : Nat) :=
  min (actual k u n i) (actual k v n i)

theorem eleven : ∀ n : Fin 12,
    (40*1000^n.val)*(8*96^n.val) < 3*(113*95520^n.val) := by decide +kernel

theorem common_law (p : 0<k) (a : Legal 8 u) (c : Legal 8 v) (l : n≤3*k)
    (s : n<12)
    (z : ∀ i, i<n → (track (hard k) u).testBit i=(track (hard k) v).testBit i) :
    2*96^n<3*total (8^n) (minMass k u v n) := by
  have each (i : Nat) (_ : i<8^n) :
      113*bridgeMass k u v (digits 8 n i) ≤ 40*1000^n*
        (minMass k u v n i+actual k u n i+actual k v n i) := by
    obtain ⟨j,f⟩ := digits_ok (by decide :0<8) i n
    have r := square_ceiling k u v j
    rw [f] at r
    exact scalar_floor _ _ _ _ r
  have t := le_sum each
  rw [sum_scale,sum_scale,sum_add,sum_add,normalization,normalization] at t
  have r := Nat.mul_le_mul_left 113 (bridge_floor p a c l z)
  have q := Nat.lt_of_lt_of_le (eleven ⟨n,s⟩) (Nat.mul_le_mul_left 3 (Nat.le_trans r t))
  dsimp only at q
  rw [Nat.mul_left_comm 3] at q
  have b := Nat.lt_of_mul_lt_mul_left q
  omega

end Nine

#print axioms Nine.eleven
#print axioms Nine.common_law
