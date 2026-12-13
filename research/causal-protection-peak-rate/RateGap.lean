import PairWitness
namespace Reveal
variable {J X O : Type} [Fintype J] [DecidableEq J] [Fintype O]
variable {S : Book J} {P : Process S X O} {s k r t T c m A : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {q : X → ℕ → J → K}

theorem compare_total (wide : 2≤Fintype.card O)
    (ok : SoftOn P (flatSupply 1) T q) (stop : s+r=T) (x : X) :
    width (cell P x s)≤pairWidth (Fintype.card O) s r (r/2)+r := by
  let N := pairCount (Fintype.card O) r (r/2)
  have h := charge_width wide ok stop x
  rw [exhausted_bill] at h
  have size := soft_size ok x
  simp [flatSupply] at size
  have d : width (cell P x s)≤T := (Nat.sub_le _ _).trans size
  unfold pairWidth
  rw [show r-2*(r/2)=r%2 by omega]
  rcases le_total s N with low|high
  · rw [min_eq_left low]
    omega
  rw [min_eq_right high]
  apply Nat.le_of_mul_le_mul_left (c:=Fintype.card O+1) _ (by omega)
  apply h.trans
  unfold N
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

theorem one_extra (wide : 2≤Fintype.card O)
    (ok : PhysicalAt O T c) : FractionAt K O T (c+1) := by
  intro I Y fi de C R live z g
  obtain ⟨w,h⟩ := live
  obtain ⟨x,_⟩ := R.full _ h
  apply schedule_achieved
  constructor
  · have d := soft_size g x
    simp only [flatSupply,one_mul] at d
    exact d.trans (Nat.le_mul_of_pos_left T (by omega))
  intro y i le
  have stop : i+(T-i)=T := by omega
  have h := uniform_obligation (r:=T-i) (L:=(T-i)/2) wide ok stop (by omega)
  have bound := (compare_total wide g stop y).trans (Nat.add_le_add_right h (T-i))
  change width (cell R y i)+(c+1)*i≤(c+1)*T
  have e : (c+1)*T=(c+1)*i+c*(T-i)+(T-i) := by
    calc
      _ = (c+1)*(i+(T-i)) := by rw [stop]
      _ = _ := by ring
  omega

theorem uniform_gap (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (T : ℕ) :
    hardRate wide T≤softRate F wide T ∧ softRate F wide T≤hardRate wide T+1 :=
  ⟨rate_order F wide T,least_soft wide (one_extra wide (hard_attains wide T))⟩

theorem mid_lower (wide : 2≤Fintype.card Bool) :
    208≤hardRate wide 2500 := by
  have h := uniform_obligation (s:=2488) (r:=12) (L:=2) wide (hard_attains wide 2500)
    (by decide) (by decide)
  rw [show pairWidth (Fintype.card Bool) 2488 12 2=2496 by decide] at h
  omega

#print axioms compare_total
#print axioms one_extra
#print axioms uniform_gap
#print axioms mid_lower
end Reveal
