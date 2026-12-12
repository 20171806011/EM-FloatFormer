import TapeBuild
namespace Reveal
open scoped Classical
variable {O : Type} [Fintype O] {s r t T A c m : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def PhysicalAt (O : Type) (T c : ℕ) :=
  HardSafe (flatSupply 1) (flatSupply c) T O

def FractionAt (K : Type) [Field K] [LinearOrder K] (O : Type) (T c : ℕ) :=
  SoftSafe K (flatSupply 1) (flatSupply c) T O

theorem rate_lower (wide : 2≤Fintype.card O)
    (ok : PhysicalAt O T c) (two : 2≤r) (short : r≤T)
    (room : T-r≤(Fintype.card O)^(r-1)) :
    T-2≤c*r := by
  have z := address_obligation (s:=T-r) (k:=r-2) (n:=r-2) (p:=T-r)
    wide ok (by simp [flatSupply]) (by rwa [show r-2+1=r-1 by omega])
    (by simp [flatSupply];omega) (by simp [flatSupply];omega)
  change c*(T-r)+(T-r+(r-2))≤c*T at z
  rw [Nat.mul_sub] at z
  omega

theorem rate_upper (wide : 2≤Fintype.card O)
    (cuts : ∀ r, 1≤r → r≤T → T≤c*r ∨ (Fintype.card O)^r≤c*r+1) :
    FractionAt K O T c := by
  have total : T≤c*T := by
    by_cases e : T=0
    · simp [e]
    rcases cuts 1 (by omega) (by omega) with h|h
    · exact h.trans (Nat.mul_le_mul_left _ (by omega))
    rw [pow_one] at h
    exact Nat.le_mul_of_pos_left _ (by omega)
  intro I Y fi de S R live z ok
  obtain ⟨w,m⟩ := live
  obtain ⟨x,_⟩ := R.full _ m
  have count := soft_size ok x
  simp [flatSupply] at count
  apply schedule_achieved
  constructor
  · exact count.trans total
  intro y i le
  have card : width (cell R y i)≤T := (Nat.sub_le _ _).trans count
  have bound := uniform_width wide ok (show i+(T-i)=T by omega) y
  change width (cell R y i)+c*i≤c*T
  have eq : c*i+c*(T-i)=c*T := by
    rw [←Nat.mul_add,show i+(T-i)=T by omega]
  by_cases e : i=T
  · rw [e,Nat.sub_self,pow_zero] at bound
    subst i
    omega
  have test := cuts (T-i) (by omega) (by omega)
  omega

theorem at_deadline (wide : 2≤Fintype.card O) (T : ℕ) : FractionAt K O T T :=
  rate_upper wide (fun _ h _ => Or.inl (Nat.le_mul_of_pos_right T h))

theorem physical_exists (wide : 2≤Fintype.card O) (T : ℕ) :
    ∃ c, PhysicalAt O T c := ⟨T,soft_implies_hard (at_deadline (K:=ℚ) wide T)⟩

theorem fraction_exists (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (T : ℕ) : ∃ c, FractionAt F O T c :=
  ⟨T,at_deadline wide T⟩

noncomputable def hardRate (wide : 2≤Fintype.card O) (T : ℕ) :=
  Nat.find (physical_exists wide T)

noncomputable def softRate (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (T : ℕ) :=
  Nat.find (fraction_exists F wide T)

theorem hard_attains (wide : 2≤Fintype.card O) (T : ℕ) :
    PhysicalAt O T (hardRate wide T) := Nat.find_spec (physical_exists wide T)

theorem soft_attains (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (T : ℕ) :
    FractionAt F O T (softRate F wide T) := Nat.find_spec (fraction_exists F wide T)

theorem rate_order (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (T : ℕ) : hardRate wide T≤softRate F wide T :=
  Nat.find_min' (physical_exists wide T) (soft_implies_hard (soft_attains F wide T))

theorem least_soft (wide : 2≤Fintype.card O) (ok : FractionAt K O T c) :
    softRate K wide T≤c := Nat.find_min' (fraction_exists K wide T) ok

#print axioms rate_lower
#print axioms rate_upper
#print axioms at_deadline
#print axioms physical_exists
#print axioms fraction_exists
#print axioms hard_attains
#print axioms soft_attains
#print axioms rate_order
#print axioms least_soft
end Reveal
