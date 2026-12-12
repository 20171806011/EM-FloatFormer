import CoinMarkov

noncomputable section
namespace Needle

variable {S : Type} [Fintype S] (q : S → ℝ) (h : Fintype.card S ≤ 2)

/-- At time three the four targets have numerators 15,21,35,41 over 56. -/
def pen (q : S → ℝ) (i : S) (a : ℝ) := |q i-a/56|

omit [Fintype S] in
theorem charge_nn (i : S) (a : ℝ) : 0 ≤ pen q i a := abs_nonneg _

omit [Fintype S] in
theorem two_charges (i : S) (a b : ℝ) :
    (b-a)/56 ≤ pen q i a + pen q i b := by
  unfold pen
  linarith only [le_abs_self (q i-a/56),neg_le_abs (q i-b/56)]

include h in
theorem quartet (a b c d : S) :
    12/56 ≤ pen q a 15 + pen q b 21 + pen q c 35 + pen q d 41 := by
  by_cases u : a = b
  · by_cases v : c = d
    · subst b;subst d
      linarith only [two_charges q a 15 21,two_charges q c 35 41]
    rcases at_most_two h a c d with x|x|x
    · subst c
      linarith only [two_charges q a 15 35,charge_nn q b 21,charge_nn q d 41]
    · subst d
      linarith only [two_charges q a 15 41,charge_nn q b 21,charge_nn q c 35]
    exact (v x).elim
  rcases at_most_two h a b c with x|x|x
  · exact (u x).elim
  · subst c
    linarith only [two_charges q a 15 35,charge_nn q b 21,charge_nn q d 41]
  subst c
  linarith only [two_charges q b 21 35,charge_nn q a 15,charge_nn q d 41]

include h in
theorem locked (a m d : S) :
    48/56 ≤ pen q a 15 + 3*pen q m 21 + 3*pen q m 35 + pen q d 41 := by
  have v := two_charges q m 21 35
  rcases at_most_two h a m d with x|x|x
  · subst a
    linarith only [v,two_charges q m 15 35,charge_nn q m 21,charge_nn q d 41]
  · subst d
    linarith only [v,two_charges q a 15 41]
  subst d
  linarith only [v,two_charges q m 21 41,charge_nn q m 35,charge_nn q a 15]

/- One equality at time two forces one of three kinds of repeated
decision at time three. No accuracy at the earlier cuts is assumed. -/
include h in
theorem grouped_loss (a b₁ b₂ b₃ c₁ c₂ c₃ d : S)
    (g : b₁ = c₁ ∨ b₂ = c₂ ∨ (a = c₂ ∧ b₁ = d)) :
    120/56 ≤ 7*pen q a 15 + 3*(pen q b₁ 21 + pen q b₂ 21 + pen q b₃ 21)
      + 3*(pen q c₁ 35 + pen q c₂ 35 + pen q c₃ 35) + 7*pen q d 41 := by
  rcases g with e|e|⟨e,f⟩
  · subst c₁
    linarith only [locked q h a b₁ d,quartet q h a b₂ c₂ d,quartet q h a b₃ c₃ d]
  · subst c₂
    linarith only [locked q h a b₂ d,quartet q h a b₁ c₁ d,quartet q h a b₃ c₃ d]
  subst c₂
  subst b₁
  linarith only [two_charges q a 15 35,two_charges q d 21 41,charge_nn q a 15,
    charge_nn q d 41,charge_nn q b₂ 21,charge_nn q b₃ 21,charge_nn q c₁ 35,charge_nn q c₃ 35]

include h in
theorem third_lower (D : Device S) : 15/224 ≤ risk D mix truth 3 := by
  let s (i j k : Bool) := state D [i,j,k]
  have r : s false false true = s false true true ∨
      s false true false = s true true false ∨
      s false false false = s true true false ∧ s false false true = s true true true := by
    have g (a b c d e : Bool) (v : state D [a,b] = state D [c,d]) :
        s a b e = s c d e := by
      have u := one_write D [a,b] e
      have w := one_write D [c,d] e
      exact u.trans ((congrArg (fun x => D.write 2 x e) v).trans w.symm)
    rcases at_most_two h (state D [false,false]) (state D [false,true])
        (state D [true,true]) with e|e|e
    · exact Or.inl (g _ _ _ _ _ e)
    · exact Or.inr (Or.inr ⟨g _ _ _ _ _ e,g _ _ _ _ _ e⟩)
    exact Or.inr (Or.inl (g _ _ _ _ _ e))
  have a := grouped_loss (D.read 3) h (s false false false) (s false false true)
    (s false true false) (s true false false) (s false true true) (s true true false)
    (s true false true) (s true true true) r
  norm_num [s,pen,risk,nodes,loss,out,mix,iid,pbit,truth,curve,posterior,odds,score,heads,bit] at a ⊢
  linarith only [a]

end Needle

#print axioms Needle.charge_nn
#print axioms Needle.two_charges
#print axioms Needle.quartet
#print axioms Needle.locked
#print axioms Needle.grouped_loss
#print axioms Needle.third_lower
