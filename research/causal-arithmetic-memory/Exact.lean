import Canonical
import Denominator
noncomputable section
namespace Reference

variable {w ε : ℝ} {d : ℕ}

abbrev ExactIndex (d : ℕ) := Bool × Bool × Fin (3*d)
def exactTest (w : ℝ) (d : ℕ) (i : ExactIndex d) :=
  test w i.1 i.2.1 ((i.2.2.val:ℝ)/(3*d))

theorem coord_denom (p : Denom w d) (r : Bool) : ∃ j : ℤ, coord w r * d = j := by
  obtain ⟨_,j,u⟩ := p
  cases r
  · exact ⟨j,u⟩
  refine ⟨(d:ℤ)-j,?_⟩
  simp only [coord,ite_true,Int.cast_sub,Int.cast_natCast]; linarith

theorem exact_index (p : Denom w d) (r s : Bool) (k m : ℤ) (t : ℝ)
    (e : 3*t=m-3*coord w r*k) (l : 0 < t) (u : t < 1) :
    ∃ i : ExactIndex d, exactTest w d i = test w r s t := by
  obtain ⟨a,g⟩ := coord_denom p r
  have f : (0:ℝ) < d := by exact_mod_cast p.1
  let j := m*(d:ℤ)-3*a*k
  have v : (j:ℝ) = 3*t*d := by
    simp only [j,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    rw [e,← g]; ring
  have h : 0 ≤ j := by exact_mod_cast (show (0:ℝ) ≤ j by rw [v]; positivity)
  have b : j < 3*(d:ℤ) := by
    have y : (j:ℝ) < 3*d := by rw [v]; linarith [mul_lt_mul_of_pos_right u f]
    exact_mod_cast y
  refine ⟨(r,s,⟨j.toNat,by omega⟩),?_⟩
  have y : (j.toNat:ℝ)/(3*d) = t := by
    have i : (j.toNat:ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg h
    rw [i,v]; field_simp
  simp only [exactTest,y]

theorem exact_upper (h : Cal w) (p : Denom w d) : Labels (mark w) ((12*d)^2+1) := by
  have n : Fintype.card (ExactIndex d) = 12*d := by
    simp [ExactIndex]; ring
  have z := arrange (f:=exactTest w d) (fun i => test_aff _ _ _ _)
  rw [n] at z
  apply change_labels (g:=state) z
  intro a b eq
  funext v
  simp only [mark,state,drive_cons]
  apply suffices_active h (reachable a) (reachable b) v
  intro r s k m t _ _ e lo hi
  obtain ⟨i,g⟩ := exact_index p r s k m t e lo hi
  rw [← g]
  exact congrFun eq i

def FiniteRisk (w ε : ℝ) := ∃ (M : Type) (_ : Fintype M)
  (C : Machine M (Fin 3)), Works C w ε

theorem exact_iff (h : Cal w) : FiniteRisk w 0 ↔ Rational w := by
  constructor
  · rintro ⟨M,inst,C,t⟩
    exact exact_only_rational h t
  rintro ⟨d,p⟩
  obtain ⟨inst,_⟩ := bounded (exact_upper h p)
  exact ⟨_,inst,_,works_exact w⟩

def PassiveRisk (w ε : ℝ) := ∃ (M : Type) (_ : Fintype M)
  (C : Machine M (Fin 3)), (∀ i r, C.readout i r=C.readout i false) ∧ Works C w ε

theorem passive_iff (h : Cal w) : PassiveRisk w ε ↔ limit w ≤ ε := by
  constructor
  · rintro ⟨M,_,C,p,t⟩
    apply (full_old_iff h).mp
    refine ⟨fun a => table C (tag C a) false,?_⟩
    intro a
    have u : (fun _ : Bool => table C (tag C a) false) = table C (tag C a) :=
      funext fun r => congrArg C.answer (p (tag C a) r).symm
    rw [u]; exact t a
  intro e
  let f := mark (1/2)
  have p : Denom (1/2) 2 := ⟨by decide,1,by norm_num⟩
  obtain ⟨inst,_⟩ := bounded (exact_upper (by norm_num [Cal]) p)
  have k (z : XY) (r : Bool) : readAt (1/2) z r=mid z := by
    cases r <;> simp [readAt,linear,coord,orient,mid] <;> ring
  refine ⟨_,inst,compile (1/2) f,?_,?_⟩
  · intro i r
    simp only [compile,store,k]
  intro a
  have q : answer (1/2) (state a) = fun _ => act (mid (state a)) := by
    funext r j; simp only [answer,k]
  rw [canonical_exact (1/2) a,q,bare_opt]
  exact (advantage_le h (reachable a)).trans e

end Reference

#print axioms Reference.coord_denom
#print axioms Reference.exact_index
#print axioms Reference.exact_upper
#print axioms Reference.exact_iff
#print axioms Reference.passive_iff
