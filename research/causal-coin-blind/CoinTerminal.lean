import CoinLate
import CoinResidue
import CoinFrontier

noncomputable section
namespace Needle

variable {T w : ℕ}

def TerminalRoom (w T : ℕ) :=
  ∃ (S : Type) (_ : Fintype S) (D : Device S),
    Fintype.card S ≤ w ∧ Mean D mix truth T (1/16) ∧ ByCount D T

theorem terminal_necessary (q : TerminalRoom w T) : T < 386*w^2 := by
  obtain ⟨S,s,D,n,p,c⟩ := q
  have : Nonempty S := ⟨D.start⟩
  exact lt_of_not_ge fun h => late_split (Fintype.card_pos.trans_le n) n h (p T le_rfl) c

theorem terminal_suffices (T : ℕ) : TerminalRoom (60*scale T) T := by
  rcases lt_or_ge (scale T) 20 with q|q
  · have a := (scale_bounds T).2
    have r : T+1 ≤ 60*scale T := by nlinarith
    let D := machine (T+1) (by omega)
    have f (x : Word) (l : x.length ≤ T) : out D x = truth x :=
      sub_eq_zero.mp (abs_nonpos_iff.mp (exact_counter (by omega) (by omega : T < T+1) x l))
    refine ⟨Fin (T+1),inferInstance,D,by simpa using r,?_,?_⟩
    · intro t g
      rw [exact_risk (D := D) (T := t) (fun x l => f x (l.le.trans g))]
      norm_num
    intro x y h l k
    rw [f x h.le,f y l.le,truth,truth,score,score,h,l,k]
  obtain ⟨g,v,u,s⟩ := modulus T q
  refine ⟨Tag × Fin g,inferInstance,modMachine T (5*scale T) v,?_,?_,?_⟩
  · rw [Fintype.card_prod,tag_size,Fintype.card_fin]
    omega
  · intro t k
    rcases lt_or_eq_of_le k with l|l
    · rw [mod_early _ _ l]
      exact (mean_forever _).trans (by norm_num)
    rw [l]
    exact windows_ok (mod_bound v s)
  intro x y a b k
  rw [mod_final _ _ x a,mod_final _ _ y b,k]

end Needle

#print axioms Needle.terminal_necessary
#print axioms Needle.terminal_suffices
