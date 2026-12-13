import Weld
import Extremal
noncomputable section
namespace Transcript

variable {Ω : Type} {s : Finset Ω}

theorem assign_tape (a b : ℕ) (h : s.card=a+b) :
    ∃ g ⊆ s, g.card=a := Finset.exists_subset_card_eq (by omega)

theorem integer_word (d a b : ℕ) (e : near d b ≤ a) (h : s.card=a+b) :
    realizes s (d+1) ((a:ℝ)-b) := by
  classical
  induction d generalizing a b s with
  | zero =>
    obtain ⟨g,l,m⟩ := assign_tape a b h
    have n : (s\g).card=b := by rw [Finset.card_sdiff_of_subset l,m,h]; omega
    have u : spread s g=(a:ℝ)-b := by rw [spread,m,n]
    have v : b ≤ a := e
    have r : 0 ≤ spread s g := by rw [u]; exact sub_nonneg.mpr (by exact_mod_cast v)
    rw [← u]
    exact weld l r (by simp) (blank _) (blank _)
  | succ d ih =>
    obtain ⟨g,l,m⟩ := assign_tape a b h
    have n : (s\g).card=b := by rw [Finset.card_sdiff_of_subset l,m,h]; omega
    have u : spread s g=(a:ℝ)-b := by rw [spread,m,n]
    have v := (near_large _ _).trans e
    have r : 0 ≤ spread s g := by rw [u]; exact sub_nonneg.mpr (by exact_mod_cast v)
    rw [stable_recursion] at e
    let x := low d b
    let y := high d b
    have p : near d x+x ≤ a := e
    have j : x+y=b := low_high _ _
    have U := ih (s:=g) (a-x) x (by omega) (by omega)
    have V := ih (s:=s\g) x y (threshold d b) (by omega)
    rw [← u]
    apply weld l r _ U V
    rw [ite_eq_right (by omega : d+1≠0),u,Nat.cast_sub (show x ≤ a by omega)]
    have z : (x:ℝ)+y=b := by exact_mod_cast j
    linarith only [z]

theorem attain_bill (t : ℕ) (s : Finset Ω) : realizes s t (ibill t s.card) := by
  cases t with
  | zero => simpa [ibill] using blank s
  | succ d =>
    have x := low_high d s.card
    have y := high_fit d s.card
    have c : (low d s.card:ℝ)+high d s.card=s.card := by exact_mod_cast x
    have f : (ibill (d+1) s.card:ℝ)+2*high d s.card=s.card := by exact_mod_cast y
    rw [show (ibill (d+1) s.card:ℝ)=low d s.card-(high d s.card:ℝ) by linarith only [c,f]]
    exact integer_word d _ _ (threshold d s.card) x.symm

abbrev LaunchPair := Bool × Bool
def evenLaunch : LaunchPair → ℝ := fun _ => 1/4
def turnPair (z : LaunchPair) := combine z.1 z.2

theorem evenLaw : (∀ v, 0 ≤ evenLaunch v) ∧ ∑ u, evenLaunch u=1 := by
  constructor
  · intro v; norm_num [evenLaunch]
  norm_num [evenLaunch,Fintype.sum_prod_type,Fintype.sum_bool]

theorem even_mean (g : LaunchPair → ℝ) :
    avg evenLaunch g=(∑ a : Bool,∑ b : Bool,g (a,b))/4 := by
  simp only [avg,evenLaunch,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

theorem bill_witness (t : ℕ) (s : Finset Ω) (D : ℝ) (e : (ibill t s.card:ℝ) ≤ 4*D*s.card) :
    (∃ P : LaunchPair → Plan Ω t, safeAudit ones s evenLaunch P flexible D) ∧
    (∃ Q : LaunchPair → Plan Ω t, safeTotal ones s evenLaunch Q D) := by
  obtain ⟨⟨P,c⟩,⟨Q,d⟩⟩ := attain_bill t s
  constructor
  · refine ⟨fun u => P (turnPair u),?_⟩
    intro h
    have v := congrArg (fun x : ℝ => x*(ibill t s.card:ℝ)) (four_floor h true)
    rw [even_mean,ones_card]
    simp only [Fintype.sum_bool,turnPair] at v ⊢
    linarith only [v,e,c h (combine true true),c h (combine true false),
      c h (combine false true),c h (combine false false)]
  refine ⟨fun u => Q (turnPair u) initial,?_⟩
  intro h A
  have k (a b : Bool) := d h (combine a b) initial (A (a,b))
  simp only [board_start,sub_zero] at k
  have v := congrArg (fun x : ℝ => x*(ibill t s.card:ℝ)) (four_floor h (parity initial t))
  rw [even_mean,ones_card]
  simp only [Fintype.sum_bool,turnPair] at v ⊢
  linarith only [v,e,k true true,k true false,k false true,k false false]

end Transcript
end

#print axioms Transcript.assign_tape
#print axioms Transcript.integer_word
#print axioms Transcript.attain_bill
#print axioms Transcript.evenLaw
#print axioms Transcript.even_mean
#print axioms Transcript.bill_witness
