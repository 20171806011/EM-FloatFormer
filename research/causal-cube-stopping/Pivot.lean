import PrivateLower
noncomputable section
namespace Transcript

variable {Ω : Type} [DecidableEq Ω] {n : ℕ} {s g : Finset Ω}

def bitOf (g : Finset Ω) (x : Bool) (i : Ω) := if i∈g then x else !x

theorem cut_same (l : g ⊆ s) (x : Bool) : cut s (bitOf g x) x=g := by
  ext i
  by_cases e : i∈g
  · simp [cut,bitOf,e,l e]
  cases x <;> simp [cut,bitOf,e]

theorem cut_other (x : Bool) : cut s (bitOf g x) (!x)=s\g := by
  ext i
  by_cases e : i∈g
  · cases x <;> simp [cut,bitOf,e]
  simp [cut,bitOf,e]

def spread (s g : Finset Ω) : ℝ := (g.card:ℝ)-(s\g).card

theorem bit_bias (l : g ⊆ s) (x : Bool) :
    bias ones s (bitOf g x)=dir x*spread s g := by
  have u := cut_other (s:=s) (g:=g) x
  cases x <;> simp only [Bool.not_true,Bool.not_false] at u <;>
    rw [bias,u,cut_same l,ones_card,ones_card] <;> norm_num [spread,dir]

def routed (x : Bool) (L R : Plan Ω n) (a : Bool) := if a=x then L else R

def pivot (g : Finset Ω) (j : World) (L R : Bool → Plan Ω n) : Plan Ω (n+1) :=
  .act (fun q => bitOf g (j q)) (fun q a _ => routed (j q) (L q) (R q) a)

theorem branch_cap (l : g ⊆ s) (x : Bool) (L R : Plan Ω n)
    (F : Finset Ω → Plan Ω n → ℝ) :
    (mix fun a _ => F (cut s (bitOf g x) a) (routed x L R a))=F g L+F (s\g) R := by
  have u := cut_other (s:=s) (g:=g) x
  cases x <;> simp only [Bool.not_true,Bool.not_false] at u <;>
    simp [mix,u,cut_same l,routed] <;> ring

theorem signed_cap (l : g ⊆ s) (x : Bool) (L R : Plan Ω n)
    (d : Bool → Bool → Ask n) (h : World) (r t : ℝ)
    (u : ∀ A, r ≤ edge ones h g L A) (v : ∀ A, t ≤ edge ones h (s\g) R A) :
    r+t ≤ mix (fun a z => edge ones h (cut s (bitOf g x) a) (routed x L R a) (d a z)) := by
  have k := cut_other (s:=s) (g:=g) x
  cases x <;> simp only [Bool.not_true,Bool.not_false] at k <;>
    simp only [mix,k,cut_same l,routed,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true] <;>
    linarith only [u (d true true),u (d true false),u (d false true),u (d false false),
      v (d true true),v (d true false),v (d false true),v (d false false)]

theorem immediate_cap (h o : World) {c : ℝ} (p : 0 ≤ c) :
    adverse h (dir (o false)*c) (dir (o true)*c) = -terminal h o true*c := by
  simp only [adverse,terminal,ite_true,delta,← max_neg_neg,max_mul_of_nonneg _ _ p,
    ← mul_assoc,neg_mul]

end Transcript
end

#print axioms Transcript.cut_same
#print axioms Transcript.cut_other
#print axioms Transcript.bit_bias
#print axioms Transcript.branch_cap
#print axioms Transcript.signed_cap
#print axioms Transcript.immediate_cap
