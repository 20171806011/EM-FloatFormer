import Bins
noncomputable section
namespace Gate

variable {I : Type} [Fintype I] {h z x B C m d t : ℝ}

theorem tally (l : Line h z x B C) (hp : 0 < h) (zp : 0 < z) (e : h+z=1)
    {j : ℕ} (knot : x=j*z) (u v w : I → ℕ) (nonempty : ∀ i, 0 < u i+v i+w i)
    (n : (Fintype.card I:ℝ)=m+d) (a : ((∑ i,u i : ℕ):ℝ)=m-t)
    (b : ((∑ i,v i : ℕ):ℝ)=t) (c : ((∑ i,w i : ℕ):ℝ)=t) :
    m+d*C+t*(z/h-B*z) ≤ ∑ i,1/cargo h z (u i) (v i) (w i) := by
  have y := reciprocal_certificate l hp zp e knot u v w nonempty
  rw [n,a,b,c] at y
  have eq : z/h=1/h-1 := by field_simp;linarith
  rw [eq]
  apply le_trans _ y
  exact le_of_eq (by ring)

theorem flat_tally (hp : 0 < h) (zp : 0 < z) (e : h+z=1)
    {j : ℕ} (knot : x=j*z) (left : h ≤ x) (right : x ≤ 1) (two : 2*z ≤ x)
    (u v w : I → ℕ) (nonempty : ∀ i, 0 < u i+v i+w i)
    (n : (Fintype.card I:ℝ)=m+d) (a : ((∑ i,u i : ℕ):ℝ)=m-t)
    (b : ((∑ i,v i : ℕ):ℝ)=t) (c : ((∑ i,w i : ℕ):ℝ)=t) :
    m+d*(1/x+x/h) ≤ ∑ i,1/cargo h z (u i) (v i) (w i) := by
  have r := flat_line hp zp e (hp.trans_le left) left right two
  apply le_trans _ (tally r hp zp e knot u v w nonempty n a b c)
  exact le_of_eq (by ring)

theorem moving_tally (hp : 1/2 ≤ h) (zp : 0 < z) (e : h+z=1)
    {j : ℕ} (knot : x=j*z) (left : 0 < x) (right : x ≤ h)
    (u v w : I → ℕ) (nonempty : ∀ i, 0 < u i+v i+w i)
    (n : (Fintype.card I:ℝ)=m+d) (a : ((∑ i,u i : ℕ):ℝ)=m-t)
    (b : ((∑ i,v i : ℕ):ℝ)=t) (c : ((∑ i,w i : ℕ):ℝ)=t)
    (k : ℝ) (s : t*z=d*x+k*z) :
    m+t*z/h+(d-k)/x+k/(x+z) ≤ ∑ i,1/cargo h z (u i) (v i) (w i) := by
  have p : 0 < h := by linarith
  have r := moving_line p hp zp left right (by linarith)
  apply le_trans _ (tally r p zp e knot u v w nonempty n a b c)
  apply le_of_eq
  field_simp
  linarith only [congrArg (fun y => y*h) s]

-- Exchange expression at the first extra member, contrasted with compulsory access.
theorem sharp_examples :
    cutoff 2 (1/4) = 3/19 ∧ cutoff 2 (1/2) = 1/5 ∧
    cutoff 2 (1/4) < 1/6 ∧ 1/6 < cutoff 2 (1/2) := by
  norm_num [cutoff]

end Gate
end

#print axioms Gate.tally
#print axioms Gate.flat_tally
#print axioms Gate.moving_tally
#print axioms Gate.sharp_examples
