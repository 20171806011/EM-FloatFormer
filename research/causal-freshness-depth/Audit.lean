import Realization
noncomputable section
namespace Revision

variable {n r m s k : ℕ} {M : Type} {u : ℝ}

def terminal (i j : Ix n) := 1/2+moment (atom i) j/4

theorem meaningful (i j : Ix n) : 1/4 ≤ terminal i j ∧ terminal i j ≤ 3/4 := by
  have a := (valid_atom i).2 j
  unfold terminal; constructor <;> linarith

theorem full_coordinates (p : 0 < n) (i : Ix n) : ∃ x, moment x=atom i := by
  by_cases b : i=0
  · rw [b]; exact ⟨_,moments_base p⟩
  exact ⟨_,moments_axis p b⟩

def momentLin (n : ℕ) : Vec n →ₗ[ℝ] Vec n where
  toFun := moment
  map_add' := moments_add
  map_smul' := moments_mul

theorem true_mean {z : Vec n} (p : Belief z) (j : Ix n) :
    ∑ i, z i*terminal i j=1/2+moment z j/4 := by
  have e := congrFun (from_atoms z (momentLin n)) j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at e
  change moment z j = ∑ i, z i*moment (atom i) j at e
  have g := p.2
  unfold mass at g
  simp only [terminal,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,g]
  rw [e]
  simp only [div_eq_mul_inv,← mul_assoc,Finset.sum_mul,one_mul]

theorem visible_mass (p : 0 < n) (q : 0 < u) (y : Fin s) :
    ∑ i : Ix n, prior n u i*channel i y = marg u y := by
  simp only [sensor_bayes q,← Finset.mul_sum]
  rw [show (∑ i, prior n (u*multiplier y) i) = 1 from
    (prior_ok p (mul_pos q (multiplier_pos y))).2,mul_one]

variable (g : 0 < r ∧ r < n)

include g in
theorem calibration_match (u : ℝ) (p : 0 < u) (y : Fin s) (j : Ix n) (v : j.val ≤ r) :
    (∑ i : Ix n, prior n u i*channel i y*terminal i j) =
      marg u y*(∑ i : Ix n, prior n u i*terminal i j) := by
  have f : 0 < n := by omega
  have z := mul_pos p (multiplier_pos y)
  simp only [sensor_bayes p,mul_assoc,← Finset.mul_sum]
  rw [true_mean (prior_ok f z),true_mean (prior_ok f p),prior_moment g z,prior_moment g p]
  rw [off_axis g 0 _ (bias u) _ (by
    rw [stage_first]; change j ≠ high n; exact fun h => (v.trans_lt g.2).ne (congrArg Fin.val h))]

theorem distinguish_chance {a b : ℝ} (p : a ≠ b) :
    chance g (line g 0 a) (some ⟨0,depth_positive g.2⟩) ≠
    chance g (line g 0 b) (some ⟨0,depth_positive g.2⟩) := by
  have z := depth_positive g.2
  intro h
  change tagProb g _ _ = tagProb g _ _ at h
  unfold tagProb at h
  have m := (div_left_inj₀ (by positivity : (4:ℝ)*depth n r ≠ 0)).mp h
  have t : (stage g 0).2=0 := by rw [stage_first]
  simp only [front,back,t,ite_true,line_mass,line_coordinate] at m
  exact p (by linarith)

theorem copy_cannot_help (p : 0 < m) (q : 2 ≤ s) (l : depth n r ≤ k)
    (E : Fin m × Fin s → M) :
    ¬Covers g (fun x : Fin m × Fin s × Fin s => live (x.1,x.2.2))
      (fun x => E (x.1,x.2.1)) k := by
  rintro ⟨d,f⟩
  let y : Fin s := ⟨0,by omega⟩
  exact stale_fails g p q l (fun c => E (c,y))
    ⟨d,fun x w t i a => f (x.1,y,x.2) w t i a⟩

theorem sharp_width [Fintype M] (q : 0 < s) (l : depth n r ≤ k)
    (E : Fin m × Fin s × Fin s → M)
    (ok : Covers g (fun x : Fin m × Fin s × Fin s => live (x.1,x.2.2)) E k) :
    m*s ≤ Fintype.card M := by
  obtain ⟨d,h⟩ := ok
  let y : Fin s := ⟨0,q⟩
  exact live_width g l (E:=fun x : Fin m × Fin s => E (x.1,y,x.2))
    ⟨d,fun x w t i a => h (x.1,y,x.2) w t i a⟩

end Revision

#print axioms Revision.meaningful
#print axioms Revision.full_coordinates
#print axioms Revision.true_mean
#print axioms Revision.visible_mass
#print axioms Revision.calibration_match
#print axioms Revision.distinguish_chance
#print axioms Revision.copy_cannot_help
#print axioms Revision.sharp_width
