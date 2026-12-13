import Seats
noncomputable section
namespace Gate

variable {I A : Type} [Fintype I] [Nonempty I] [Fintype A] [DecidableEq I]
variable (G : Game I A) (c : Quote A) {K : ℕ} {z : ℝ}

omit [Fintype I] [Nonempty I] in
theorem load_floor (f : Fin K × Bool → I) (p : 0 < z)
    (a : ∀ v, 0 < spare G c z (f v))
    (cov : ∀ j, 0 < spare G c z j → ∃ v, f v=j)
    (i : I) (y : 0 < spare G c z i) (j : I) :
    z/2*spare G c z i+spare G c z j ≤ ∑ v, loadAtSlot G c z (f v) j := by
  unfold loadAtSlot
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    obtain ⟨v,h⟩ := cov i y
    have m := Finset.single_le_sum (s:=Finset.univ) (f:=fun u => spare G c z (f u))
      (fun u _ => (a u).le) (Finset.mem_univ v)
    rwa [h] at m
  have t (u : Fin K × Bool) : 0 ≤ bonusAt G c z (f u) j := by
    unfold bonusAt
    split
    · exact (a u).le
    exact le_rfl
  rcases le_or_gt (spare G c z j) 0 with v|v
  · exact v.trans (Finset.sum_nonneg fun u _ => t u)
  obtain ⟨r,b⟩ := cov j v
  have m := Finset.single_le_sum (s:=Finset.univ) (f:=fun u => bonusAt G c z (f u) j)
    (fun u _ => t u) (Finset.mem_univ r)
  simpa [b,bonusAt] using m

theorem all_cells (m : Fintype.card I ≤ 2*K) (p : 0 < z) (q : z ≤ 1/2)
    (nz : 2*z*(K:ℝ)=1) (i : I) (top : U G*z^2/2 < spare G c z i) :
    ∃ t : Fin K → Plan A, ∀ j, W G c j-U G*(1-z^3/4) ≤ 2*z*∑ k,net G c j (t k) := by
  have u := positive G
  have y := lt_trans (show 0 < U G*z^2/2 by positivity) top
  obtain ⟨f,a,cov⟩ := seat_map G c m i y
  have pair (k : Fin K) := pair_play G c p q _ _ (a (k,false)) (a (k,true))
  let t := fun k => Classical.choose (pair k)
  refine ⟨t,?_⟩
  intro j
  have w := Finset.sum_le_sum (s:=Finset.univ) fun k _ => Classical.choose_spec (pair k) j
  have b := load_floor G c f p a cov i y j
  rw [Fintype.sum_prod_type] at b
  simp only [Fintype.sum_bool,Finset.sum_add_distrib] at b
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at w
  unfold spare at b top
  unfold t
  linarith only [b,w,mul_le_mul_of_nonneg_left top.le p.le,
    congrArg (fun x => x*(floorV (U G) z-U G)) nz]

theorem strict_uniform (h : 0 < K) (m : Fintype.card I ≤ 2*K) :
    uniformOK G K (U G*(1-(chunk K)^3/4)) := by
  have kp : 1 ≤ (K:ℝ) := by exact_mod_cast h
  have p : 0 < chunk K := by unfold chunk;positivity
  have q : chunk K ≤ 1/2 := by
    unfold chunk;rw [div_le_iff₀ (by positivity)];linarith
  have n : 2*chunk K*(K:ℝ)=1 := by unfold chunk;field_simp
  intro d
  by_cases e : ∃ i, U G*(chunk K)^2/2 < spare G d (chunk K) i
  · obtain ⟨i,a⟩ := e
    exact all_cells G d m p q n i a
  refine ⟨fun _ => .stop 0,fun j => ?_⟩
  simp [net]
  have z := le_of_not_gt fun b => e ⟨j,b⟩
  unfold spare floorV at z
  linarith only [z,mul_nonneg (mul_nonneg (positive G).le (sq_nonneg (chunk K)))
    (show 0 ≤ 2-chunk K by linarith)]

def limited (K : ℕ) (ε : ℝ) : Prop :=
  ∀ d, ∃ L : Lottery A, Fintype.card L.Ω ≤ K ∧ ∀ i, W G d i-expected G d L i ≤ ε

omit [Fintype I] [Nonempty I] [DecidableEq I] in
theorem includes_uniform {ε : ℝ} (h : 0 < K) (v : uniformOK G K ε) : limited G K ε := by
  have k : 0 < (K:ℝ) := by exact_mod_cast h
  intro d
  obtain ⟨p,a⟩ := v d
  let L : Lottery A :=
    ⟨Fin K,fun _ => 2*chunk K,p,fun _ => by unfold chunk; positivity,
      by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,chunk];field_simp⟩
  refine ⟨L,by change Fintype.card (Fin K) ≤ K; simp,?_⟩
  intro i
  change W G d i-(∑ k, 2*chunk K*net G d i (p k)) ≤ ε
  rw [← Finset.mul_sum]
  linarith only [a i]

end Gate
end

#print axioms Gate.load_floor
#print axioms Gate.all_cells
#print axioms Gate.strict_uniform
#print axioms Gate.includes_uniform
