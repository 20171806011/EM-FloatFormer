import Compensate
noncomputable section
namespace Gate

variable {I A Ω : Type} [Fintype I] [Fintype Ω] {K : ℕ}

theorem copy_table (n : I → ℕ) (h : ∑ i,n i=Fintype.card Ω) :
    ∃ f : Ω → I, ∀ g : I → ℝ, ∑ k,g (f k) = ∑ i, (n i:ℝ)*g i := by
  have e : Fintype.card Ω=Fintype.card (Σ i,Fin (n i)) := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using h.symm
  let t := Fintype.equivOfCardEq e
  refine ⟨fun k => (t k).1,?_⟩
  intro g
  have v := t.sum_comp (fun x => g x.1)
  rw [Fintype.sum_sigma] at v
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using v

theorem minimum_cube (p : I → ℝ) (p0 : ∀ i,0 ≤ p i) (p1 : ∑ i,p i=1)
    (s : 2 ≤ Fintype.card I) : (1/(Fintype.card I:ℝ))^2 ≤ ∑ i,(p i)^3 := by
  have m := cubic_bound p p0 p1.le s
  simp only [mul_sub,mul_one,show ∀ t : ℝ,t*t^2=t^3 from fun _ => by ring,
    Finset.sum_sub_distrib,p1] at m
  rw [div_pow,one_pow]
  linarith only [m]

variable [Fintype A] [DecidableEq I] (G : Game I A) (c : Quote A)
variable (L : Strip (W G c) (U G)) (R : Rounds L.p K)

theorem assembled (h : 0 < K) (s : 2 ≤ Fintype.card I) (j : I) :
    W G c j-U G*(1-(1/(Fintype.card I:ℝ))^2+4*(1/(K:ℝ))^2) ≤
    ∑ i,piece K (R.n i)*net G c j (serve G c i (amp G c L R i)) := by
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ticket_policy G c L R h i j)
  simp only [ticketShare,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,pieces_total h R.total,
    ← Finset.mul_sum,L.mass,mul_one,one_mul] at a
  have d := mul_le_mul_of_nonneg_left (ticket_comp G c L R h j).1 (positive G).le
  unfold ticketShare at d
  have b := mul_le_mul_of_nonneg_left (minimum_cube L.p L.pos L.mass s) (positive G).le
  have r := mul_nonneg (positive G).le R.improve
  linarith only [a,d,b,r,L.bound j]

omit [DecidableEq I] in
theorem tape_guarantee (h : 0 < K) (s : 2 ≤ Fintype.card I) :
    uniformOK G K (U G*(1-(1/(Fintype.card I:ℝ))^2+16*(chunk K)^2)) := by
  classical
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  intro d
  obtain ⟨P⟩ := fill_strip G d
  obtain ⟨Q⟩ := allocate_integer P.p P.pos P.mass h
  obtain ⟨f,v⟩ := copy_table (Ω:=Fin K) Q.n (by simpa using Q.total)
  let g := fun i => serve G d i (amp G d P Q i)
  refine ⟨fun k => g (f k),?_⟩
  intro i
  have e : 2*chunk K=1/(K:ℝ) := by unfold chunk;ring
  rw [show 16*(chunk K)^2=4*(1/(K:ℝ))^2 by rw [← e];ring,e,
    v (fun j => net G d i (g j)),Finset.mul_sum]
  simp only [← mul_assoc]
  exact assembled G d P Q h s i

theorem uniform_sandwich [Nonempty I] [DecidableEq A]
    (s : 2 ≤ Fintype.card I) (m : Fintype.card I ≤ 2*K) :
    (∀ ε, uniformOK G K ε → U G*(1-(1/(Fintype.card I:ℝ))^2+(chunk K)^2/3600) ≤ ε)
    ∧ uniformOK G K (U G*(1-(1/(Fintype.card I:ℝ))^2+16*(chunk K)^2)) :=
  ⟨fun _ => tape_gap G s m,tape_guarantee G (by omega) s⟩

end Gate
end

#print axioms Gate.copy_table
#print axioms Gate.minimum_cube
#print axioms Gate.assembled
#print axioms Gate.tape_guarantee
#print axioms Gate.uniform_sandwich
