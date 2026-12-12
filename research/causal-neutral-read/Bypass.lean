import Single
noncomputable section
namespace Gate
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]
variable (G : Game I A) (c : Quote A) {K : ℕ} (r a : ℝ) {z : ℝ}

def bypass (f : Fin K → Plan A) : Rule A K where
  enter := fun k => match f k with
    | .stop _ => false
    | .buy _ => true
  paid := ∅
  allowed := by simp
  high := fun x => match f x.1 with
    | .stop _ => .stop 0
    | .buy g => g x.2
  low := fun _ => .stop 0

omit [DecidableEq I] [Fintype A] [Fintype I] in
theorem bypass_saves (f : Fin K → Plan A) (i : I) :
    2*(∑ k,net G c i (f k)) ≤ turnover G c r a (bypass f) i := by
  rw [turnover,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [Fintype.sum_bool]
  simp only [takeAt,act,bypass,Finset.notMem_empty,ite_false,add_zero]
  obtain ⟨v,t⟩ : ∃ y, f k=y := ⟨_,rfl⟩
  cases v with
  | stop x => simp [t,net,branch]; nlinarith
  | buy g => simp [t,net]; linarith

omit [DecidableEq I] [Fintype A] [Fintype I] in
theorem decline (i : I) :
    turnover G c r a (bypass (K:=K) (fun _ => .stop 0)) i=0 := by
  simp [turnover,takeAt,act,bypass,branch]

theorem cover_except (s : Fintype.card I=Fintype.card (Cell K)+1)
    (i : I) (y : 0 < spare G c z i) (j : I) (d : spare G c z j ≤ 0) :
    ∃ f : Cell K → I, (∀ x,0 < spare G c z (f x)) ∧
      (∀ h,0 < spare G c z h → ∃ x,f x=h) := by
  let T := Finset.univ.erase j
  have eq : Fintype.card (↥T)=Fintype.card (Cell K) := by
    rw [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,s]
    omega
  let e := Fintype.equivOfCardEq eq
  let f := fun x => if 0 < spare G c z (e.symm x).val then (e.symm x).val else i
  refine ⟨f,?_,?_⟩
  · intro x
    unfold f
    split
    · assumption
    exact y
  intro h b
  have a0 : h ≠ j := fun q => by rw [q] at b;linarith
  let t : ↥T := ⟨h,Finset.mem_erase.mpr ⟨a0,Finset.mem_univ _⟩⟩
  exact ⟨e t,by simp [f,t,b]⟩

omit [Fintype I] in
theorem baseline_credit (f : Cell K → I) (p : 0 < z)
    (zz : 0 ≤ Fintype.card (Cell K)*z) (sz : Fintype.card (Cell K)*z ≤ 1)
    (h : ∀ x,0 < spare G c z (f x)) (cov : ∀ j,0 < spare G c z j → ∃ v, f v=j)
    (i : I) (y : 0 < spare G c z i) (j : I) :
    z/2*spare G c z i+Fintype.card (Cell K)*z*spare G c z j ≤
      ∑ v, loadAtSlot G c z (f v) j := by
  unfold loadAtSlot
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    obtain ⟨v,d⟩ := cov i y
    have m := Finset.single_le_sum (s:=Finset.univ) (f:=fun u => spare G c z (f u))
      (fun u _ => (h u).le) (Finset.mem_univ v)
    rwa [d] at m
  have t (u : Cell K) : 0 ≤ bonusAt G c z (f u) j := by
    unfold bonusAt
    split
    · exact (h u).le
    exact le_rfl
  rcases le_or_gt (spare G c z j) 0 with v|v
  · exact (mul_nonpos_of_nonneg_of_nonpos zz v).trans (Finset.sum_nonneg fun u _ => t u)
  obtain ⟨x,b⟩ := cov j v
  have m := Finset.single_le_sum (s:=Finset.univ) (f:=fun u => bonusAt G c z (f u) j)
    (fun u _ => t u) (Finset.mem_univ x)
  apply le_trans (mul_le_of_le_one_left v.le sz)
  simpa [b,bonusAt] using m

theorem some_unprofitable (s : Fintype.card I=Fintype.card (Cell K)+1)
    (p : 0 < z) (q : z ≤ 1/2) (sz : Fintype.card (Cell K)*z ≤ 1)
    (i : I) (y : U G*z^2/2 < spare G c z i) (j : I) (d : spare G c z j ≤ 0) :
    ∃ P : Rule A K, ∀ h,
      Fintype.card (Cell K)*(W G c h-U G)+U G*z^2/4 ≤ turnover G c r a P h := by
  have u := positive G
  have yi := lt_trans (show 0 < U G*z^2/2 by positivity) y
  obtain ⟨f,b,t⟩ := cover_except G c s i yi j d
  have pair (k : Fin K) := pair_play G c p q _ _ (b (k,false)) (b (k,true))
  let plan := fun k => Classical.choose (pair k)
  refine ⟨bypass plan,?_⟩
  intro h
  apply le_trans _ (bypass_saves G c r a plan h)
  apply le_of_mul_le_mul_left _ p
  have w := Finset.sum_le_sum (s:=Finset.univ) fun k _ => Classical.choose_spec (pair k) h
  have l := baseline_credit G c f p (by positivity) sz b t i yi h
  rw [Fintype.sum_prod_type] at l
  simp only [Fintype.sum_bool,Finset.sum_add_distrib] at l
  simp only [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at w
  rw [cell_count,Nat.cast_mul,Nat.cast_ofNat] at l ⊢
  unfold spare at l y
  unfold plan
  linarith only [l,w,mul_le_mul_of_nonneg_left y.le p.le]

end Gate
end

#print axioms Gate.bypass_saves
#print axioms Gate.decline
#print axioms Gate.cover_except
#print axioms Gate.baseline_credit
#print axioms Gate.some_unprofitable
