import Water

noncomputable section
namespace Gate
variable {I A : Type} [Fintype I] [Fintype A] (G : Game I A) (c : Quote A)

def exposure (i : I) := count G c i*U G

omit [Fintype I] in
theorem exposure_bounds (i : I) :
    0 ≤ exposure G c i ∧ exposure G c i ≤ U G ∧ W G c i ≤ exposure G c i := by
  obtain ⟨x,y,z⟩ := count_bound G c i
  rw [exposure]
  exact ⟨mul_nonneg x (positive G).le,mul_le_of_le_one_left (positive G).le y,
    by rwa [mul_comm]⟩

theorem alloc_exists : Nonempty (Filling (W G c) (exposure G c)) :=
  water_fill _ _ (U G) (positive G).le (fun i => (W_bounds G c i).2)
    (fun i => (exposure_bounds G c i).2.2) (fun i => (exposure_bounds G c i).1)

variable (L : Filling (W G c) (exposure G c))

def shares (p : I → ℝ) : Option I → ℝ
  | none => 1-∑ i, p i
  | some i => p i

def sheet (p : I → ℝ) : Option I → Plan A
  | none => .stop 0
  | some i => serve G c i (p i)

def portfolio : Lottery A where
  Ω := Option I
  w := shares L.p
  p := sheet G c L.p
  nonneg := fun j => by
    cases j
    · exact sub_nonneg.mpr L.cap
    exact L.nonneg _
  total := by rw [Fintype.sum_option];simp only [shares];ring

theorem total_return (h : I) :
    expected G c (portfolio G c L) h =
    ∑ i, L.p i * net G c h (serve G c i (L.p i)) := by
  change (∑ j : Option I, shares L.p j * net G c h (sheet G c L.p j))=_
  rw [Fintype.sum_option]
  simp [shares,sheet,net]

variable [DecidableEq I]

theorem share_gain (h i : I) :
    L.p i*L.t - exposure G c i*(L.p i*(1-(L.p i)^2)) +
      (if i=h then 2*exposure G c i*(L.p i)^2 else 0) ≤
    L.p i * net G c h (serve G c i (L.p i)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (transfer G c i h (L.nonneg i)) (L.nonneg i))
  rw [← L.balance,bonus]
  unfold exposure
  split <;> exact le_of_eq (by ring)

theorem policy_upper (n : 2 ≤ Fintype.card I) (h : I) :
    W G c h - expected G c (portfolio G c L) h ≤
      U G*(1-1/(Fintype.card I:ℝ)^2) := by
  have e := Finset.sum_le_sum (s:=Finset.univ) fun i _ => share_gain G c L h i
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,L.residual,
    Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ h)] at e
  rw [total_return]
  have v := weighted_cubic L.p (exposure G c) L.nonneg L.cap (positive G).le
    (fun i => (exposure_bounds G c i).2.1) n
  linarith only [v,e,L.bound h]

theorem random_upper (n : 2 ≤ Fintype.card I) :
    mixed G (U G*(1-1/(Fintype.card I:ℝ)^2)) := by
  intro d
  obtain ⟨P⟩ := alloc_exists G d
  exact ⟨portfolio G d P,policy_upper G d P n⟩

end Gate
end

#print axioms Gate.exposure_bounds
#print axioms Gate.alloc_exists
#print axioms Gate.total_return
#print axioms Gate.share_gain
#print axioms Gate.policy_upper
#print axioms Gate.random_upper
