import Round
noncomputable section
namespace Gate

variable {I A : Type} [Fintype I] [Fintype A] (G : Game I A) (c : Quote A)

structure Strip (w : I → ℝ) (u : ℝ) where
  t : ℝ
  p : I → ℝ
  pos : ∀ i, 0 ≤ p i
  mass : ∑ i,p i=1
  bound : ∀ i,w i-2*u*(p i)^2 ≤ t
  eqn : ∀ i,p i≠0 → w i=t+2*u*(p i)^2

theorem fill_strip [Nonempty I] : Nonempty (Strip (W G c) (U G)) := by
  let f := fun t i => loadAt (W G c i) (U G) t
  let L := fun t => ∑ i,f t i
  have u := positive G
  have cont : Continuous L := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_const.sub continuous_id').div_const _).sqrt
  have hi : L (U G)=0 :=
    Finset.sum_eq_zero fun i _ => load_zero (W_bounds G c i).2 u.le
  have lo : 1 ≤ L (-2*U G) := by
    let i : I := Classical.arbitrary I
    apply le_trans _ (Finset.single_le_sum (f:=f (-2*U G))
      (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ i))
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    linarith only [(W_bounds G c i).1]
  obtain ⟨t,_,m⟩ := intermediate_value_Icc' (show -2*U G ≤ U G by linarith)
    cont.continuousOn (show (1:ℝ)∈Set.Icc (L (U G)) (L (-2*U G)) from ⟨by rw [hi];norm_num,lo⟩)
  have eqn (i : I) (e : t ≤ W G c i) :
      W G c i=t+2*U G*(f t i)^2 := by
    have nn := div_nonneg (sub_nonneg.mpr e) (show 0 ≤ 2*U G by positivity)
    rw [show f t i=Real.sqrt ((W G c i-t)/(2*U G)) from rfl,Real.sq_sqrt nn,
      mul_div_cancel₀ _ (by positivity)]
    ring
  refine ⟨⟨t,f t,fun _ => Real.sqrt_nonneg _,m,?_,?_⟩⟩
  · intro i
    rcases le_total t (W G c i) with h|h
    · linarith only [eqn i h]
    exact (sub_le_self _ (by positivity)).trans h
  intro i a
  exact eqn i (le_of_not_gt fun h => a (load_zero h.le u.le))

-- If q receives no tickets, use 0 for its formal, unused report amplitude.
def shrink (p q : ℝ) := p^2/q

theorem compensation {p q v : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (d : |q-p| ≤ v) (grid : q≠0 → v ≤ q) :
    p^2-v^2 ≤ q*shrink p q ∧
    p^3 + 3*((q-p)*p^2)-2*v^2*p ≤ 2*q*p^2-q*(shrink p q)^2 := by
  have b := abs_le.mp d
  by_cases h : q=0
  · subst q
    have t : p^2 ≤ v^2 := by nlinarith [b.1]
    constructor
    · linarith
    linarith only [mul_nonneg (sq_nonneg p) p0,mul_nonneg (sq_nonneg v) p0]
  have k := lt_of_le_of_ne q0 (Ne.symm h)
  have diff : (q-p)^2 ≤ v^2 := by nlinarith [mul_nonneg (show 0 ≤ v-(q-p) by linarith) (show 0 ≤ v+(q-p) by linarith)]
  have e := mul_le_mul_of_nonneg_right diff p0
  have m : p ≤ 2*q := by linarith [grid h]
  have r := mul_le_mul_of_nonneg_left m (mul_nonneg (sq_nonneg (q-p)) p0)
  unfold shrink
  constructor
  · rw [mul_div_cancel₀ _ h]
    linarith [sq_nonneg v]
  field_simp
  linarith only [r,mul_le_mul_of_nonneg_right e q0]

variable [DecidableEq I]
omit [Fintype I] in
theorem sale (i h : I) {x : ℝ} (z : 0 ≤ x) :
    W G c i+U G*((if i=h then 2*x else 0)-(1+x^2)) ≤ net G c h (serve G c i x) := by
  apply le_trans _ (transfer G c i h z)
  unfold bonus
  have l : (if i=h then 2*x else 0)-(1+x^2) ≤ 0 := by
    split <;> linarith [sq_nonneg (1-x),sq_nonneg x]
  exact add_le_add_right (mul_le_mul_of_nonpos_right
    (mul_le_of_le_one_left (positive G).le (count_bound G c i).2.1) l) _

variable {K : ℕ} (L : Strip (W G c) (U G)) (R : Rounds L.p K)

def ticketShare (i : I) := piece K (R.n i)
def amp (i : I) := shrink (L.p i) (ticketShare G c L R i)

omit [DecidableEq I] in
theorem ticket_comp (h : 0 < K) (i : I) :
    (L.p i)^2-(1/(K:ℝ))^2 ≤ ticketShare G c L R i*amp G c L R i ∧
    (L.p i)^3 + 3*((ticketShare G c L R i-L.p i)*(L.p i)^2)-2*(1/(K:ℝ))^2*L.p i ≤
      2*ticketShare G c L R i*(L.p i)^2-ticketShare G c L R i*(amp G c L R i)^2 := by
  obtain ⟨p,b⟩ := piece_floor h (R.n i)
  refine compensation (L.pos i) p (R.close i) (fun e => b ?_)
  intro w
  apply e
  change piece K (R.n i)=0
  simp only [w,piece,Nat.cast_zero,mul_zero]

theorem ticket_policy (h : 0 < K) (i j : I) :
    let q := ticketShare G c L R i
    let x := amp G c L R i
    let p := L.p i
    q*(L.t-U G) + U G*(p^3+3*((q-p)*p^2)-2*(1/(K:ℝ))^2*p) +
      (if i=j then 2*U G*(q*x) else 0) ≤ q*net G c j (serve G c i x) := by
  let q := ticketShare G c L R i
  let x := amp G c L R i
  have p0 : 0 ≤ q := (piece_floor h _).1
  have z : 0 ≤ x := div_nonneg (sq_nonneg _) p0
  have eq : q*W G c i=q*(L.t+2*U G*(L.p i)^2) := by
    by_cases u : L.p i=0
    · have z0 : q=0 := by simp [q,ticketShare,piece,R.unused _ u]
      rw [z0,zero_mul,zero_mul]
    rw [L.eqn _ u]
  have t := mul_le_mul_of_nonneg_left (sale G c i j z) p0
  have v := mul_le_mul_of_nonneg_left (ticket_comp G c L R h i).2 (positive G).le
  change q*(L.t-U G) + U G*((L.p i)^3+3*((q-L.p i)*(L.p i)^2)-2*(1/(K:ℝ))^2*L.p i) +
      (if i=j then 2*U G*(q*x) else 0) ≤ q*net G c j (serve G c i x)
  change U G*_ ≤ U G*(2*q*(L.p i)^2-q*x^2) at v
  dsimp [x,q] at *
  by_cases y : i=j
  · rw [ite_eq_left y] at t ⊢
    linarith only [t,v,eq]
  rw [ite_eq_right y] at t ⊢
  linarith only [t,v,eq]

end Gate
end

#print axioms Gate.fill_strip
#print axioms Gate.compensation
#print axioms Gate.sale
#print axioms Gate.ticket_comp
#print axioms Gate.ticket_policy
