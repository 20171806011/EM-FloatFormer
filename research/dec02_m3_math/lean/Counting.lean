import Std

/-! Finite-list counting and the rate and risk arithmetic for the three-query code. -/
namespace M3Counting
open Lean.Grind Std

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Last count inequality, cross-multiplied. Write x = B^(1/4).
The digit floor estimate gives K*x ≥ c and h ≤ x². Thus the factor
h/(K³B) in the alphabet bound is at most x/c³. -/
theorem count_gain (K B x h c : R)
    (hx : 0 ≤ x) (hc : 0 ≤ c) (hK : c ≤ K*x)
    (hB : B = x*x*x*x) (hh : h ≤ x*x) :
    c*c*c*h ≤ K*K*K*B*x := by
  let A := K*x
  have hA : 0 ≤ A := le_trans hc hK
  have hc2 := OrderedRing.mul_le_mul_of_nonneg_left hK hc
  have hA2 := OrderedRing.mul_le_mul_of_nonneg_right hK hA
  have h₂ : c*c ≤ A*A := by dsimp [A] at *; grind
  have hAA : 0 ≤ A*A := OrderedRing.mul_nonneg hA hA
  have h₃a := OrderedRing.mul_le_mul_of_nonneg_left h₂ hc
  have h₃b := OrderedRing.mul_le_mul_of_nonneg_right hK hAA
  have h₃ : c*c*c ≤ A*A*A := by dsimp [A] at *; grind
  have hc3 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hc hc) hc
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right h₃ (OrderedRing.mul_nonneg hx hx)
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_left hh hc3
  dsimp [A] at h₄
  subst B
  have eq : K*x*(K*x)*(K*x)*(x*x) = K*K*K*(x*x*x*x)*x := by grind
  rw [eq] at h₄
  exact le_trans h₅ h₄

/-- Final mean-square budget after clipping. Conditional on neither a miss
nor a guard failure the error is at most r/8; the off-event loss is at most
16. The two probabilities used in the multiplied-through budget are 2r⁴
and r⁵ respectively. -/
theorem mse_budget (r E : R) (hr : 0 ≤ r) (hs : 8*r ≤ 1)
    (he : 64*E ≤ r*r + 1024*(2*(r*r*r*r)+r*r*r*r*r)) :
    E ≤ r*r := by
  have hr2 := OrderedRing.mul_nonneg hr hr
  have hr3 := OrderedRing.mul_nonneg hr2 hr
  have hr4 := OrderedRing.mul_nonneg hr3 hr
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_right hs hr4
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right hs hr3
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hs hr2
  grind

/-- Weighted sum over a list of atoms; repeated atoms are allowed. -/
def WSum {α : Type} (xs : List α) (w f : α → R) : R :=
  (xs.map fun x => w x * f x).sum

section
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
private theorem nil_sum {α : Type} (w f : α → R) : WSum [] w f = 0 := rfl
private theorem cons_sum {α : Type} (x : α) (xs : List α) (w f : α → R) :
    WSum (x::xs) w f = w x * f x + WSum xs w f := by simp [WSum]

private theorem scale_sum {α : Type} (xs : List α) (w f : α → R) (c : R) :
    WSum xs w (fun x => c * f x) = c * WSum xs w f := by
  induction xs with
  | nil => simp [nil_sum, Semiring.mul_zero]
  | cons x xs ih => simp only [cons_sum, ih]; grind

private theorem add_sum {α : Type} (xs : List α) (w f g : α → R) :
    WSum xs w (fun x => f x + g x) = WSum xs w f + WSum xs w g := by
  induction xs with
  | nil => simp [nil_sum,Semiring.add_zero]
  | cons x xs ih => simp only [cons_sum, ih]; grind

private theorem sum_congr {α : Type} (xs : List α) (w f g : α → R)
    (h : ∀ x ∈ xs, f x = g x) : WSum xs w f = WSum xs w g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cons_sum,cons_sum,h x (by simp),ih (by intro y hy; exact h y (by simp [hy]))]

/-- Finite weighted Fubini, for hit and miss matrices. -/
theorem interchange {α β : Type} (xs : List α) (ys : List β)
    (w : α → R) (v : β → R) (f : α → β → R) :
    WSum xs w (fun x => WSum ys v (f x)) =
      WSum ys v (fun y => WSum xs w (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [nil_sum]
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [cons_sum,Semiring.mul_zero,← ih,Semiring.add_zero]
  | cons x xs ih =>
    simp only [cons_sum,add_sum,scale_sum,ih]

end

private theorem sum_mono {α : Type} (xs : List α) (w f g : α → R)
    (hw : ∀ x ∈ xs, 0 ≤ w x) (h : ∀ x ∈ xs, f x ≤ g x) :
    WSum xs w f ≤ WSum xs w g := by
  induction xs with
  | nil => simp [nil_sum, le_refl]
  | cons x xs ih =>
    have ha := OrderedRing.mul_le_mul_of_nonneg_left (h x (by simp)) (hw x (by simp))
    have ht := ih (by intro y hy; exact hw y (by simp [hy])) (by intro y hy; exact h y (by simp [hy]))
    simp only [cons_sum]
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem scalar_sum {α : Type} (xs : List α) (w : α → R) (c : R) :
    WSum xs w (fun _ => c) = c * WSum xs w (fun _ => 1) := by
  have h := scale_sum xs w (fun _ => 1) c
  simpa [Semiring.mul_one] using h

/-- A probability-weighted mean no larger than b has an atom with value
at most b. The list contains positive-weight atoms. -/
theorem select_atom {α : Type} (xs : List α) (w f : α → R) (b : R)
    (hw : ∀ x ∈ xs, 0 < w x) (ht : WSum xs w (fun _ => 1) = 1)
    (hm : WSum xs w f ≤ b) : ∃ x ∈ xs, f x ≤ b := by
  apply Classical.byContradiction
  intro hn
  have strict (x) (hx : x ∈ xs) : b < f x := by
    by_cases hl : f x ≤ b
    · exact False.elim (hn ⟨x,hx,hl⟩)
    · grind
  have hs (ys : List α) (hnil : ys ≠ []) (hsub : ∀ x ∈ ys, x ∈ xs) :
      WSum ys w (fun _ => b) < WSum ys w f := by
    induction ys with
    | nil => contradiction
    | cons x ys ih =>
      have hx := hsub x (by simp)
      have ha := OrderedRing.mul_lt_mul_of_pos_left (strict x hx) (hw x hx)
      have ht' := sum_mono ys w (fun _ => b) f
          (by intro y hy; exact le_of_lt (hw y (hsub y (by simp [hy]))))
          (by intro y hy; exact le_of_lt (strict y (hsub y (by simp [hy]))))
      simp only [cons_sum]
      grind
  have hxne : xs ≠ [] := by
    intro he
    subst xs
    simp [nil_sum] at ht
    have := OrderedRing.zero_lt_one (R := R)
    grind
  have h := hs xs hxne (by simp)
  rw [scalar_sum,ht,Semiring.mul_one] at h
  grind

/-- One step of deterministic cover selection from the pointwise miss
bound. The sources are an arbitrary current remainder with positive or
zero weights. The translates have positive probability weights summing
to one. Repeat on the uncovered remainder to get geometric decay. -/
theorem cover_step {α β : Type} (xs : List α) (ts : List β)
    (w : α → R) (v : β → R) (miss : α → β → Bool) (q : R)
    (hw : ∀ x ∈ xs, 0 ≤ w x) (hv : ∀ t ∈ ts, 0 < v t)
    (norm : WSum ts v (fun _ => 1) = 1)
    (hmiss : ∀ x ∈ xs, WSum ts v (fun t => if miss x t then 1 else 0) ≤ q) :
    ∃ t ∈ ts, WSum xs w (fun x => if miss x t then 1 else 0) ≤ q*WSum xs w (fun _ => 1) := by
  apply select_atom ts v _ _ hv norm
  rw [← interchange xs ts w v (fun x t => if miss x t then 1 else 0), ← scalar_sum]
  exact sum_mono _ _ _ _ hw hmiss

/-- Exact dyadic bookkeeping for the polynomial part, with log factors
handled separately. If ε=2^(-16n), the B^(1/4) gain contributes 2^(-n). -/
theorem dyadic_rate (n : Nat) : 2^(15*n) * 2^n = (2:Nat)^(16*n) := by
  rw [← Nat.pow_add]
  congr 1
  omega

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem filtered_mass {α : Type} (xs : List α) (w : α → R) (p : α → Bool) :
    WSum (xs.filter p) w (fun _ => 1) = WSum xs w (fun x => if p x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [hp,cons_sum,ih,Semiring.mul_zero,
      AddCommMonoid.zero_add]

/-- Uncovered states after trying the ordered list of selected translates. -/
def uncovered {α β : Type} (miss : α → β → Bool) (xs : List α) : List β → List α
  | [] => xs
  | t :: tail => uncovered miss (xs.filter (fun x => miss x t)) tail

private theorem pow_nonneg (q : R) (n : Nat) (hq : 0 ≤ q) : 0 ≤ q^n := by
  induction n with
  | zero => simpa [Semiring.pow_zero] using le_of_lt (OrderedRing.zero_lt_one (R := R))
  | succ n ih => simpa [Semiring.pow_succ] using OrderedRing.mul_nonneg ih hq

/-- Existence of a deterministic list for the finite source/translation
model. The mass missed after m available translates is at most q^m of the
total mass, uniformly in the source weights. -/
theorem deterministic_cover {α β : Type} (xs : List α) (ts : List β) (m : Nat)
    (w : α → R) (v : β → R) (miss : α → β → Bool) (q : R) (hq : 0 ≤ q)
    (hw : ∀ x ∈ xs, 0 ≤ w x) (hv : ∀ t ∈ ts, 0 < v t)
    (norm : WSum ts v (fun _ => 1) = 1)
    (hmiss : ∀ x ∈ xs, WSum ts v (fun t => if miss x t then 1 else 0) ≤ q) :
    ∃ cs : List β, cs.length = m ∧ (∀ t ∈ cs, t ∈ ts) ∧
      WSum (uncovered miss xs cs) w (fun _ => 1) ≤ (q^m)*WSum xs w (fun _ => 1) := by
  induction m generalizing xs with
  | zero => exact ⟨[],rfl,by simp,by simp [uncovered,Semiring.pow_zero,Semiring.one_mul,le_refl]⟩
  | succ n ih =>
    obtain ⟨t,ht,hm⟩ := cover_step xs ts w v miss q hw hv norm hmiss
    let ys := xs.filter fun x => miss x t
    have hsub : ∀ x ∈ ys, x ∈ xs := by
      intro x hx
      exact (List.mem_filter.mp hx).1
    obtain ⟨cs,hlen,hmembers,hcov⟩ := ih ys (by intro x hx; exact hw x (hsub x hx))
      (by intro x hx; exact hmiss x (hsub x hx))
    have hmass : WSum ys w (fun _ => 1) ≤ q * WSum xs w (fun _ => 1) := by
      dsimp [ys]
      rw [filtered_mass]
      exact hm
    have hpow := pow_nonneg q n hq
    have hl := OrderedRing.mul_le_mul_of_nonneg_left hmass hpow
    refine ⟨t::cs,by simp [hlen],?_,?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | h
      · exact ht
      · exact hmembers s h
    · change WSum (uncovered miss ys cs) w (fun _ => 1) ≤ (q^(n+1))*_
      rw [Semiring.pow_succ]
      grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem one_hot {γ : Type} (ds : List γ) (hit : γ → Bool)
    (hd : ds.Pairwise (fun i j => ¬(hit i = true ∧ hit j = true))) :
    WSum ds (fun _ => (1:R)) (fun i => if hit i then 1 else 0) =
      (if ds.any hit then 1 else 0) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hh := List.pairwise_cons.mp hd
    have hi := ih hh.2
    by_cases h : hit d = true
    · have hz : ds.any hit = false := by
        cases he : ds.any hit with
        | false => rfl
        | true =>
          obtain ⟨i,hm,hy⟩ := List.any_eq_true.mp he
          exact False.elim (hh.1 _ hm ⟨h,hy⟩)
      simp [cons_sum,h,hz,hi,Semiring.mul_one,Semiring.add_zero]
    · simp [cons_sum,h,hi,Semiring.mul_zero,AddCommMonoid.zero_add]

/-- Disjoint digit tiles supply a factor equal to their cardinality in
the probability that a translate covers a fixed state. Both the translates
and the probabilities may be nonuniform. -/
theorem disjoint_hit_bound {β γ : Type} (ts : List β) (ds : List γ)
    (v : β → R) (hit : γ → β → Bool) (p : R)
    (hdis : ∀ t ∈ ts, ds.Pairwise (fun i j => ¬(hit i t = true ∧ hit j t = true)))
    (hm : ∀ i ∈ ds, p ≤ WSum ts v (fun t => if hit i t then 1 else 0)) :
    p * WSum ds (fun _ => 1) (fun _ => 1) ≤
      WSum ts v (fun t => if ds.any (fun i => hit i t) then 1 else 0) := by
  have ht := sum_mono ds (fun _ => 1) (fun _ => p)
    (fun i => WSum ts v (fun t => if hit i t then 1 else 0))
    (by intro _ _; exact le_of_lt (OrderedRing.zero_lt_one (R := R))) hm
  rw [scalar_sum,interchange] at ht
  have hh := sum_congr ts v _ _ (fun t h => one_hot ds (fun i => hit i t) (hdis t h))
  rw [hh] at ht
  exact ht

private theorem unit_nonneg {α : Type} (xs : List α) :
    0 ≤ WSum xs (fun _ => (1:R)) (fun _ => 1) := by
  induction xs with
  | nil => simp [nil_sum,le_refl]
  | cons x xs ih =>
    simp only [cons_sum,Semiring.mul_one]
    have := OrderedRing.zero_lt_one (R := R)
    grind

/-- Counting-measure corollary. When the bound drops below one, the
chosen finite list covers every atom. This applies to the net version
without discarding rare states. -/
theorem cover_entire_net {α β : Type} (xs : List α) (ts : List β) (m : Nat)
    (v : β → R) (miss : α → β → Bool) (q : R) (hq : 0 ≤ q)
    (hv : ∀ t ∈ ts, 0 < v t) (norm : WSum ts v (fun _ => 1) = 1)
    (hmiss : ∀ x ∈ xs, WSum ts v (fun t => if miss x t then 1 else 0) ≤ q)
    (htiny : (q^m) * WSum xs (fun _ => (1:R)) (fun _ => 1) < 1) :
    ∃ cs : List β, cs.length = m ∧ (∀ t ∈ cs, t ∈ ts) ∧ uncovered miss xs cs = [] := by
  obtain ⟨cs,len,mem,h⟩ := deterministic_cover xs ts m (fun _ => 1) v miss q hq
    (by intro _ _; exact Std.le_of_lt (OrderedRing.zero_lt_one (R := R))) hv norm hmiss
  refine ⟨cs,len,mem,?_⟩
  cases hu : uncovered miss xs cs with
  | nil => rfl
  | cons x tail =>
    rw [hu,cons_sum,Semiring.mul_one] at h
    have := unit_nonneg (R := R) tail
    grind

#print axioms cover_entire_net
#print axioms deterministic_cover
#print axioms disjoint_hit_bound
#print axioms interchange
#print axioms select_atom
#print axioms cover_step
#print axioms dyadic_rate
#print axioms count_gain
#print axioms mse_budget
end M3Counting
