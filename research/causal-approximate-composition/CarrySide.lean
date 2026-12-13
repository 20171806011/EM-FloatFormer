import CarryPairCost

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {M : Type} [Fintype M] {n b m F W : ℕ} {d : ℝ}

def SidePlan (n b F W m : ℕ) :=
  ∃ U V : ℕ, U ≤ W ∧ V ≤ W ∧ U+V ≤ F ∧ FitsAt n b (U+1) (b+V) n 0 m

theorem side_budget (v : 1 ≤ b) (F W m n : ℕ) :
    let S := min F (2*W)
    let A := min (W+1) (firstPart b S)
    let C := b+1+S-A
    SidePlan n b F W m ↔ FitsAt n b A C n 0 m := by
  intro S A C
  have g := parts v S
  constructor
  · rintro ⟨U,V,i,j,k,z⟩
    let U' := min W (S-V)
    let V' := S-U'
    have h : U ≤ U' ∧ V ≤ V' ∧ V' ≤ W ∧ U'+V' = S := by
      unfold U' V' S
      omega
    have f : min (U'+1) (b+V') ≤ A ∧ A ≤ C ∧ U'+1+(b+V') = A+C := by
      unfold C A firstPart
      unfold U' at *
      omega
    have w := relax_fit (A' := U'+1) (C' := b+V') z (by omega) (by omega) (Or.inl le_rfl)
    intro x y t r
    have e := w x y t r
    have u := w t y x (by omega)
    rw [stretch_linear b (U'+1),stretch_linear b (b+V')] at e u
    rw [stretch_linear b A,stretch_linear b C]
    rcases balance_step f.2.2 (stretch b 1 0 x) (stretch b 1 0 t)
      f.1 (f.1.trans f.2.1) with o|o <;> omega
  intro h
  have t : 1 ≤ A ∧ b ≤ C ∧ A-1 ≤ W ∧ C-b ≤ W ∧ A-1+(C-b) ≤ F := by
    unfold C A firstPart S
    omega
  exact ⟨A-1,C-b,t.2.2.1,t.2.2.2.1,t.2.2.2.2,by
    rw [Nat.sub_add_cancel t.1,Nat.add_sub_of_le t.2.1]; exact h⟩

variable [NeZero n]

theorem fixed_budget (h : 2 ≤ b) (e : 0 ≤ d) :
    let q := uniform n
    let S := ⌊n*((b+1:ℝ)*d)⌋₊
    Feasible q fare 0 (fun s => premium (⟨s,q⟩ : Pair _) (symmetricBox h) ≤ d) M ↔
      FitsAt n b (firstPart b S) (lastPart b S) n 0 (Fintype.card M) := by
  intro q S
  have t := integer_budget (n := n) (M := M) (b := b) (e := (b+1:ℝ)*d)
    (by omega) (le_refl (0:ℝ))
  have l := t.trans (left_free (b := b) (by omega) (by positivity) n (Fintype.card M))
  simpa only [Feasible,symmetric_gap,weightedCost,zero_mul,zero_add] using l

theorem context_budget (h : 2 ≤ b) (e : 0 ≤ d) :
    let q := uniform n
    let F := ⌊n*((b+1:ℝ)*d)⌋₊
    let W := ⌊n*(b*d)⌋₊
    Feasible q fare 0
      (fun s => ContextBound (fun _ : Unit => (⟨s,q⟩ : Pair _)) (symmetricBox h) d) M ↔
      SidePlan n b F W (Fintype.card M) := by
  intro q F W
  have v : 1 ≤ b := by omega
  have z := n_real n
  have eq (s : Law (Fin n)) := symmetric_margin (⟨s,q⟩ : Pair _) h
    (fun _ _ => uniform_full _) e
  constructor
  · rintro ⟨f,G,a,k⟩
    let s := outputLaw q f G
    let P := (⟨s,q⟩ : Pair (Fin n))
    have r : TestsMet (priceTests b (tv P) (leftCost b P) (rightCost b P)) q s :=
      (price_met v _ _).mpr ⟨le_rfl,le_rfl,le_rfl⟩
    have u : 0 ≤ leftCost b P := mul_nonneg (Nat.cast_nonneg _) (deficit_nonneg _ _)
    have w : 0 ≤ rightCost b P := mul_nonneg (Nat.cast_nonneg _) (deficit_nonneg _ _)
    obtain ⟨l,j,t⟩ := (eq s).mp k
    have g := (price_width v (tv_nonneg P) u w).mp ⟨f,G,a,r⟩
    refine ⟨_,_,Nat.floor_mono (mul_le_mul_of_nonneg_left l z.le),
      Nat.floor_mono (mul_le_mul_of_nonneg_left j z.le),?_,
      relax_fit g le_rfl le_rfl (Or.inr le_rfl)⟩
    apply Nat.le_floor
    push_cast
    exact (add_le_add (Nat.floor_le (mul_nonneg z.le u)) (Nat.floor_le (mul_nonneg z.le w))).trans
      (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left t z.le)
  rintro ⟨U,V,l,j,t,g⟩
  have f (i : ℕ) : ⌊n*((i:ℝ)/n)⌋₊ = i := by
    rw [mul_div_cancel₀ _ z.ne',Nat.floor_natCast]
  have y (i : ℕ) : (0:ℝ) ≤ i/(n:ℝ) := by positivity
  obtain ⟨f',G,a,k⟩ := (price_width (n := n) (M := M) v (y n) (y U) (y V)).mpr
    (by rw [f,f,f]; exact relax_fit g le_rfl le_rfl (Or.inl (by omega)))
  refine ⟨f',G,a,(eq _).mpr ?_⟩
  obtain ⟨_,x,y⟩ := (price_met v _ _).mp k
  have r := Nat.floor_le (show 0 ≤ (n:ℝ)*(b*d) by positivity)
  have s := Nat.floor_le (show 0 ≤ (n:ℝ)*((b+1:ℝ)*d) by positivity)
  have u := (Nat.cast_le.mpr l).trans r
  have w := (Nat.cast_le.mpr j).trans r
  have o := (Nat.cast_le.mpr t).trans s
  push_cast at o
  refine ⟨x.trans ((div_le_iff₀ z).mpr (by linarith only [u])),
    y.trans ((div_le_iff₀ z).mpr (by linarith only [w])),(add_le_add x y).trans ?_⟩
  rw [← add_div,div_le_iff₀ z]; linarith only [o]

end Carry

#print axioms Carry.side_budget
#print axioms Carry.fixed_budget
#print axioms Carry.context_budget
