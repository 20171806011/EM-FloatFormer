import Probe

/-! Finite weighted-counting converse (no information inequality oracle).
For each finite horizon the seed S may be the complete public or private
assignment of counterfactual controller choices; the two sensors' draws
are never included in this seed. -/
noncomputable section
namespace Twin
namespace Coins
open _root_.Twin.Ring Filter Topology
variable {n : ℕ} {a e q : ℝ} {M S : Type}

def dist (v w : Block n) : ℝ := ∑ i, miss (v i) (w i)

def vol (n : ℕ) (a : ℝ) : ℝ :=
  ∑ v : Block n, max (a - dist v (fun _ => false)) 0

def flip (c : Block n) : Block n ≃ Block n where
  toFun v i := v i ^^ c i
  invFun v i := v i ^^ c i
  left_inv v := by funext i; change ((v i ^^ c i) ^^ c i) = v i; cases v i <;> cases c i <;> rfl
  right_inv v := by funext i; change ((v i ^^ c i) ^^ c i) = v i; cases v i <;> cases c i <;> rfl

theorem vol_same (c : Block n) (a : ℝ) :
    (∑ v : Block n, max (a - dist v c) 0) = vol n a := by
  unfold vol
  apply Fintype.sum_equiv (flip c)
  intro v
  have e : dist v c = dist (flip c v) (fun _ => false) := by
    apply Finset.sum_congr rfl
    intro i _
    change miss (v i) (c i) = miss (v i ^^ c i) false
    cases v i <;> cases c i <;> rfl
  rw [e]

theorem book [Fintype M] (E : Block n → M) (B : M → Block n) (a : ℝ) :
    (∑ v : Block n, (a - dist v (B (E v)))) ≤ (Fintype.card M : ℝ) * vol n a := by
  calc
    _ ≤ ∑ v : Block n, ∑ m : M, max (a - dist v (B m)) 0 := by
      apply Finset.sum_le_sum
      intro v _
      exact (le_max_left _ (0:ℝ)).trans
        (Finset.single_le_sum (f := fun m => max (a - dist v (B m)) 0)
          (fun _ _ => le_max_right _ _) (Finset.mem_univ (E v)))
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [vol_same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

def guess (R : Fin (n+1) → Row) (z : Bool) : Block n := fun i => ((R i).cmd z).2

def errD (v : Block n) (R : Fin (n+1) → Row) : ℝ :=
  (dist v (guess R false) + dist v (guess R true))/2

theorem total_cost (v : Block n) (R : Fin (n+1) → Row) (x : ℝ)
    (hx : 0 ≤ x) (hu : x ≤ 1) :
    scale*x*errD v R ≤ ∑ i, excess (sgn (v i)*x) (R i) true := by
  calc
    _ = ∑ i, scale*x*((miss (v i) ((R i).cmd false).2 +
        miss (v i) ((R i).cmd true).2)/2) := by
      simp only [errD,dist,guess,← Finset.mul_sum, div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      exact fun i _ => mode_lower (v i) (R i) hx hu

theorem book_both [Fintype M] (E : Block n → M) (R : M → Fin (n+1) → Row) (a : ℝ) :
    (∑ v : Block n, (a - errD v (R (E v)))) ≤ (Fintype.card M : ℝ) * vol n a := by
  have h₀ := book E (fun m => guess (R m) false) a
  have h₁ := book E (fun m => guess (R m) true) a
  simp only [errD,Finset.sum_sub_distrib,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib] at h₀ h₁ ⊢
  linarith only [h₀,h₁]

theorem fixed_seed [Fintype M] (E : Block n → M) (R : M → Fin (n+1) → Row)
    (a x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    (2:ℝ)^(n+1)*(scale*x*a) -
      (∑ v : Block n, ∑ i, excess (sgn (v i)*x) (R (E v) i) true)
      ≤ scale*x*((Fintype.card M : ℝ)*vol n a) := by
  have h₁ : scale*x*(∑ v : Block n, (a - errD v (R (E v)))) ≤
      scale*x*((Fintype.card M : ℝ)*vol n a) :=
    mul_le_mul_of_nonneg_left (book_both E R a) (mul_nonneg scale_pos.le hx)
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun (v : Block n) _ =>
    total_cost v (R (E v)) x hx hu)
  rw [←Finset.mul_sum] at h₂
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ, nsmul_eq_mul,
    show Fintype.card (Block n) = 2^(n+1) by simp [Block], Nat.cast_pow,Nat.cast_ofNat] at h₁
  linarith only [h₁,h₂]

theorem mix_linear [Fintype S] (p : S → ℝ)
    (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1)
    (f : S → Block n → Fin (n+1) → ℝ)
    (h : ∀ v i, ∑ s, p s * f s v i ≤ e)
    (A B : ℝ)
    (fixed : ∀ s, (2:ℝ)^(n+1)*A - (∑ v, ∑ i, f s v i) ≤ B) :
    (2:ℝ)^(n+1)*(A - (n+1:ℝ)*e) ≤ B := by
  have cost : (∑ s, p s * (∑ v, ∑ i, f s v i)) ≤ (2:ℝ)^(n+1)*((n+1:ℝ)*e) := by
    calc
      _ = ∑ v, ∑ i, ∑ s, p s * f s v i := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        exact fun _ _ => Finset.sum_comm
      _ ≤ ∑ _ : Block n, ∑ _ : Fin (n+1), e := by
        exact Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun i _ => h v i))
      _ = _ := by simp [Block]
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun (s : S) _ =>
    mul_le_mul_of_nonneg_left (fixed s) (hp s))
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ht,one_mul] at b
  linarith only [cost,b]

theorem mix [Fintype M] [Fintype S] (p : S → ℝ)
    (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1)
    (E : S → Block n → M) (R : S → M → Fin (n+1) → Row)
    (a x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1)
    (h : ∀ (v : Block n) i, ∑ s, p s * excess (sgn (v i)*x) (R s (E s v) i) true ≤ e) :
    (2:ℝ)^(n+1)*(scale*x*a - (n+1:ℝ)*e) ≤ scale*x*((Fintype.card M : ℝ)*vol n a) := by
  exact mix_linear p hp ht (fun s v i => excess (sgn (v i)*x) (R s (E s v) i) true)
    h _ _ (fun s => fixed_seed (E s) (R s) a x hx hu)

def laps_ok (n : ℕ) (q e : ℝ) (M : Type) : Prop :=
  ∀ k : ℕ, ∃ (r : ℕ) (p : Fin r → ℝ) (E : Fin r → Block n → M)
    (R : Fin r → M → Fin (n+1) → Row),
    (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧
      ∀ (v : Block n) i, (∑ s, p s * excess (signal false n q
        (ext i ++ cycles v k [])) (R s (E s v) i) true) ≤ e

theorem lap_limit (n : ℕ) (a b : ℝ) (step : ∀ k : ℕ,
      (2:ℝ)^(n+1)*(scale*(q*(1-fade k))*a-(n+1:ℝ)*e)
         - scale*(q*(1-fade k))*b ≤ 0) :
    (2:ℝ)^(n+1)*(scale*q*a-(n+1:ℝ)*e) ≤ scale*q*b := by
  have hf : Tendsto fade atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hs := ((hf.const_sub 1).const_mul q).const_mul scale
  have lim := (((hs.mul_const a).sub_const ((n+1:ℝ)*e)).const_mul ((2:ℝ)^(n+1))).sub
    (hs.mul_const b)
  have bound := le_of_tendsto lim (Filter.Eventually.of_forall step)
  simpa only [sub_zero,mul_one] using (sub_nonpos.mp bound)

theorem converse [Fintype M] (hq : 0 ≤ q) (hu : q ≤ 1)
    (h : laps_ok n q e M) (a : ℝ) :
    (2:ℝ)^(n+1)*(scale*q*a-(n+1:ℝ)*e) ≤ scale*q*((Fintype.card M : ℝ)*vol n a) := by
  have step (k : ℕ) :
      (2:ℝ)^(n+1)*(scale*(q*(1-fade k))*a-(n+1:ℝ)*e)
         - scale*(q*(1-fade k))*((Fintype.card M : ℝ)*vol n a) ≤ 0 := by
    obtain ⟨_,p,E,R,hp,ht,hh⟩ := h k
    simp only [edge_many] at hh
    obtain ⟨h₀,h₁⟩ := fade_unit k
    exact sub_nonpos.mpr (mix p hp ht E R a (q*(1-fade k))
      (mul_nonneg hq (by linarith only [h₁]))
      ((mul_le_of_le_one_right hq (by linarith only [h₀])).trans hu) hh)
  exact lap_limit n a _ step

theorem distortion_form [Fintype M] (hq : 0 < q) (hu : q ≤ 1) (p : ℝ)
    (h : laps_ok n q (scale*q*p) M) (a : ℝ) :
    (2:ℝ)^(n+1)*(a-(n+1:ℝ)*p) ≤ (Fintype.card M : ℝ)*vol n a := by
  have hh := converse hq.le hu h a
  apply le_of_mul_le_mul_left _ (mul_pos scale_pos hq)
  linarith only [hh]

end Coins
end Twin
