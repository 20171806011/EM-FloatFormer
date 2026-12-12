import JoinPaths

namespace PhaseCost.Paths
open Finset
variable {M : Type} {G : Network M} {P : Scale} {m x y z : M}
variable {r t n a b l : ℕ} {C : Finset ℂ}

theorem Local.nonnegative (L : Local G P) : 0 ≤ P.δ := by
  have h := L.jump (Dates.start G) (by decide)
    (l:=0) (by simpa using P.pos) (G.empty _) (G.empty _)
  have endpt := h (by rw [sub_self, norm_zero]; linarith [P.positive])
  simpa using endpt

noncomputable def bin (σ D x : ℝ) : ℕ := ⌊(x+1)*(2*D)/σ⌋₊

theorem bin_in {σ D x : ℝ} (hs : 0 < σ) (hd : 0 < D) (hx : |x| ≤ 1/2) :
    bin σ D x ∈ range ⌈4*D/σ⌉₊ := by
  have h := abs_le.mp hx
  have xp : 0 < x+1 := by linarith
  unfold bin
  rw [mem_range, Nat.floor_lt (by positivity)]
  have strict : (x+1)*(2*D) < 4*D := by nlinarith
  exact (div_lt_div_of_pos_right strict hs).trans_le (Nat.le_ceil _)

theorem bin_diff {σ D x y : ℝ} (hs : 0 < σ) (hd : 0 < D)
    (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) (eq : bin σ D x = bin σ D y) :
    D*|x-y| ≤ σ/2 := by
  have xp : 0 < x+1 := by linarith [(abs_le.mp hx).1]
  have yp : 0 < y+1 := by linarith [(abs_le.mp hy).1]
  unfold bin at eq
  have lx := Nat.floor_le (show 0 ≤ (x+1)*(2*D)/σ by positivity)
  have ly := Nat.floor_le (show 0 ≤ (y+1)*(2*D)/σ by positivity)
  have ux := Nat.lt_floor_add_one ((x+1)*(2*D)/σ)
  have uy := Nat.lt_floor_add_one ((y+1)*(2*D)/σ)
  rw [eq] at lx ux
  have diff : |(x+1)*(2*D)/σ - (y+1)*(2*D)/σ| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs] at diff
  rw [show (x+1)*(2*D) - (y+1)*(2*D) = 2*D*(x-y) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 2*D)] at diff
  linarith

theorem large_patch {σ D : ℝ} (hs : 0 < σ) (hd : 0 < D) (V : Finset ℂ)
    (bound : ∀ v ∈ V, ‖v‖ ≤ 1/2) :
    ∃ (K : ℕ) (A : Finset ℂ), A ⊆ V ∧ V.card ≤ K*A.card ∧
      (K:ℝ) ≤ (1+4*D/σ)^2 ∧ ∀ x ∈ A, ∀ y ∈ A, D*‖x-y‖ ≤ σ := by
  let N := ⌈4*D/σ⌉₊
  let S := range N ×ˢ range N
  let cell := fun w : ℂ => (bin σ D w.re, bin σ D w.im)
  let A := fun i => V.filter (fun w => cell w = i)
  have sn : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have pos : S.Nonempty := ⟨(0,0), mem_product.mpr ⟨mem_range.mpr sn, mem_range.mpr sn⟩⟩
  obtain ⟨k, _, max⟩ := exists_max_image S (fun i => (A i).card) pos
  have re (x) (hx : x ∈ V) := (Complex.abs_re_le_norm x).trans (bound x hx)
  have im (x) (hx : x ∈ V) := (Complex.abs_im_le_norm x).trans (bound x hx)
  have inside : Set.MapsTo cell ↑V ↑S := fun x hx =>
    mem_product.mpr ⟨bin_in hs hd (re x hx), bin_in hs hd (im x hx)⟩
  refine ⟨S.card, A k, filter_subset _ _, ?_, ?_, ?_⟩
  · rw [card_eq_sum_card_fiberwise inside]
    simpa [A] using sum_le_card_nsmul S (fun i => (A i).card) (A k).card max
  · simp only [S, card_product, card_range, ← sq, Nat.cast_pow]
    have ub := Nat.ceil_lt_add_one (show 0 ≤ 4*D/σ by positivity)
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    unfold N
    linarith
  · intro x hx y hy
    obtain ⟨h₁, ex⟩ := mem_filter.mp hx
    obtain ⟨h₂, ey⟩ := mem_filter.mp hy
    have e := ex.trans ey.symm
    have xr := bin_diff hs hd (re _ h₁) (re _ h₂) (congrArg Prod.fst e)
    have xi := bin_diff hs hd (im _ h₁) (im _ h₂) (congrArg Prod.snd e)
    have abs := Complex.norm_le_abs_re_add_abs_im (x-y)
    rw [Complex.sub_re, Complex.sub_im] at abs
    linarith [mul_le_mul_of_nonneg_left abs hd.le]

theorem late_close {d a : ℕ} (P : Scale) (weight : 256*P.T ≤ d * a)
    (cap : a ≤ 5*P.S) :
    1 < d ∧ ∀ D : ℝ, D*d ≤ 7 → D ≤ P.σ := by
  have hT := P.pos
  have da : 49*P.T ≤ d^2 := by
    apply Nat.le_of_mul_le_mul_right (c:=100*P.T) _ (by positivity)
    calc
      _ = 4900 * P.T^2 := by ring
      _ ≤ 65536 * P.T^2 := Nat.mul_le_mul_right _ (by decide)
      _ = (256*P.T)^2 := by ring
      _ ≤ (d*(5*P.S))^2 :=
        Nat.pow_le_pow_left (weight.trans (Nat.mul_le_mul_left d cap)) _
      _ = (d^2*25)*P.S^2 := by ring
      _ ≤ (d^2*25)*(4*P.T) := Nat.mul_le_mul_left _ P.size
      _ = _ := by ring
  have low : 1 < d := by
    by_contra! bad
    have upper := Nat.pow_le_pow_left bad 2
    omega
  refine ⟨low, ?_⟩
  intro D h
  have sq : (49:ℝ)*P.T ≤ (d:ℝ)^2 := by exact_mod_cast da
  have aux : 7 ≤ P.σ*d := by
    have h1 := mul_le_mul_of_nonneg_left sq (sq_nonneg P.σ)
    have dp := Nat.cast_nonneg (α:=ℝ) d
    nlinarith [P.unit, mul_nonneg P.positive.le dp]
  exact le_of_mul_le_mul_right (h.trans aux) (by exact_mod_cast (show 0 < d by omega) : (0:ℝ)<d)


theorem grow_dates (L : Local G P) (cheap : 2^96*P.W ≤ P.T^5)
    (src : Dates G m r t) (small : r < P.S) (fit : 2*(t+12*n) < P.T)
    (hn : 2 ≤ n) {b : ℕ} (hb : 0 < b) (big : (b^5)^4 ≤ r) (scale : P.T ≤ 256*b*n) :
    ∃ z, Dates G z (min P.S (2^20*r)) (t+12*n) := by
  have one : 1 ≤ b^5 := Nat.one_le_pow 5 b hb
  have ub : b^5 ≤ r := by
    have h := Nat.pow_le_pow_right one (by decide : 1 ≤ 4)
    rw [pow_one] at h
    exact h.trans big
  have hr : 0 < r := by omega
  obtain ⟨x, ⟨h₁⟩⟩ := extract L src hr hn (by omega)
  have sx := h₁.next src
  obtain ⟨y, ⟨h₂⟩⟩ := extract L sx hr hn (by omega)
  have sy := h₂.next sx
  obtain ⟨z, ⟨h₃⟩⟩ := extract L sy hr hn (by omega)
  have d := h₂.many L cheap sx hr small.le (by omega) scale
  have two : 1 < h₂.D.card := by
    by_contra! h
    have bad := d.trans (Nat.mul_le_mul ub h)
    omega
  obtain ⟨l, hl, l', hl', ne, angle⟩ := L.near h₁.k h₂.D two
  obtain ⟨v, hv⟩ := h₂.existsPath _ hl
  obtain ⟨v', hv'⟩ := h₂.existsPath _ hl'
  have first := h₁.short _ h₁.mem
  have last := h₃.short _ h₃.mem
  have s := h₂.short _ hl
  have s' := h₂.short _ hl'
  let D := ‖G.rot (h₁.k+l)-G.rot (h₁.k+l')‖
  have pos : 0 < D := by
    have slope := L.chord (h₁.k+l) (h₁.k+l') (by omega) (by omega) (by omega)
    by_contra! h
    exact slope.not_ge ((mul_nonpos_of_nonpos_of_nonneg h P.positive.le).trans L.nonnegative)
  obtain ⟨K, A, subset, pack, boxes, thin⟩ := large_patch P.positive pos h₃.V
    (fun w hw => L.bounded (h₃.batch.real w hw) (by omega))
  have count := Growth.patch_bound P.positive pos.le P.unit (P.smaller r small)
    one (d:=h₂.D.card) (by omega) angle boxes
  obtain ⟨V, batch, card⟩ := link L src hr h₁.batch (h₃.batch.subset subset)
    hv hv' ne (by omega) (by omega) thin
  have cap := (L.cap src hr small.le (by omega) batch).1
  have prod : h₁.V.card*h₃.V.card ≤ V.card*K := by
    rw [card]
    apply (Nat.mul_le_mul_left _ pack).trans
    exact le_of_eq (by ring)
  rcases Growth.early_growth P.pos big (h₁.mass_at cheap scale) (h₃.mass_at cheap scale)
      cap count prod with h|h
  · exact ⟨x, (h₁.spread src hr).weaken ((min_le_right _ _).trans h.le) (by omega)⟩
  · exact ⟨z, (h₃.spread sy hr).weaken ((min_le_right _ _).trans h.le) (by omega)⟩

theorem strictly_inside (P : Scale) (j : ℕ) :
    2*(Growth.spent P.T j + 28*Growth.block P.T 0) < P.T := by
  have h := Growth.budget P.T j
  have hb : 128*Growth.block P.T 0 ≤ P.T := by
    simpa [Growth.block] using Nat.mul_div_le P.T 128
  have hh := P.pos
  omega

theorem early (L : Local G P) (cheap : 2^96*P.W ≤ P.T^5) :
    ∃ j m, Dates G m P.S (Growth.spent P.T j) := by
  let R := fun j r => ∃ m, Dates G m r (Growth.spent P.T j)
  apply Growth.reach_threshold P.sPos R ⟨G.start, Dates.start G⟩
  rintro j r low small ⟨m, src⟩
  let b := 2^j
  have hb : 0 < b := by unfold b; positivity
  have big : (b^5)^4 ≤ r := by
    unfold b
    rw [← pow_mul, ← pow_mul, show j*(5*4) = 20*j by omega, pow_mul]
    exact low
  have bs : b ≤ r := by
    have h := Nat.pow_le_pow_right hb (by decide : 1 ≤ 5*4)
    rw [pow_one, pow_mul] at h
    exact h.trans big
  have bound := (Nat.pow_le_pow_left bs 2).trans (P.smaller r small)
  have size := Growth.block_size P.large bound hb
  have budget : 2*(Growth.spent P.T j+12*Growth.block P.T j) < P.T := by
    have h := Growth.budget P.T j
    have pos := P.pos
    omega
  exact grow_dates L cheap src small budget size.1 hb big size.2


theorem late_link (L : Local G P) (cheap : 2^96*P.W ≤ P.T^5)
    (src : Dates G m P.S t) (batch : Batch G P m x a C) (pos : 0 < C.card)
    (middle : Hop G P x y (Growth.block P.T 0)) (last : Hop G P y z (Growth.block P.T 0))
    (fit : 2*(t+(a+8*Growth.block P.T 0)) < P.T) :
    ∃ b, b ≤ a+8*Growth.block P.T 0 ∧ ∃ V, Batch G P m z b V ∧ V.card = C.card*last.V.card := by
  obtain ⟨w, hw⟩ := card_pos.mp pos
  have sx := src.extend (batch.real _ hw)
  have ls := last.short _ last.mem
  have ms := middle.short _ middle.mem
  have cap := (L.cap sx P.sPos le_rfl (by omega) middle.batch).2 rfl
  obtain ⟨two, close⟩ := late_close P (middle.large cheap) cap
  obtain ⟨l, hl, l', hl', ne, angle⟩ := L.near a middle.D two
  have s := middle.short _ hl
  have s' := middle.short _ hl'
  obtain ⟨v, hv⟩ := middle.existsPath _ hl
  obtain ⟨v', hv'⟩ := middle.existsPath _ hl'
  have small := close _ angle
  refine ⟨a+l+last.k, by omega, link L src P.sPos batch last.batch hv hv' ne
    (by omega) (by omega) ?_⟩
  intro i hi j hj
  have u := last.batch.diameter L (by omega) i hi j hj
  exact (mul_le_of_le_one_right (norm_nonneg _) u).trans small

theorem autonomous_lower (L : Local G P) : P.T^5 < 2^96 * P.W := by
  by_contra! cheap
  obtain ⟨j, m, src⟩ := early L cheap
  have total := strictly_inside P j
  let n := Growth.block P.T 0
  change 2*(Growth.spent P.T j + 28*n) < P.T at total
  have hn : 2 ≤ n := by
    have e := (Growth.block_size (u:=1) P.large (by have := P.large; omega) (by decide)).1
    simpa [n, Growth.block] using e
  obtain ⟨x₁, ⟨h₁⟩⟩ := extract L src P.sPos hn (by omega)
  have s₁ := h₁.next src
  obtain ⟨x₂, ⟨h₂⟩⟩ := extract L s₁ P.sPos hn (by omega)
  have s₂ := h₂.next s₁
  obtain ⟨x₃, ⟨h₃⟩⟩ := extract L s₂ P.sPos hn (by omega)
  have s₃ := h₃.next s₂
  obtain ⟨x₄, ⟨h₄⟩⟩ := extract L s₃ P.sPos hn (by omega)
  have s₄ := h₄.next s₃
  obtain ⟨x₅, ⟨h₅⟩⟩ := extract L s₄ P.sPos hn (by omega)
  have s₅ := h₅.next s₄
  obtain ⟨x₆, ⟨h₆⟩⟩ := extract L s₅ P.sPos hn (by omega)
  have s₆ := h₆.next s₅
  obtain ⟨x₇, ⟨h₇⟩⟩ := extract L s₆ P.sPos hn (by omega)
  have first := pair_lengths L src h₁ h₂ h₃ (by omega) (h₂.two cheap)
  have last := pair_lengths L s₄ h₅ h₆ h₇ (by omega) (h₆.two cheap)
  have k₁ := h₁.short _ h₁.mem
  have p₁ := Nat.lt_trans (by decide : 0 < 1) (h₁.two cheap)
  have p₃ := Nat.lt_trans (by decide : 0 < 1) (h₃.two cheap)
  have p₅ := Nat.lt_trans (by decide : 0 < 1) (h₅.two cheap)
  obtain ⟨a, fa, A, ba, ca⟩ := late_link L cheap src h₁.batch p₁ h₂ h₃ (by omega)
  have pa : 0 < A.card := ca.symm ▸ Nat.mul_pos p₁ p₃
  obtain ⟨b, fb, B, bb, cb⟩ := late_link L cheap src ba pa h₄ h₅ (by omega)
  have pb : 0 < B.card := cb.symm ▸ Nat.mul_pos pa p₅
  obtain ⟨c, fc, C, bc, cc⟩ := late_link L cheap src bb pb h₆ h₇ (by omega)
  have cap := (L.cap src P.sPos le_rfl (by omega) bc).2 rfl
  rw [cc, cb, ca] at cap
  have small : (5*P.S)^2 ≤ 100*P.T := by
    rw [mul_pow]
    have size := P.size
    omega
  exact Growth.seven_hops P.pos (h₁.large cheap) (h₃.large cheap) (h₅.large cheap)
    (h₇.large cheap) small cap first last

#print axioms late_link
#print axioms autonomous_lower

#print axioms grow_dates
#print axioms strictly_inside
#print axioms early

#print axioms Local.nonnegative
#print axioms bin_in
#print axioms bin_diff
#print axioms large_patch
#print axioms late_close
end PhaseCost.Paths
