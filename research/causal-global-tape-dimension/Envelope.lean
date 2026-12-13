import Constants

namespace Dimension
set_option maxRecDepth 4096
noncomputable section
variable {D : Type} [Fintype D] {n m : ℕ} {ν : Law D} {A G H : List D → Prop}

theorem marginal_first (h : ∀ x y, x.length=n → y.length=m → A (x++y) → G x) :
    mass ν (n+m) A ≤ mass ν n G := by
  unfold mass
  rw [combine]
  apply mono
  intro x hx
  rw [←constant ν m (bit (G x))]
  apply mono
  intro y hy
  by_cases b : A (x++y)
  · rw [yes b,yes (h x y hx hy b)]
  · rw [no b]
    unfold bit
    split <;> simp

theorem marginal_last (h : ∀ x y, x.length=n → y.length=m → A (x++y) → H y) :
    mass ν (n+m) A ≤ mass ν m H := by
  unfold mass
  rw [combine,commute ν n m (fun x y => bit (A (x++y)))]
  apply mono
  intro y hy
  rw [←constant ν n (bit (H y))]
  apply mono
  intro x hx
  by_cases b : A (x++y)
  · rw [yes b,yes (h x y hx hy b)]
  · rw [no b]
    unfold bit
    split <;> simp


variable {S A O : Type} [Fintype S] [Fintype (Row S A)] {μ : Law (Row S A)}
  {s : S} {o : Decoder S O} {F : Target A O} {T i j : ℕ} {e : ℝ}

def high (e : ℝ) (μ : Law (Row S A)) (s : S) (o : Decoder S O) (F : Target A O) (T : ℕ) :=
  1-e ≤ mass μ T (allWords s o F)

def X (μ : Law (Row S A)) (s : S) (i : ℕ) := mass μ i (reach s)
def Y (μ : Law (Row S A)) (o : Decoder S O) (i : ℕ) := mass μ i (separate o)

theorem hot (win : high e μ s o F (n+m)) (sat : wide S F n m) :
    1-e ≤ X μ s n ∧ 1-e ≤ Y μ o m := by
  unfold high at win
  constructor
  · exact win.trans (marginal_first fun u v a b g =>
      ((junction g).mp (by rwa [a,b])).1)
  · exact win.trans (marginal_last fun u v a b g =>
      ((junction g).mp (by rwa [a,b])).2)

theorem cold (win : high e μ s o F (n+m)) (slack : ¬wide S F n m) :
    X μ s n * Y μ o m ≤ e := by
  have e : mass μ (n+m) (allWords s o F) ≤ 1 - X μ s n * Y μ o m := by
    apply avoid
    intro u v a b r e good
    exact slack (by rw [←a,←b]; exact (junction good).mpr ⟨r,e⟩)
  unfold high at win
  linarith

omit [Fintype S] in
theorem grow_left (μ : Law (Row S A)) (s : S) (hn : 0<n)
    (big : 1-e ≤ X μ s n) : ∀ k, (1-e)*X μ s k ≤ X μ s (k+1) := by
  have h : 1-e ≤ mass μ 1 covers := by
    unfold X at big
    rw [show n=n-1+1 by omega] at big
    exact big.trans (marginal_last fun _ _ _ _ r => end_cover r)
  intro k
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left h (bounds μ k (reach s)).1)
    (force fun _ _ _ _ r e => keep_reach r e)

omit [Fintype S] in
theorem grow_right (μ : Law (Row S A)) (o : Decoder S O) (hm : 0<m)
    (big : 1-e ≤ Y μ o m) : ∀ k, (1-e)*Y μ o k ≤ Y μ o (k+1) := by
  have h : 1-e ≤ mass μ 1 injects := by
    unfold Y at big
    rw [show m=1+(m-1) by omega] at big
    exact big.trans (marginal_first fun _ _ _ _ r => start_inj r)
  intro k
  rw [Nat.add_comm k 1]
  exact le_trans (mul_le_mul_of_nonneg_right h (bounds μ k (separate o)).1)
    (force fun _ _ _ _ d e => keep_sep d e)

theorem anchor {W : ℕ} {e : ℝ} (u : Budget W e) {H : List D → Prop} {G : List D → List D → Prop}
    (ample : bulk W e ≤ mass ν m H)
    (win : 1-e ≤ E ν m (fun y => mass ν n (fun x => G x y))) :
    ∃ y, y.length=m ∧ H y ∧ peak W < mass ν n (fun x => G x y) := by
  by_contra! none
  have b : E ν m (fun y => mass ν n (fun x => G x y)) ≤ 1-slack W * mass ν m H := by
    unfold mass
    rw [←scale,←constant ν m 1,←minus]
    apply mono
    intro y l
    dsimp only
    by_cases h : H y
    · rw [yes h]
      have e := none y l h
      unfold mass at e
      unfold peak at e
      linarith
    · rw [no h]
      have e := (bounds ν n (fun x => G x y)).2
      unfold mass at e
      linarith
  linarith [u.pay, mul_le_mul_of_nonneg_left ample (slack_pos W).le]

variable {u v w : Tape S A} {d : Row S A}

def sameL (s : S) (i : ℕ) (u w : Tape S A) :=
  ∀ x, x.length=i → run s u x = run s w x
def sameR (o : Decoder S O) (j : ℕ) (v w : Tape S A) :=
  ∀ z y, y.length=j → o (run z v y) = o (run z w y)

/-- A single tape in the opposite direction pins the whole map, not
    merely the law of an answer to one word. -/
theorem fixL (B : Budget (Fintype.card S) e) (win : high e μ s o F (n+m)) (bulk : bulk (Fintype.card S) e≤Y μ o m) :
    ∃ u, u.length=n ∧ peak (Fintype.card S) < mass μ n (sameL s n u) := by
  unfold high mass at win
  rw [combine,commute μ n m (fun x y => bit (allWords s o F (x++y)))] at win
  obtain ⟨v,lv,h,p⟩ := anchor B (n:=n) (G:=fun x y => allWords s o F (x++y)) bulk win
  obtain ⟨u,lu,g⟩ := positive (lt_trans (by linarith [B.hi] : (0:ℝ)<peak (Fintype.card S)) p)
  refine ⟨u,lu,lt_of_lt_of_le p (subset ?_)⟩
  intro w lw good x lx
  by_contra ne
  obtain ⟨y,ly,bad⟩ := h _ _ ne
  exact bad ((actual g x y (lx.trans lu.symm) ly).trans
    (actual good x y (lx.trans lw.symm) ly).symm)

theorem fixR (B : Budget (Fintype.card S) e) (win : high e μ s o F (n+m)) (bulk : bulk (Fintype.card S) e≤X μ s n) :
    ∃ v, v.length=m ∧ peak (Fintype.card S) < mass μ m (sameR o m v) := by
  unfold high mass at win
  rw [combine] at win
  obtain ⟨u,lu,h,p⟩ := anchor B (n:=m) (G:=fun y x => allWords s o F (x++y)) bulk win
  obtain ⟨v,lv,g⟩ := positive (lt_trans (by linarith [B.hi] : (0:ℝ)<peak (Fintype.card S)) p)
  refine ⟨v,lv,lt_of_lt_of_le p (subset ?_)⟩
  intro w lw good z y ly
  obtain ⟨x,lx,rfl⟩ := h z
  exact (actual g x y lx (ly.trans lv.symm)).trans
    (actual good x y lx (ly.trans lw.symm)).symm

/-- One high-mass successor per key. Ties may be resolved independently,
    and the assembled deterministic table need not be in the support. -/
def frequent (μ : Law (Row S A)) (d : Row S A) :=
  ∀ z x, key (Fintype.card S) < mass μ 1 (fun v => run z v [x] = d z x)

attribute [local irreducible] E mass

theorem chooseRows (μ : Law (Row S A)) : ∃ d, frequent μ d := by
  have p (z : S) (x : A) := pick μ 1 (fun ds => run z ds [x])
    (r:=key (Fintype.card S)) (key_card _)
  choose d hd using p
  exact ⟨d,hd⟩

#print axioms marginal_first
#print axioms marginal_last
#print axioms hot
#print axioms cold
#print axioms grow_left
#print axioms grow_right
#print axioms anchor
#print axioms fixL
#print axioms fixR
#print axioms chooseRows
end
end Dimension
