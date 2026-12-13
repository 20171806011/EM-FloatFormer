import Cuts

namespace FullCube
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

variable {μ : Law Row} {s : M} {o : Decoder} {F : Target} {T i j : ℕ}

def high (μ : Law Row) (s : M) (o : Decoder) (F : Target) (T : ℕ) :=
  19/20 ≤ mass μ T (allWords s o F)

def X (μ : Law Row) (s : M) (i : ℕ) := mass μ i (reach s)
def Y (μ : Law Row) (o : Decoder) (i : ℕ) := mass μ i (separate o)

theorem forward_delay (μ : Law Row) (s : M) : shortDelay (X μ s) := by
  have h : X μ s = hit μ (left s) allOn := by
    funext n
    apply same
    intro ds _
    exact congrArg bit (propext left_full.symm)
  rw [h]
  exact delay _ (by simp [Code]) (forward s) _

theorem backward_delay (μ : Law Row) (o : Decoder) : shortDelay (Y μ o) := by
  have h : Y μ o = hit μ (fun ds => right o ds.reverse) allOn := by
    funext n
    unfold Y hit mass
    rw [←rev μ n (fun ds => bit (separate o ds))]
    apply same
    intro ds _
    exact congrArg bit (propext right_full.symm)
  rw [h]
  exact delay _ (by simp [Code]) (backward o) _

theorem hot (win : high μ s o F (n+m)) (sat : wide F n m) :
    19/20 ≤ X μ s n ∧ 19/20 ≤ Y μ o m := by
  unfold high at win
  constructor
  · exact win.trans (marginal_first fun u v a b g =>
      ((junction g).mp (by rwa [a,b])).1)
  · exact win.trans (marginal_last fun u v a b g =>
      ((junction g).mp (by rwa [a,b])).2)

theorem cold (win : high μ s o F (n+m)) (slack : ¬wide F n m) :
    X μ s n * Y μ o m ≤ 1/20 := by
  have e : mass μ (n+m) (allWords s o F) ≤ 1 - X μ s n * Y μ o m := by
    apply avoid
    intro u v a b r e good
    exact slack (by rw [←a,←b]; exact (junction good).mpr ⟨r,e⟩)
  unfold high at win
  linarith

theorem grow_left (μ : Law Row) (s : M) (hn : 0<n)
    (big : 19/20 ≤ X μ s n) : stable (X μ s) := by
  have h : 19/20 ≤ mass μ 1 covers := by
    unfold X at big
    rw [show n=n-1+1 by omega] at big
    exact big.trans (marginal_last fun _ _ _ _ r => end_cover r)
  intro k
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left h (bounds μ k (reach s)).1)
    (force fun _ _ _ _ r e => keep_reach r e)

theorem grow_right (μ : Law Row) (o : Decoder) (hm : 0<m)
    (big : 19/20 ≤ Y μ o m) : stable (Y μ o) := by
  have h : 19/20 ≤ mass μ 1 injects := by
    unfold Y at big
    rw [show m=1+(m-1) by omega] at big
    exact big.trans (marginal_first fun _ _ _ _ r => start_inj r)
  intro k
  rw [Nat.add_comm k 1]
  exact le_trans (mul_le_mul_of_nonneg_right h (bounds μ k (separate o)).1)
    (force fun _ _ _ _ d e => keep_sep d e)

theorem before (win : high μ s o F T) (_p : 0<j) (q : j<T) (sat : wide F j (T-j))
    (hi : i≤j) :
    (∃ k, i≤k ∧ k≤i+7 ∧ k≤j ∧ wide F k (T-k)) ∧ 5/8 ≤ Y μ o (T-i) := by
  have h := hot (μ:=μ) (s:=s) (o:=o) (by rwa [Nat.add_sub_of_le q.le]) sat
  exact near (T:=T) (J:=fun n => wide F n (T-n)) (forward_delay μ s)
    (grow_right μ o (by omega : 0<T-j) h.2)
    (fun n len => hot (by rwa [Nat.add_sub_of_le len]))
    (fun n len => cold (by rwa [Nat.add_sub_of_le len]))
    hi q.le sat

theorem after (win : high μ s o F T) (p : 0<j) (q : j<T) (sat : wide F j (T-j))
    (hi : j≤i) (len : i≤T) :
    (∃ k, T-i≤k ∧ k≤T-i+7 ∧ k≤T-j ∧ wide F (T-k) k) ∧ 5/8 ≤ X μ s i := by
  have h := hot (μ:=μ) (s:=s) (o:=o) (by rwa [Nat.add_sub_of_le q.le]) sat
  have b := near (T:=T) (J:=fun n => wide F (T-n) n) (backward_delay μ o)
    (grow_left μ s p h.1)
    (fun n hl d => (hot (μ:=μ) (s:=s) (o:=o) (by rwa [Nat.sub_add_cancel hl]) d).symm)
    (fun n hl d => by rw [mul_comm]; exact cold (by rwa [Nat.sub_add_cancel hl]) d)
    (show T-i≤T-j by omega) (by omega) (by rw [show T-(T-j)=j by omega]; exact sat)
  rwa [show T-(T-i)=i by omega] at b

theorem interval (win : high μ s o F T)
    {l r : ℕ} (hl : 0<l) (hr : r<T)
    (a : wide F l (T-l)) (b : wide F r (T-r)) (li : l≤i) (ir : i≤r) :
    wide F i (T-i) := by
  have x := (after win hl (by omega) a li (by omega)).2
  have y := (before win (by omega) hr b ir).2
  by_contra slack
  have c := cold (μ:=μ) (s:=s) (o:=o) (by rwa [Nat.add_sub_of_le (by omega : i≤T)]) slack
  nlinarith

#print axioms marginal_first
#print axioms marginal_last
#print axioms forward_delay
#print axioms backward_delay
#print axioms hot
#print axioms cold
#print axioms grow_left
#print axioms grow_right
#print axioms before
#print axioms after
#print axioms interval
end
end FullCube
