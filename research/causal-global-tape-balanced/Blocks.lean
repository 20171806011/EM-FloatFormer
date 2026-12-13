import Whole
namespace Dimension
noncomputable section
variable {D : Type} [Fintype D] {n m K : ℕ} {ν : Law D} {A G H : List D → Prop}
  {e : ℝ}

theorem first_part (h : ∀ x y, x.length=n → y.length=m → A (x++y) → G x) :
    mass ν (n+m) A ≤ mass ν n G := by
  have h' := inside (G:=G) (H:=fun _ => True) (A:=A) (n:=n) (m:=m)
    ν (fun x y a b g => ⟨h x y a b g,trivial⟩)
  simpa [mass,bit,constant] using h'

theorem last_part (h : ∀ x y, x.length=n → y.length=m → A (x++y) → H y) :
    mass ν (n+m) A ≤ mass ν m H := by
  have h' := inside (G:=fun _ => True) (H:=H) (A:=A) (n:=n) (m:=m)
    ν (fun x y a b g => ⟨trivial,h x y a b g⟩)
  simpa [mass,bit,constant] using h'

theorem blocks {p : ℕ → ℝ} {b t : ℕ} (es : e≤1)
    (start : 1-e ≤ p b) (step : ∀ n k, k≤b → p n*(1-e) ≤ p (n+k))
    (len : b≤t) (limit : t≤b+K*b) : (1-e)^(K+1) ≤ p t := by
  induction K generalizing t with
  | zero =>
    have eq : t=b := by simp at limit; omega
    simpa [eq] using start
  | succ K ih =>
    let r := min t (b+K*b)
    have bt : b≤r := by unfold r; omega
    have z := ih bt (show r≤b+K*b by unfold r; omega)
    have st : t-r≤b := by rw [Nat.succ_mul] at limit; unfold r; omega
    have eq : r+(t-r)=t := Nat.add_sub_of_le (by unfold r; omega)
    have h := step r (t-r) st
    rw [eq] at h
    rw [pow_succ]
    exact le_trans (mul_le_mul_of_nonneg_right z (sub_nonneg.mpr es)) h

variable {S A O : Type} [Fintype (Row S A)] {μ : Law (Row S A)}
  {s : S} {o : Decoder S O} {F : Target A O} {T j : ℕ}

theorem extendL (start : 1-e≤mass μ j (reach s)) (n k : ℕ) (h : k≤j) :
    mass μ n (reach s)*(1-e) ≤ mass μ (n+k) (reach s) := by
  have amp : 1-e≤mass μ k covers := by
    have u : 1-e≤mass μ (j-k+k) (reach s) := by rwa [Nat.sub_add_cancel h]
    exact u.trans (last_part fun _ _ _ _ p => end_cover p)
  exact le_trans (mul_le_mul_of_nonneg_left amp (bounds μ n (reach s)).1)
    (force fun _ _ _ _ g p => keep_reach g p)

theorem extendR (start : 1-e≤mass μ j (separate o)) (n k : ℕ) (h : k≤j) :
    mass μ n (separate o)*(1-e) ≤ mass μ (n+k) (separate o) := by
  have amp : 1-e≤mass μ k injects := by
    have u : 1-e≤mass μ (k+(j-k)) (separate o) := by rwa [Nat.add_sub_of_le h]
    exact u.trans (first_part fun _ _ _ _ p => start_inj p)
  rw [Nat.add_comm,mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right amp (bounds μ n (separate o)).1)
    (force fun _ _ _ _ g p => keep_sep g p)

theorem pin [Fintype S] (le : j≤T) (win : 1-e≤mass μ T (allWords s o F))
    (sat : wide S F j (T-j)) :
    1-e ≤ mass μ j (reach s) ∧ 1-e ≤ mass μ (T-j) (separate o) := by
  have win' : 1-e≤mass μ (j+(T-j)) (allWords s o F) := by rwa [Nat.add_sub_of_le le]
  exact ⟨win'.trans (first_part fun _ _ a b g => ((junction g).mp (by rwa [a,b])).1),
    win'.trans (last_part fun _ _ a b g => ((junction g).mp (by rwa [a,b])).2)⟩

/-- The constant depends on the imbalance K but not on the number of names. -/
theorem balanced [Fintype S] {a : ℝ} (le : j≤T) (en : 0≤e) (es : e≤1)
    (small : 4*e<a) (keep : a≤(1-e)^(K+1))
    (left : j≤K*(T-j)) (right : T-j≤K*j)
    (win : 1-e≤mass μ T (allWords s o F)) (sat : wide S F j (T-j)) :
    1-2*e/(a-2*e) ≤ fixedMass μ T s o F := by
  obtain ⟨f,g⟩ := pin le win sat
  apply simultaneous le en small (keep.trans (pow_le_one₀ (sub_nonneg.mpr es) (sub_le_self _ en))) win
  · intro i lt
    exact le_trans keep (blocks (p:=fun n => mass μ n (separate o)) es g
      (extendR g) (by omega) (by omega))
  · intro i lt
    exact le_trans keep (blocks (p:=fun n => mass μ n (reach s)) es f
      (extendL f) (by omega) (by omega))

theorem balanced_99 [Fintype S] (le : j≤T)
    (left : j≤64*(T-j)) (right : T-j≤64*j)
    (win : 99/100≤mass μ T (allWords s o F)) (sat : wide S F j (T-j)) :
    23/24 ≤ fixedMass μ T s o F := by
  have h := balanced (e:=1/100) (a:=1/2) le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) left right (by convert win using 1; norm_num) sat
  norm_num at h
  exact h

theorem ratio319 [Fintype S] (le : j≤T)
    (left : j≤319*(T-j)) (right : T-j≤319*j)
    (win : 99/100≤mass μ T (allWords s o F)) (sat : wide S F j (T-j)) :
    ∃ d, 0<μ.p d ∧ allWords s o F (List.replicate T d) := by
  have h := balanced (e:=1/100) (a:=401/10000) le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num; rw [show 320=160+160 by decide,pow_add]; norm_num) left right (by convert win using 1; norm_num) sat
  exact support (by norm_num) h

#print axioms first_part
#print axioms last_part
#print axioms blocks
#print axioms extendL
#print axioms extendR
#print axioms pin
#print axioms balanced
#print axioms balanced_99
#print axioms ratio319
end
end Dimension
