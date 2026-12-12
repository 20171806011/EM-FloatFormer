import TapeLaw

namespace FullCube
noncomputable section
open Finset

variable {D K : Type} [Fintype D] [Fintype K] {μ : Law D}

def tells (f : List D → K) :=
  ∀ u v, f u=f v → ∀ w, f (u++w)=f (v++w)

def hit (μ : Law D) (f : List D → K) (q : K) (n : ℕ) :=
  mass μ n (fun ds => f ds=q)

def shortDelay (p : ℕ → ℝ) :=
  ∀ a b : ℕ, 19/20 ≤ p b → (∀ i, a≤i → i<b → p i ≤ 2/25) → b≤a+7

variable {f : List D → K} {q z : K} {a b n i j : ℕ}

theorem other_atom (size : Fintype.card K ≤ 8)
    (lo : hit μ f q n ≤ 2/25) :
    ∃ z : {k : K // k≠q}, 13/100 < hit μ f z.val n := by
  classical
  by_contra! none
  have total : (∑ k : K, hit μ f k n) = 1 := by
    unfold hit mass
    rw [←exchange μ n (fun k ds => bit (f ds=k))]
    simp [bit,constant]
  have h (k : K) : hit μ f k n ≤ 13/100 - (if k=q then 5/100 else 0) := by
    by_cases e : k=q
    · subst k; simp; linarith
    · rw [ite_eq_right e,sub_zero]; exact none ⟨k,e⟩
  have sum := sum_le_sum (s:=univ) fun k _ => h k
  rw [total,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at sum
  simp only [sum_ite_eq',mem_univ,ite_true] at sum
  linarith [show (Fintype.card K:ℝ) ≤ 8 by exact_mod_cast size]

omit [Fintype K] in
theorem overlap (succ : tells f)
    (p : 13/100 < hit μ f z i) (r : 13/100 < hit μ f z j) (b : ℕ) :
    hit μ f q (j+b) - hit μ f q (i+b) < 87/100 := by
  obtain ⟨u,_,hu⟩ := positive (show 0 < hit μ f z i by linarith)
  let W (v : List D) := mass μ b (fun w => f (v++w)=q)
  have val (v : List D) (e : f v=z) : W v=W u := by
    apply same
    intro w _
    dsimp only
    rw [succ v u (e.trans hu.symm) w]
  have rg (v : List D) : 0 ≤ W v ∧ W v ≤ 1 := bounds μ _ _
  have expand (k : ℕ) : hit μ f q (k+b)=E μ k W := combine μ k b _
  have low : W u * hit μ f z i ≤ E μ i W := by
    unfold hit mass
    rw [←scale]
    apply mono
    intro v _
    by_cases e : f v=z
    · rw [yes e,mul_one,val v e]
    · rw [no e,mul_zero]; exact (rg v).1
  have high : E μ j W ≤ 1 - (1-W u)*hit μ f z j := by
    unfold hit mass
    rw [←scale,←constant μ j 1,←minus,constant]
    apply mono
    intro v _
    by_cases e : f v=z
    · rw [yes e,mul_one,val v e]
      linarith
    · rw [no e,mul_zero,sub_zero]; exact (rg v).2
  rw [expand,expand]
  by_cases k : W u = 0
  · rw [k] at high low; linarith
  · have hp := mul_lt_mul_of_pos_left p (lt_of_le_of_ne (rg u).1 (Ne.symm k))
    have hr := mul_le_mul_of_nonneg_left r.le (sub_nonneg.mpr (rg u).2)
    linarith

theorem delay (μ : Law D) (size : Fintype.card K ≤ 8) (s : tells f) (q : K) :
    shortDelay (hit μ f q) := by
  classical
  intro a b high low
  by_contra! bad
  have atoms (i : Fin 8) := other_atom size (low (a+i.val) (by omega) (by omega))
  choose z hz using atoms
  have tiny : Fintype.card {k : K // k≠q} < Fintype.card (Fin 8) := by
    have h := Fintype.card_subtype_lt (p:=fun k : K => k≠q) (x:=q) (by simp)
    rw [Fintype.card_fin]
    omega
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt z tiny
  have distinct (i j : Fin 8) (ij : i<j) (same : z i=z j) : False := by
    have e := hz i
    rw [same] at e
    have clash := overlap (q:=q) s e (hz j) (b-(a+j.val))
    rw [Nat.add_sub_of_le (by omega : a+j.val ≤ b)] at clash
    have lo := low (a+i.val+(b-(a+j.val))) (by omega) (by omega)
    linarith
  rcases lt_or_gt_of_ne ne with h|h
  · exact distinct u v h eq
  · exact distinct v u h eq.symm

def stable (p : ℕ → ℝ) := ∀ k, 19/20 * p k ≤ p (k+1)

theorem up_to_eight {p : ℕ → ℝ} (step : stable p) (h : 19/20 ≤ p n)
    (u : n≤i) (v : i≤n+8) : 5/8 ≤ p i := by
  have climb (b : ℕ) : (19/20:ℝ)^(b+1) ≤ p (n+b) := by
    induction b with
    | zero => simpa using h
    | succ b ih =>
      rw [pow_succ' _ (b+1),← Nat.add_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left ih (by norm_num)) (step _)
  have bound := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 19/20)
    (by norm_num) (show i-n+1≤9 by omega)
  have c := climb (i-n)
  rw [Nat.add_sub_of_le u] at c
  exact le_trans (by norm_num : (5/8:ℝ) ≤ (19/20:ℝ)^9) (bound.trans c)

variable {X Y : ℕ → ℝ} {J : ℕ → Prop} {T : ℕ}

/-- One high cut is enough. In each direction the nearest high cut
    is at distance at most seven, or else eight cold dates precede it. -/
theorem near (clock : shortDelay X) (step : stable Y)
    (hot : ∀ i, i≤T → J i → 19/20≤X i ∧ 19/20≤Y (T-i))
    (cold : ∀ i, i≤T → ¬J i → X i * Y (T-i) ≤ 1/20)
    (hij : i≤j) (hj : j≤T) (js : J j) :
    (∃ k, i≤k ∧ k≤i+7 ∧ k≤j ∧ J k) ∧ 5/8≤Y (T-i) := by
  classical
  have ex : ∃ k : ℕ, i≤k ∧ J k := ⟨j,hij,js⟩
  let k := Nat.find ex
  have ik : i≤k := (Nat.find_spec ex).1
  have jk : J k := (Nat.find_spec ex).2
  have kj : k≤j := Nat.find_min' ex ⟨hij,js⟩
  obtain ⟨h1,h2⟩ := hot k (by omega) jk
  have close : k≤i+7 := by
    by_contra! far
    have low (a : ℕ) (l : k-8≤a) (u : a<k) : X a ≤ 2/25 := by
      have n : ¬J a := fun g => (show ¬k≤a by omega)
        (Nat.find_min' ex ⟨by omega,g⟩)
      have bound := cold a (by omega) n
      have good := up_to_eight (i:=T-a) step h2 (by omega) (by omega)
      by_contra! bad
      nlinarith
    have v := clock (k-8) k h1 low
    omega
  exact ⟨⟨k,ik,close,kj,jk⟩,up_to_eight step h2 (by omega) (by omega)⟩

#print axioms other_atom
#print axioms overlap
#print axioms delay
#print axioms up_to_eight
#print axioms near
end
end FullCube
