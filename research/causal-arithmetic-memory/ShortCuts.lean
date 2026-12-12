import Canonical
noncomputable section
namespace Reference

variable {K : ℕ} {w x y : ℝ}

abbrev CutIndex (K : ℕ) := Bool × Bool × Fin (2*K+1) × Fin 3
abbrev GridIndex (K : ℕ) := Bool × Fin K
abbrev Index (K : ℕ) := (CutIndex K) ⊕ (GridIndex K)

def residual (w : ℝ) (r : Bool) (k : ℤ) (j : Fin 3) :=
  let m := 3*coord w r*k
  ((⌊m⌋:ℝ)+j.val+1-m)/3

def shortCut (w : ℝ) (K : ℕ) (i : CutIndex K) :=
  test w i.1 i.2.1 (residual w i.1 ((i.2.2.1.val:ℤ)-K) i.2.2.2)

def grid (K : ℕ) (i : GridIndex K) (z : XY) :=
  (if i.1 then z.2 else z.1)*K-i.2.val

def audit (w : ℝ) (K : ℕ) : Index K → XY → ℝ :=
  Sum.elim (shortCut w K) (grid K)

def view (w : ℝ) (K : ℕ) (a : Word) := fun i => sign (audit w K i (state a))

theorem audit_aff (w : ℝ) (K : ℕ) (i : Index K) : Aff (audit w K i) := by
  cases i with
  | inl t => exact test_aff _ _ _ _
  | inr t =>
    change Aff (grid K t)
    obtain ⟨r,j⟩ := t
    cases r
    · exact ⟨K,0,-(j.val:ℝ),fun _ => by simp [grid]; ring⟩
    exact ⟨0,K,-(j.val:ℝ),fun _ => by simp [grid]; ring⟩

theorem audit_labels (w : ℝ) (K : ℕ) : Labels (view w K) ((26*K+12)^2+1) := by
  have n : Fintype.card (Index K) = 26*K+12 := by
    simp [Index,CutIndex,GridIndex]; ring
  have z := arrange (audit_aff w K)
  rw [n] at z
  exact change_labels (g:=state) z (fun _ _ eq => eq)

theorem short_index (r s : Bool) (k m : ℤ) (t : ℝ) (a : -(K:ℤ) ≤ k) (b : k ≤ K)
    (e : 3*t=m-3*coord w r*k) (l : 0 < t) (u : t < 1) :
    ∃ i : CutIndex K, shortCut w K i = test w r s t := by
  let v := 3*coord w r*k
  let h := ⌊v⌋
  have x : (h:ℝ) ≤ v := Int.floor_le _
  have y : v < h+1 := Int.lt_floor_add_one _
  change 3*t=m-v at e
  have p : h < m := by exact_mod_cast (show (h:ℝ) < m by linarith)
  have q : m < h+4 := by exact_mod_cast (show (m:ℝ) < h+4 by linarith)
  let j : Fin 3 := ⟨(m-h-1).toNat,by omega⟩
  let i : Fin (2*K+1) := ⟨(k+K).toNat,by omega⟩
  have f : (i.val:ℤ)-K = k := by unfold i; dsimp; omega
  have g : (j.val:ℝ)=(m:ℝ)-h-1 := by
    exact_mod_cast (show (j.val:ℤ)=m-h-1 by unfold j; dsimp; omega)
  have v : residual w r k j=t := by
    change ((h:ℝ)+j.val+1-v)/3=t
    linarith
  exact ⟨(r,s,i,j),by simp only [shortCut,f,v]⟩

theorem short_same (h : Cal w) {a b : Word} (e : view w K a=view w K b)
    (v : Word) (small : scale v ≤ K) : MatchAt w (state a) (state b) v := by
  apply suffices_active h (reachable a) (reachable b) v
  intro r s k m t p q z l u
  obtain ⟨i,f⟩ := short_index (K:=K) r s k m t (by omega) (by omega) z l u
  rw [← f]
  exact congrFun e (Sum.inl i)

theorem grid_low (k : 0 < K) (a : 0 < x) (b : x < 1)
    (e : ∀ i : Fin K, sign (x*K-i.val)=sign (y*K-i.val)) : x-y ≤ 1/K := by
  have p : (0:ℝ) < K := by exact_mod_cast k
  let m := ⌊x*K⌋₊
  have u : m < K := by
    rw [Nat.floor_lt (by positivity)]
    exact mul_lt_of_lt_one_left p b
  have v := e ⟨m,u⟩
  have f : 0 ≤ x*K-m := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have t : 0 ≤ y*K-m := of_decide_eq_true (v.symm.trans (decide_eq_true f))
  have z : x*K < m+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ p]; linarith

theorem grid_close (k : 0 < K) {a b : Word} (e : view w K a=view w K b) :
    Close (state a) (state b) (1/K) := by
  obtain ⟨x,y,p,q⟩ := reachable a
  obtain ⟨x',y',p',q'⟩ := reachable b
  have g (r : Bool) (i : Fin K) :
      sign (grid K (r,i) (state a))=sign (grid K (r,i) (state b)) := congrFun e (Sum.inr (r,i))
  refine ⟨abs_sub_le_iff.mpr ⟨grid_low k x y (g false),grid_low k x' y' (fun i => (g false i).symm)⟩,
    abs_sub_le_iff.mpr ⟨grid_low k p q (g true),grid_low k p' q' (fun i => (g true i).symm)⟩⟩

end Reference

#print axioms Reference.audit_aff
#print axioms Reference.audit_labels
#print axioms Reference.short_index
#print axioms Reference.short_same
#print axioms Reference.grid_low
#print axioms Reference.grid_close
