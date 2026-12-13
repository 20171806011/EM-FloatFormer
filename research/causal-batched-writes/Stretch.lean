import Ceiling
namespace Reveal
open Finset
open scoped Classical
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {C : Book J} {P : Process C X O} {q : Policy X J} {b k T : ℕ}

/-- An auxiliary exogenous process. Every symbol is repeated exactly k times;
this does not introduce another signal value or another possible truth. -/
def repeatSignal (P : Process C X O) (k : ℕ) : Process C X O where
  goal := P.goal
  signal x r := P.signal x (r/k)
  inside := P.inside
  full := P.full

noncomputable def micro (q : Policy X J) (b k : ℕ) (x : X) (t : ℕ) : Board J :=
  if t%k=0 then q x (t/k)
  else route (q x (t/k)) (q x (t/k+1)) (b*k) (b*(t%k))

omit [Fintype J] in
theorem boundary (pos : 0<k) (q : Policy X J) (x : X) (i : ℕ) :
    micro q b k x (k*i)=q x i := by
  simp only [micro,Nat.mul_mod_right,ite_true,Nat.mul_div_cancel_left _ pos]

theorem segment (pos : 0<k) (ok : EndB P (b*k) T q)
    (x : X) {i j : ℕ} (early : i<T) (phase : j≤k) :
    micro q b k x (k*i+j)=route (q x i) (q x (i+1)) (b*k) (b*j) := by
  have w := follows (ok.speed x i early)
  by_cases last : j=k
  · subst j
    rw [←Nat.mul_succ,boundary pos,w.finish]
  have low : j<k := by omega
  unfold micro
  rw [Nat.mul_add_div pos,Nat.div_eq_of_lt low,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt low]
  by_cases z : j=0
  · subst j
    simp [w.start]
  simp [z]

theorem subdivide (pos : 0<k) (h : EndB P (b*k) T q) :
    EndB (repeatSignal P k) b (k*T) (micro q b k) := by
  constructor
  · intro t x y s
    have first (i : ℕ) (seen : k*i<t) : P.signal x i=P.signal y i := by
      simpa only [repeatSignal,Nat.mul_div_cancel_left i pos] using s (k*i) seen
    have front : same P (t/k) x y := by
      intro i a
      have m := Nat.mul_lt_mul_of_pos_left a pos
      have n := Nat.div_add_mod t k
      exact first _ (by omega)
    unfold micro
    rw [h.causal _ _ _ front]
    by_cases z : t%k=0
    · simp [z]
    have next : same P (t/k+1) x y := by
      intro i a
      have m := Nat.mul_le_mul_left k (show i≤t/k by omega)
      have n := Nat.div_add_mod t k
      exact first _ (by omega)
    rw [h.causal _ _ _ next]
  · intro x
    simpa only [Nat.mul_zero,h.init] using boundary (b:=b) pos q x 0
  · intro x t a
    have low : t/k<T := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm])
    have nc := Nat.mod_lt t pos
    have e := segment pos h x low nc.le
    rw [Nat.div_add_mod] at e
    have l := segment (j:=t%k+1) pos h x low nc
    rw [←Nat.add_assoc,Nat.div_add_mod] at l
    rw [e,l]
    exact wide_step (follows (h.speed x _ low)).step (Nat.mul_le_mul_left b nc)
  · exact fun x => (boundary pos q x T).trans (h.done x)

omit [Fintype J] [DecidableEq J] in
theorem replay_cell (P : Process C X O) (pos : 0<k) (x : X) (t : ℕ) :
    cell P x t⊆cell (repeatSignal P k) x (k*t) := by
  intro w g
  obtain ⟨m,y,s,rfl⟩ := mem_filter.mp g
  refine mem_filter.mpr ⟨m,y,?_,rfl⟩
  intro i h
  exact s _ ((Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm]))

theorem integral_scaling (pos : 0<b) (many : 0<k) (live : C.Nonempty)
    (old : FreeB C b O) : FreeB C (b*k) O := by
  rintro X P T ⟨q,ok⟩
  have end_ok := subdivide (k:=k) many ok
  obtain ⟨num,bound⟩ := needed live (old _ _ _ ⟨_,end_ok⟩)
  apply achieves (Nat.mul_pos pos many)
  refine ⟨by rwa [Nat.mul_assoc],?_⟩
  intro x t a
  have step := bound x _ (Nat.mul_le_mul_left k a)
  rw [←Nat.mul_sub,←Nat.mul_assoc] at step
  exact (width_mono (replay_cell P many x t)).trans step

#print axioms boundary
#print axioms segment
#print axioms subdivide
#print axioms replay_cell
#print axioms integral_scaling
end Reveal
