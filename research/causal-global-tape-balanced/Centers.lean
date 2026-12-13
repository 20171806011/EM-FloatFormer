import Reuse
namespace Dimension
noncomputable section
variable {D : Type}

structure View (D : Type) where
  rel : List D → List D → Prop
  refl : ∀ u, rel u u
  symm : ∀ {u v}, rel u v → rel v u
  trans : ∀ {u v w}, rel u v → rel v w → rel u w
  next : ∀ {u v}, rel u v → ∀ d, rel (u++[d]) (v++[d])

def fits (R : View D) (centers : ℕ → List D) (u : List D) :=
  R.rel u (centers u.length)

theorem aligned (R : View D) (f : ℕ → List D) : synced (fits R f) := by
  intro u v e a b d
  unfold fits at *
  rw [e] at a
  have rel := R.next (R.trans a (R.symm b)) d
  rw [List.length_append,List.length_append,e]
  exact ⟨fun g => R.trans (R.symm rel) g,fun g => R.trans rel g⟩

variable [Fintype D] {μ : Law D} {G : List D → Prop} {T n N : ℕ}
  {a e q p : ℝ} {R : View D}

def guard (μ : Law D) (G : List D → Prop) (T N : ℕ) (a : ℝ) (R : View D) :=
  ∀ u v, u.length=v.length → u.length≤N → ¬R.rel u v →
    a≤loss μ G T u + loss μ G T v

theorem centers (len : N≤T) (risk : mass μ T (fun u => ¬G u)≤e)
    (dist : guard μ G T N a R) :
    ∃ f, fits R f [] ∧ exposed μ G (fits R f) T N (a-e) := by
  have ex (n : ℕ) : ∃ v : List D, n≤N → v.length=n ∧ loss μ G T v ≤ e := by
    by_cases le : n≤N
    · have h : E μ n (loss μ G T) ≤ e := by rwa [conditional _ _ _ _ (le.trans len)]
      obtain ⟨u,l,g⟩ := mean_pick h
      exact ⟨u,fun _ => ⟨l,g⟩⟩
    · exact ⟨[],fun e => (le e).elim⟩
  choose f h using ex
  refine ⟨f,?_,?_⟩
  · have emp := List.length_eq_zero_iff.mp (h 0 (Nat.zero_le _)).1
    change R.rel [] (f 0)
    rw [emp]
    exact R.refl _
  · intro u l fail
    obtain ⟨lu,b⟩ := h u.length l
    exact sub_le_iff_le_add.mpr (le_trans (dist u _ lu.symm l fail) (add_le_add le_rfl b))

def chance (a e : ℝ) := 1-e/(a-2*e)

theorem arithmetic (en : 0≤e) (small : 4*e<a) (p1 : p≤1)
    (charge : (a-e)*(1-q)≤e) (paid : q*(2-p)≤1) :
    2/3 ≤ q ∧ chance a e ≤ p := by
  have denom : 0<a-2*e := by linarith
  have t : a-2*e ≤ (a-e)*q := by linarith
  constructor
  · by_contra! bad
    linarith [mul_lt_mul_of_pos_left bad (show 0<a-e by linarith)]
  · unfold chance
    rw [sub_le_comm,le_div_iff₀ denom]
    have z := mul_le_mul_of_nonneg_right t (show 0≤2-p by linarith)
    have k := mul_le_mul_of_nonneg_left paid (show 0≤a-e by linarith)
    linarith only [z,k]

def goodOne (μ : Law D) (R : View D) (n : ℕ) (v : List D) :=
  ∀ d, v=[d] → (2/3:ℝ) ≤ mass μ n (fun u => R.rel u (List.replicate n d))

theorem one_side (len : N≤T) (en : 0≤e) (small : 4*e<a)
    (risk : mass μ T (fun u => ¬G u) ≤ e) (dist : guard μ G T N a R) :
    chance a e ≤ mass μ 1 (goodOne μ R N) := by
  obtain ⟨f,init,ex⟩ := centers len risk dist
  have h := arithmetic en small (bounds μ 1 (repeated (fits R f) N)).2
    (stop len ex init risk) (reuse μ (aligned R f) init N)
  refine le_trans h.2 (subset ?_)
  intro v _ fixed d eq
  have r := safe_last (fixed d eq)
  unfold fits at r
  rw [List.length_replicate] at r
  refine le_trans h.1 (subset ?_)
  intro u l g
  have y := safe_last g
  unfold fits at y
  rw [l] at y
  exact R.trans y (R.symm r)

#print axioms aligned
#print axioms centers
#print axioms arithmetic
#print axioms one_side
end
end Dimension
