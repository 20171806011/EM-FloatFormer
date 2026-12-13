import Dual
namespace Dimension
noncomputable section
variable {S A O : Type} [Fintype (Row S A)] {μ : Law (Row S A)}
  {s : S} {o : Decoder S O} {F : Target A O} {T j : ℕ} {a e : ℝ} {d : Row S A}

def fixedMass (μ : Law (Row S A)) (T : ℕ) (s : S) (o : Decoder S O) (F : Target A O) :=
  ∑ d, μ.p d * bit (allWords s o F (List.replicate T d))

theorem fixed_draw (μ : Law (Row S A)) (T : ℕ) (s : S) (o : Decoder S O) (F : Target A O) :
    fixedMass μ T s o F = mass μ 1 (fun v => ∀ d, v=[d] → allWords s o F (List.replicate T d)) := by
  simp [fixedMass,mass,E]

theorem reversed_good (g : goodOne μ (rightView o) j [d]) :
    (2/3:ℝ) ≤ mass μ j (fun v => rightRel o v.reverse (List.replicate j d)) := by
  unfold mass
  rw [rev μ j (fun v => bit (rightRel o v (List.replicate j d)))]
  exact g d rfl

theorem join_draw (le : j≤T) (tiny : e<1/4)
    (win : 1-e ≤ mass μ T (allWords s o F))
    (left : goodOne μ (leftView s) j [d]) (right : goodOne μ (rightView o) (T-j) [d]) :
    allWords s o F (List.replicate T d) := by
  have l : (2/3:ℝ) ≤ mass μ j (fun u => leftRel s u (List.replicate j d)) := left d rfl
  have r := reversed_good right
  by_contra bad
  have ub : mass μ (j+(T-j)) (allWords s o F) ≤
      1 - mass μ j (fun u => leftRel s u (List.replicate j d)) *
        mass μ (T-j) (fun v => rightRel o v.reverse (List.replicate (T-j) d)) := by
    apply avoid
    intro u v lu lv p q good
    apply bad
    rw [←Nat.add_sub_of_le le,List.replicate_add]
    intro x len
    obtain ⟨xs,ys,lx,ly,rfl⟩ := factor x _ _ len
    have ax : xs.length=u.length := by simpa [lu] using lx
    have ay : ys.length=v.length := by simpa [lv] using ly
    have post := q.2 (run s u xs) ys (by simpa using ay)
    rw [List.reverse_replicate,List.reverse_reverse] at post
    rw [split _ _ _ lx,←p.2 _ ax,←post]
    exact actual good _ _ ax ay
  rw [Nat.add_sub_of_le le] at ub
  nlinarith [mul_le_mul l r (by norm_num) (by linarith)]

/-- Width-free. The entire table is drawn once from the original law,
    and then reused at every date without additional state. -/
theorem simultaneous (le : j≤T) (en : 0≤e) (small : 4*e<a) (bound : a≤1)
    (win : 1-e ≤ mass μ T (allWords s o F))
    (l : ∀ i, i≤j → a≤mass μ (T-i) (separate o))
    (r : ∀ i, i≤T-j → a≤mass μ (T-i) (reach s)) :
    1-2*e/(a-2*e) ≤ fixedMass μ T s o F := by
  have risk : mass μ T (fun u => ¬allWords s o F u) ≤ e := by rw [error_mass]; linarith
  have risk' : mass μ T (fun u => ¬allWords s o F u.reverse) ≤ e := by
    unfold mass
    rw [rev μ T (fun v => bit (¬allWords s o F v))]
    exact risk
  have left := one_side le en small risk (guardL l)
  have right := one_side (by omega : T-j≤T) en small risk' (guardR r)
  rw [fixed_draw]
  have eq : 1-2*e/(a-2*e)=2*chance a e-1 := by unfold chance; ring
  rw [eq]
  refine le_trans (both_good left right) (subset ?_)
  intro u _ h d eq
  subst u
  exact join_draw le (by linarith) win h.1 h.2

theorem support {c : ℝ} (pos : 0<c) (many : c≤fixedMass μ T s o F) :
    ∃ d, 0<μ.p d ∧ allWords s o F (List.replicate T d) := by
  by_contra! no
  have ub : fixedMass μ T s o F ≤ 0 := by
    apply Finset.sum_nonpos
    intro d _
    rcases eq_or_lt_of_le (μ.ok d) with z|p
    · rw [←z]; simp
    · simp [bit,no d p]
  linarith

#print axioms fixed_draw
#print axioms reversed_good
#print axioms join_draw
#print axioms simultaneous
#print axioms support
end
end Dimension
