import PrefixCapacity
import LossMoments

open Finset
noncomputable section
namespace Active
open scoped Classical

section Score
variable {W U D : Type} [Fintype U]

/-- Local score differences at visible atoms. A default must agree in the two
    models both on the fixed word and under the selected feedback experiment. -/
theorem gated_word (G : W → U → D → ℝ) (r : U → W) (d d₀ : U → D)
    (w : W) (e : ℝ) (h : ∀ f : U → D, (∑ u, G w u (f u)) ≤ e)
    (hzero : (∑ u, G w u (d₀ u)) = 0) :
    (∑ u with r u = w, (G w u (d u) - G w u (d₀ u))) ≤ e := by
  have he (u : U) :
      (if r u = w then G w u (d u) - G w u (d₀ u) else 0) =
        G w u (if r u = w then d u else d₀ u) - G w u (d₀ u) := by
    by_cases hu : r u = w <;> simp [hu]
  rw [sum_filter]
  simp only [he,sum_sub_distrib,hzero,sub_zero]
  exact h _

theorem anchored_sum [Fintype W] (G : W → U → D → ℝ) (r : U → W) (d d₀ : U → D)
    (e : W → ℝ) (h : ∀ w (f : U → D), (∑ u, G w u (f u)) ≤ e w)
    (hzero : ∀ w, (∑ u, G w u (d₀ u)) = 0)
    (hr : (∑ u, G (r u) u (d₀ u)) = 0)
    (S : W → Prop) (hs : ∀ u, S (r u)) :
    (∑ u, G (r u) u (d u)) ≤ ∑ w, if S w then e w else 0 := by
  conv_lhs => rw [← sub_zero (∑ u, G (r u) u (d u)),← hr,← sum_sub_distrib]
  rw [← sum_fiberwise univ r (fun u => G (r u) u (d u) - G (r u) u (d₀ u))]
  refine sum_le_sum (fun w _ => ?_)
  by_cases hw : S w
  · rw [ite_eq_left hw]
    apply le_trans _ (gated_word G r d d₀ w _ (h w) (hzero w))
    exact sum_le_sum (fun u hu => by rw [(mem_filter.mp hu).2])
  · have he : univ.filter (fun u => r u = w) = ∅ := by
      ext u
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      exact fun e => hw (e ▸ hs u)
    rw [ite_eq_right hw,he,sum_empty]

theorem anchored_capacity {A B : Type} [Fintype A] [Nonempty A] [Fintype B]
    (n : ℕ) (G : Word A n → U → D → ℝ) (t : Tree A B n) (obs : U → Word B n)
    (d d₀ : U → D) (e : Word A n → ℝ)
    (h : ∀ w (f : U → D), (∑ u, G w u (f u)) ≤ e w)
    (hzero : ∀ w, (∑ u, G w u (d₀ u)) = 0)
    (hr : (∑ u, G (route n t (obs u)) u (d₀ u)) = 0) :
    (∑ u, G (route n t (obs u)) u (d u)) ≤ cap (Fintype.card B) n 1 e := by
  let _w := wordFin A n
  let S (w : Word A n) := ∃ b, route n t b = w
  have he (w) : 0 ≤ e w := (hzero w).ge.trans (h w d₀)
  have hc : Fits (Fintype.card B) n 1 S := by
    have hcv : ∃ f : Unit → Tree A B n, Covered n f S := by
      refine ⟨fun _ => t, ?_⟩
      rintro w ⟨b,hb⟩
      exact ⟨(),b,hb⟩
    simpa only [Fintype.card_unit] using (coverage_iff n Unit S (B := B)).mp hcv
  apply le_trans _ ((cap_iff _ _ _ e he).1 _ hc)
  rw [weight_sum]
  exact anchored_sum G (fun u => route n t (obs u)) d d₀ e h hzero hr S
    (fun u => ⟨obs u,rfl⟩)

/-- Exact equality of all fixed decision risks leaves just the default
    score difference on the chosen adaptive route. -/
theorem default_identity (G : W → U → D → ℝ) (r : U → W) (d d₀ : U → D)
    (h : ∀ w (f : U → D), (∑ u, G w u (f u)) = 0) :
    (∑ u, G (r u) u (d u)) = ∑ u, G (r u) u (d₀ u) :=
  sum_congr rfl (fun u _ => isolate_report (G (r u)) (d₀ u) (h (r u)) u (d u))

end Score


section Quadratic

def sqLoss (y d : ℝ) : ℝ := (y-d)^2/4

theorem symmetric_square (d : ℝ) :
    (sqLoss (-1) d + sqLoss 1 d)/2 = sqLoss 0 d + 1/4 := by
  unfold sqLoss
  ring

/-- Swapping the low and high branches leaves every fixed decoder unchanged. -/
theorem fixed_square (d₀ d₁ : ℝ) :
    (sqLoss 0 d₀ + (sqLoss (-1) d₁ + sqLoss 1 d₁)/2)/2 =
    ((sqLoss (-1) d₀ + sqLoss 1 d₀)/2 + sqLoss 0 d₁)/2 := by
  rw [symmetric_square,symmetric_square]
  ring

/-- x and y are the probabilities, on each receipt, of using history
    zero's preferred action. The displayed trace costs drop nonnegative
    squared-report terms. -/
theorem square_pair (x y : ℝ) :
    1/8 ≤ max (((1-x)/4 + (1-y)/4)/2) ((x/4+y/4)/2) ∧
    max (((1-(1:ℝ))/4 + (1-0)/4)/2) ((1/4+0/4)/2) = (1:ℝ)/8 := by
  constructor
  · linarith [le_max_left (((1-x)/4 + (1-y)/4)/2) ((x/4+y/4)/2),
              le_max_right (((1-x)/4 + (1-y)/4)/2) ((x/4+y/4)/2)]
  · norm_num

end Quadratic

end Active

#print axioms Active.gated_word
#print axioms Active.anchored_sum
#print axioms Active.anchored_capacity
#print axioms Active.default_identity
#print axioms Active.symmetric_square
#print axioms Active.fixed_square
#print axioms Active.square_pair
