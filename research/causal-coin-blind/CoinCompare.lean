import CoinBinomial
import CoinFrozen

noncomputable section
namespace Needle

variable {S : Type} {D : Device S} {T : ℕ}

theorem node_order {F G : Word → ℝ} {x : Word} {n : ℕ}
    (a : ∀ y : Word, y.length = x.length+n → F y ≤ G y) :
    nodes n F x ≤ nodes n G x := by
  induction n generalizing x with
  | zero => exact a x (by omega)
  | succ n ih =>
    rw [nodes,nodes]
    have t (b : Bool) : nodes n F (x ++ [b]) ≤ nodes n G (x ++ [b]) := by
      apply ih
      intro y l
      simp only [List.length_append,List.length_cons,List.length_nil] at l
      exact a y (by omega)
    exact add_le_add (t false) (t true)

theorem node_sum (F G : Word → ℝ) (x : Word) (n : ℕ) :
    nodes n (fun y => F y + G y) x = nodes n F x + nodes n G x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [nodes,ih,ih,nodes,nodes]; ring

theorem node_scale (F : Word → ℝ) (a : ℝ) (x : Word) (n : ℕ) :
    nodes n (fun y => a * F y) x = a * nodes n F x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [nodes,ih,ih,nodes]; ring

theorem expectation_nodes (p : Bool) (n : ℕ) (F : Word → ℝ) :
    nodes n (fun x => iid p x * F x) [] = avg p n F := by
  simpa only [iid,one_mul,List.nil_append] using avg_nodes p n F []

theorem transfer_lower (F G : Word → ℝ) (a : ℝ)
    (h : ∀ x : Word, x.length = T →
       iid false x * F x + iid true x * G x ≤ a * loss D mix truth x) :
    avg false T F + avg true T G ≤ a * risk D mix truth T := by
  rw [← expectation_nodes,← expectation_nodes,← node_sum,risk,← node_scale]
  exact node_order (fun y l => h y (by simpa using l))

theorem transfer_upper (F G : Word → ℝ) (a : ℝ)
    (h : ∀ x : Word, x.length = T →
       a * loss D mix truth x ≤ iid false x * F x + iid true x * G x) :
    a * risk D mix truth T ≤ avg false T F + avg true T G := by
  rw [← expectation_nodes,← expectation_nodes,← node_sum,risk,← node_scale]
  exact node_order (fun y l => h y (by simpa using l))

theorem residual {L H z x t : ℝ} (u : 0 < L) (v : 0 < H)
    (e : (L+H)*z = L/4 + 3*H/4) :
    4*t^2*(L*(z-1/4) + H*(3/4-z)) ≤ L*x^2 + H*(x-2*t)^2 := by
  have q : (L+H)*(L*(z-1/4) + H*(3/4-z)) = L*H := by
    linarith only [congrArg (fun y => (L-H)*y) e]
  apply le_of_mul_le_mul_left _ (add_pos u v)
  rw [mul_left_comm (L+H),q]
  linarith only [sq_nonneg (L*x + H*(x-2*t))]

theorem test_lower (D : Device S) (T : ℕ) (x : Word) :
    iid false x * (4*(T:ℝ)^2*(out D x-1/4) - dev false T (heads x)^2) +
    iid true x * (4*(T:ℝ)^2*(3/4-out D x) - dev true T (heads x)^2)
      ≤ (8*(T:ℝ)^2) * loss D mix truth x := by
  have e : (iid false x + iid true x)*truth x = iid false x/4 + 3*iid true x/4 := by
    have h := bayes x
    norm_num [mix,iid_cat,iid,pbit] at h
    linarith only [h]
  have u := iid_pos false x
  have v := iid_pos true x
  have q := residual (x := dev false T (heads x)) (t := T) u v e
  rw [show dev false T (heads x) - 2*(T:ℝ) = dev true T (heads x) by
       norm_num [dev,center];ring] at q
  have a := mul_le_mul_of_nonneg_left (le_abs_self (out D x - truth x))
    (show 0 ≤ (4:ℝ)*T^2*iid false x by positivity)
  have b := mul_le_mul_of_nonneg_left (neg_le_abs (out D x - truth x))
    (show 0 ≤ (4:ℝ)*T^2*iid true x by positivity)
  rw [loss,mix]
  linarith only [q,a,b]

theorem gap_lower (D : Device S) (T : ℕ) :
    4*(T:ℝ)^2 * (1/2 - (avg true T (out D) - avg false T (out D))) - 6*T
      ≤ (8*(T:ℝ)^2) * risk D mix truth T := by
  have t := transfer_lower (T := T)
    (fun x => 4*(T:ℝ)^2*(out D x-1/4) - dev false T (heads x)^2)
    (fun x => 4*(T:ℝ)^2*(3/4-out D x) - dev true T (heads x)^2)
    (8*(T:ℝ)^2) (fun x _ => test_lower D T x)
  have w (p : Bool) : avg p T (fun x => dev p T (heads x)^2) = 3*T := variance p T
  simp only [avg_sub,avg_scale,avg_const,w] at t
  linarith only [t]

theorem risk_away (h : avg true T (out D) - avg false T (out D) ≤ 1/3) (e : 36 < T) :
    1/16 < risk D mix truth T := by
  have a : (36:ℝ) < T := by exact_mod_cast e
  have p : 0 < (T:ℝ) := by linarith
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (8:ℝ)*T^2 by positivity)
  linarith only [gap_lower D T,
    mul_le_mul_of_nonneg_left h (sq_nonneg (T:ℝ)),mul_pos p (sub_pos.mpr a)]

end Needle

#print axioms Needle.node_order
#print axioms Needle.node_sum
#print axioms Needle.node_scale
#print axioms Needle.expectation_nodes
#print axioms Needle.transfer_lower
#print axioms Needle.transfer_upper
#print axioms Needle.residual
#print axioms Needle.test_lower
#print axioms Needle.gap_lower
#print axioms Needle.risk_away
