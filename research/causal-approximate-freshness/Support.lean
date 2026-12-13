import Stop
noncomputable section
namespace Transcript

theorem avg_square {x y t v : ℝ} (p : 0 ≤ t) (a : x^2*t ≤ v) (b : y^2*t ≤ v) :
    ((x+y)/2)^2*t ≤ v := by
  linarith only [a,b,mul_nonneg (sq_nonneg (x-y)) p]

theorem two_fiber {x y t a b l r : ℝ} (p : 0 ≤ t) (i : 0 ≤ a) (j : 0 ≤ b)
    (g : 0 ≤ l) (h : 0 ≤ r) (u : x^2*t ≤ a*l) (v : y^2*t ≤ b*r) :
    (x+y)^2*t ≤ (a+b)*(l+r) := by
  have z := mul_le_mul u v (by positivity) (by positivity)
  have c : (2*x*y*t)^2 ≤ (a*r+b*l)^2 := by
    linarith only [sq_nonneg (a*r-b*l),z]
  have d : 2*x*y*t ≤ a*r+b*l := by
    by_contra! k
    have n := mul_pos (sub_pos.mpr k) (show 0 < 2*x*y*t+(a*r+b*l) by
      have w : 0 ≤ a*r+b*l := by positivity
      linarith)
    linarith only [c,n]
  linarith only [d,u,v]

variable {Ω : Type} {n : ℕ} (w : Ω → ℝ) (s : Finset Ω)

-- Keep only full paths whose every conditional bias is small.
def light (w : Ω → ℝ) (u : ℝ) : {n : ℕ} → Finset Ω → Plan Ω n → ℝ
  | 0,t,.done => mass w t
  | _+1,t,.act f k =>
    if |bias w t (f false)| ≤ u*mass w t then
      mix fun a z => light w u (cut t (f false) a) (k false a z)
    else 0

theorem count_split (f : Ω → Bool) :
    ((cut s f true).card:ℝ)+(cut s f false).card=s.card := by
  simpa [mass] using (split_mass (fun _ => 1) s f)

theorem low_bias_square (f : Ω → Bool) (u : ℝ) (e : |bias w s f| ≤ u*mass w s) :
    2*((mass w (cut s f true))^2+(mass w (cut s f false))^2) ≤
      (1+u^2)*(mass w s)^2 := by
  have t := mul_self_le_mul_self (abs_nonneg _) e
  rw [← sq, sq_abs] at t
  unfold bias at t
  have j := congrArg (fun x : ℝ => x^2) (split_mass w s f)
  change (mass w (cut s f true)+mass w (cut s f false))^2=(mass w s)^2 at j
  linarith only [t,j]

theorem light_cost (u : ℝ) (P : Plan Ω n) :
    u*(mass w s-light w u s P) ≤ charge w s P := by
  induction P generalizing s with
  | done => simp [light,charge]
  | act f k ih =>
    rw [light,charge]
    split
    · apply le_max_of_le_right
      have h (a z : Bool) := ih false a z (cut s (f false) a)
      have t := congrArg (fun x : ℝ => u*x) (split_mass w s (f false))
      change u*(mass w (cut s (f false) true)+mass w (cut s (f false) false))=u*mass w s at t
      unfold mix
      linarith only [h true true,h true false,h false true,h false false,t]
    · next b =>
      apply le_max_of_le_left
      rw [sub_zero]
      exact le_of_not_ge b

theorem light_collision (u : ℝ) (P : Plan Ω n) :
    (light w u s P)^2 * 2^n ≤ s.card * (mass w s)^2 * (1+u^2)^n := by
  induction P generalizing s with
  | done =>
    simp only [light,pow_zero,mul_one]
    by_cases h : s.card=0
    · rw [Finset.card_eq_zero.mp h]
      simp [mass]
    have t : (1:ℝ) ≤ s.card := by exact_mod_cast (show 1 ≤ s.card by omega)
    simpa using mul_le_mul_of_nonneg_right t (sq_nonneg (mass w s))
  | @act m f k ih =>
    rw [light]
    split
    · next b =>
      let G (a z : Bool) := light w u (cut s (f false) a) (k false a z)
      let M (a : Bool) := mass w (cut s (f false) a)
      let N (a : Bool) : ℝ := (cut s (f false) a).card
      let L : ℝ := (1+u^2)^m
      have t (a : Bool) : ((G a true+G a false)/2)^2*2^m ≤ N a*(M a^2*L) := by
        rw [← mul_assoc]
        exact avg_square (by positivity) (ih false a true _) (ih false a false _)
      have h := two_fiber (by positivity) (by unfold N;positivity) (by unfold N;positivity)
        (by unfold L;positivity) (by unfold L;positivity) (t true) (t false)
      have j : N true+N false=s.card := count_split s (f false)
      rw [j] at h
      have k0 : 2*(M true^2+M false^2) ≤ (1+u^2)*mass w s^2 :=
        low_bias_square w s _ u b
      have p := mul_le_mul_of_nonneg_left k0
        (show 0 ≤ (s.card:ℝ)*L by unfold L;positivity)
      change (mix G)^2*2^(m+1) ≤ _
      rw [pow_succ (2:ℝ) m,pow_succ (1+u^2) m]
      unfold mix
      unfold L at h p
      linarith only [h,p]
    · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul]
      positivity

theorem clipped_bound {D u : ℝ} (P : Plan Ω n) (b : good w s P D)
    (p : 0 < mass w s) (j : 4*D ≤ u) :
    (u-4*D)^2*2^n ≤ s.card*u^2*(1+u^2)^n := by
  have h : (u-4*D)*mass w s ≤ u*(light w u s P) := by
    linarith only [light_cost w s u P,stop_lower w s P b]
  have a := mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self (mul_nonneg (sub_nonneg.mpr j) p.le) h)
    (show (0:ℝ) ≤ 2^n by positivity)
  have c := mul_le_mul_of_nonneg_left (light_collision w s u P) (sq_nonneg u)
  apply le_of_mul_le_mul_right _ (show 0 < (mass w s)^2 by positivity)
  linarith only [a,c]

end Transcript
end

#print axioms Transcript.avg_square
#print axioms Transcript.two_fiber
#print axioms Transcript.count_split
#print axioms Transcript.low_bias_square
#print axioms Transcript.light_cost
#print axioms Transcript.light_collision
#print axioms Transcript.clipped_bound
