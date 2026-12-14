import Binary

noncomputable section
namespace Near
open QueryFrontier Finset Real

variable {H X : Type} [Fintype X]

theorem one_label_point (A : Finset H) (f : H → ℝ) {s p M N : ℝ}
    (h : (∑ h ∈ A, f h) = s)
    (hs : 0 < s) (_hp : 0 < p) (hm : 0 < M) (hn : 0 < N) :
    (∑ h ∈ A, massTerm (f h) (1/N)) - massTerm s p =
    (∑ h ∈ A, massTerm (f h) (s/M)) + s*(log p-log (M/N)) := by
  simp only [massTerm,log_div one_ne_zero hn.ne',log_one,log_div hs.ne' hm.ne',
    log_div hm.ne' hn.ne',mul_sub, sum_sub_distrib, ← sum_mul,h]
  ring

theorem one_label (A : Finset H) (f : X → H → ℝ) (w s : X → ℝ)
    {p M N : ℝ} (h : ∀ x, ∑ h ∈ A, f x h = s x)
    (hs : ∀ x, 0 < s x) (hp : 0 < p) (hm : 0 < M) (hn : 0 < N)
    (havg : ∑ x, w x*s x = p) :
    ∑ x, w x*((∑ h ∈ A, massTerm (f x h) (1/N)) - massTerm (s x) p) =
    massTerm p (M/N) + ∑ x, w x*(∑ h ∈ A, massTerm (f x h) (s x/M)) := by
  simp only [fun x => one_label_point A (f x) (h x) (hs x) hp hm hn, mul_add,
    sum_add_distrib,←mul_assoc, ← sum_mul,havg]
  rw [add_comm]
  rfl

theorem one_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    massTerm x ((x+y)/2)+massTerm y ((x+y)/2) = weight x y := by
  simp only [massTerm, log_div (add_pos hx hy).ne' (by norm_num : (2:ℝ) ≠ 0),
    pair_entropy hx hy]
  ring

theorem discard_inside {A : Finset H} {s t : ℝ} {f : H → ℝ} (hp : ∀ i, 0 ≤ f i)
    (he : ∑ h ∈ A, f h = s) (hq : 0 < t) (hs : s = A.card*t) :
    0 ≤ ∑ h ∈ A, massTerm (f h) t := by
  have e := sum_le_sum (s := A) (fun i _ => mass_ge (hp i) hq.le (fun _ => hq))
  simpa only [sum_sub_distrib,he,hs,sum_const,nsmul_eq_mul,sub_self] using e

theorem coarsening {A : Finset H} {p q : H → ℝ} {s t : ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (he : ∑ h ∈ A, p h = s) (hk : ∑ h ∈ A, q h = t) (hs : 0 < s) (ht : 0 < t) :
    massTerm s t ≤ ∑ h ∈ A, massTerm (p h) (q h) := by
  have h : 0 ≤ ∑ h ∈ A, massTerm (p h) (s/t*q h) := by
    have e := sum_le_sum (s := A) (fun i _ =>
      mass_ge (hp i).le (mul_pos (div_pos hs ht) (hq i)).le
       (fun _ => mul_pos (div_pos hs ht) (hq i)))
    simpa only [sum_sub_distrib,he,←mul_sum,hk,div_mul_cancel₀ _ ht.ne',sub_self] using e
  simp only [massTerm,fun i => log_mul (div_pos hs ht).ne' (hq i).ne',log_div hs.ne' ht.ne',
    mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,←sum_mul,he] at *
  linarith only [h]

theorem hidden_pair {A : Finset H} {x y : H} {f : H → ℝ} {s t : ℝ}
    (hf : ∀ i, 0 < f i) (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
    (he : ∑ h ∈ A, f h = s) (hq : 0 < t) (hs : s = A.card*t) :
    weight (f x) (f y) ≤ ∑ h ∈ A, massTerm (f h) t := by
  classical
  have hadd : ({x,y} : Finset H) ⊆ A := by
    intro z hz
    rcases mem_insert.mp hz with h|h
    · exact h.symm ▸ hx
    · exact (mem_singleton.mp h).symm ▸ hy
  have hsum := sum_sdiff hadd (f := fun i => f i - t)
  have hcomp := sum_le_sum (s := A \ {x,y}) (fun i _ =>
    mass_ge (hf i).le hq.le (fun _ => hq))
  have e := mass_ge (add_pos (hf x) (hf y)).le (by positivity : 0 ≤ 2*t)
    (fun _ => by positivity)
  have hp : massTerm (f x) t + massTerm (f y) t =
      weight (f x) (f y) + massTerm (f x+f y) (2*t) := by
    rw [pair_entropy (hf x) (hf y)]
    simp only [massTerm,log_mul (by norm_num : (2:ℝ) ≠ 0) hq.ne']
    ring
  have hh := sum_sdiff hadd (f := fun i => massTerm (f i) t)
  simp only [sum_insert (by simp [hne] : x ∉ ({y}:Finset H)),sum_singleton,
    sum_sub_distrib,he,hs,sum_const,nsmul_eq_mul,card_singleton,Nat.cast_one,one_mul] at hsum hh hcomp
  linarith only [hp,e,hcomp,hsum,hh]

end Near

