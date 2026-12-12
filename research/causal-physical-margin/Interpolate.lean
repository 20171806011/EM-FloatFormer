import Flash
import Blend
import Tight
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Book J} {x : J → K} {b P R n : ℕ} {H : Finset J}

omit [DecidableEq J] in
theorem paid_path (pre : 0<P) (post : 0<R) (start : gap 0 x ≤ ((b*P : ℕ) : K))
    (finish : softFits S x ((b*R : ℕ) : K)) :
    ∃ q : Trace S → ℕ → J → K, SoftEnd (flash S P) b (P+R) q := by
  let q := fun u : Trace S => fun t : ℕ =>
    if t≤P then blend 0 x P t else blend x (target u.val) R (t-P)
  have first (u : Trace S) (t : ℕ) (h : t≤P) :
      q u t=blend 0 x P t := by simp [q,h]
  have last (u : Trace S) (t : ℕ) (h : P≤t) :
      q u t=blend x (target u.val) R (t-P) := by
    by_cases e : t=P
    · subst t
      rw [first _ _ (le_refl _),blend_end _ _ pre,Nat.sub_self,blend_begin _ _ post]
    simp [q,show ¬t≤P by omega]
  have empty : box (0 : J → K) := fun _ => by simp
  refine ⟨q,?_⟩
  constructor
  · intro t u v same
    by_cases early : t≤P
    · rw [first u t early,first v t early]
    rw [after_flash (by omega) same]
  · intro u
    rw [first _ _ (Nat.zero_le _),blend_begin _ _ pre]
  · intro u t time
    by_cases early : t≤P
    · rw [first u t early]
      exact blend_box pre empty finish.1 early
    rw [last u t (by omega)]
    exact blend_box post finish.1 (target_box _) (by omega)
  · intro u t time
    by_cases early : t<P
    · rw [first _ _ early.le,first _ _ early]
      exact blend_cost pre start _
    rw [last u t (by omega),last u (t+1) (by omega),show t+1-P=t-P+1 by omega]
    apply blend_cost post
    rw [target_gap finish.1]
    exact finish.2 _ u.property
  · intro u
    rw [last _ _ (by omega),Nat.add_sub_cancel_left,blend_end _ _ post]
    rfl

theorem prepaid (sizes : Scales H n) : gap 0 (tilt (K:=K) H)+1=((3*n : ℕ) : K) := by
  have light : (∑ j ∈ univ \ H, |(0 : K) - tilt H j|) =
      ((univ \ H).card : K) * (1/2) := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_congr rfl
    intro j m
    norm_num [tilt,(mem_sdiff.mp m).2]
  have heavy : (∑ j ∈ H, |(0 : K) - tilt H j|) = H.card := by
    calc
      _ = ∑ _j ∈ H, (1 : K) := by
        apply sum_congr rfl
        intro j m
        simp [tilt,m]
      _ = _ := by simp
  have a := congrArg (fun k : ℕ => (k : K)) sizes.heavy
  have c := congrArg (fun k : ℕ => (k : K)) sizes.light
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at a c
  rw [gap,←sum_sdiff (subset_univ H)]
  simp only [Pi.zero_apply,light,heavy,Nat.cast_mul,Nat.cast_ofNat]
  linarith

#print axioms paid_path
#print axioms prepaid
end Reveal
