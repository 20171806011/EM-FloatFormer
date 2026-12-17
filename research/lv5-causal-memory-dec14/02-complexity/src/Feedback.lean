import Rounded
import Mathlib.Data.Fintype.Prod

/-! Duplicating both orientations forces the edge-identifying second
receipt to precede the side choice. Selecting the side from the first
label (even with D) gives at most chance on the faithful excursion. -/
namespace ChoiceBarrier
set_option linter.unusedSectionVars false
variable {V E A B : Type} [Fintype V] [Nonempty V] [Fintype E] [Nonempty E] [Fintype A] [Fintype B]

theorem mean_prod (f : A × B → ℚ) :
    mean f = mean (fun a => mean (fun b => f (a,b))) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    div_eq_mul_inv,←Finset.sum_mul]
  rw [mul_inv_rev]
  ring

def paired (g : Endpoints V E) : Endpoints V (E × Bool) :=
  fun e s => g e.1 (s ^^ e.2)

theorem paired_cut (g : Endpoints V E) (c : V → Bool) :
    cut (paired g) c = cut g c := by
  have h (e : E) (b : Bool) : edgeCut (paired g) c (e,b) = edgeCut g c e := by
    cases b
    · rfl
    simp [edgeCut,paired,ne_comm]
  simp only [cut,mean_prod,h,mean_const]

theorem paired_coin (g : Bool → V) (b : V → Bool → Bool) :
    mean (fun t => mean (fun s => mean (fun d => one (b (g (s ^^ t)) d = s)))) = 1/2 := by
  simp only [mean_bool,Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true]
  cases b (g false) false <;> cases b (g false) true <;>
    cases b (g true) false <;> cases b (g true) true <;> norm_num [one]

def preselected (P : Plan V (E × Bool)) :=
  ∀ l j k d, (P.second l j d).1 = (P.second l k d).1

theorem fresh_edge_required (g : Endpoints V E) (P : Plan V (E×Bool)) (h : preselected P) :
    tariff ≤ excessU (paired g) P := by
  obtain ⟨j⟩ := ‹Nonempty E›
  have ht :
      mean (fun (e : E×Bool) => mean (fun z => mean (fun s => hitBoth P e s z (paired g e s)))) ≤
        (7/8:ℚ)/2 := by
    calc
      _ ≤ mean (fun (e : E×Bool) => mean (fun z => mean (fun s =>
          (7/8)*hitSide P e s z (paired g e s)))) := by
        apply mean_mono
        intro e
        apply mean_mono
        intro z
        apply mean_mono
        intro s
        exact mul_le_mul_of_nonneg_right (route_bounds (P.first (paired g e s) z).1 z).2
          (side_bounds P e s z (paired g e s)).1
      _ = _ := by
        rw [mean_prod]
        simp only [mean_mul]
        have hp (e : E) (z : Bool) :
            mean (fun t => mean (fun s => hitSide P (e,t) s z (paired g (e,t) s))) = 1/2 := by
          have hh (t s d : Bool) : (P.second (P.first (g e (s ^^ t)) z) (e,t) d).1 =
              (P.second (P.first (g e (s ^^ t)) z) (j,false) d).1 := h _ _ _ _
          simp only [hitSide,paired,hh]
          exact paired_coin (g e) (fun x d => (P.second (P.first x z) (j,false) d).1)
        have he (e : E) :
            mean (fun t => mean (fun z => mean (fun s => hitSide P (e,t) s z (paired g (e,t) s)))) =
            1/2 := by rw [mean_swap]; simp only [hp,mean_const]
        simp only [he,mean_const]
        ring
  have hf :
      mean (fun (e : E×Bool) => mean (fun z => mean (fun x => mean (fun s => hitBoth P e s z x)))) ≤
        (7/8:ℚ)/2 := by
    simp only [fallback_part]
    calc
      _ ≤ mean (fun _ : E×Bool => mean (fun _ : Bool => mean (fun _ : V => (7/8:ℚ)/2))) := by
        apply mean_mono
        intro e
        apply mean_mono
        intro z
        apply mean_mono
        intro x
        linarith only [(route_bounds (P.first x z).1 z).2]
      _ = _ := by simp only [mean_const]
  have hh : Exposure (paired g) (hitBoth P) ≤ (7/8:ℚ)/2 := by
    unfold Exposure
    linarith only [hf,ht]
  have hu := exposure_mono (paired g) (scoreU_bound P)
  rw [exposure_add,exposure_const,exposure_mul] at hu
  unfold excessU tariff
  linarith only [hu,hh]

end ChoiceBarrier
