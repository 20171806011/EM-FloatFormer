import Trio
import Leak

/-! Three labels suffice to randomize one route fairly and encode the
other route in the online queue. The two-label case cannot beat chance
on both signs. Public mixtures do not reduce the late alphabet below four. -/
noncomputable section
namespace Twin
namespace Coins
open _root_.Twin.Ring
variable {b t n : ℕ} {S J K L : Type} {x q p : ℝ}

def device3 (C : Code b S J) (hb : 0 < b) (ht : n < t*b) (s : S) (toss : Bool) :
    Machine Unit (State b t S J) (Option Bool) Pair where
  init := snapshot C hb s []
  step := push C hb
  send g z := if z then some (readBack C hb ht g) else none
  act k := (k.isSome,k.getD toss)
  save k y := (k.isSome,y)
  read l z := bit z l.1 l.2

theorem compiled3 (C : Code b S J) (hb : 0 < b) (ht : n < t*b)
    (s : S) (toss : Bool) (w : Word) :
    (device3 C hb ht s toss).run w = snapshot C hb s w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Machine.run,ih]
    exact snap_next _ _ _ _ _

theorem row3 (C : Code b S J) (hb : 0 < b) (ht : n < t*b)
    (s : S) (toss : Bool) (w : Word) :
    (device3 C hb ht s toss).row w =
      completeRow (fun z => if z then selected C hb ht s w else toss) := by
  rw [Machine.row,compiled3]
  have he : ∀ z : Bool, (if z then some (selected C hb ht s w) else none).isSome = z := by
    intro z; cases z <;> rfl
  have hd : ∀ z : Bool, (if z then some (selected C hb ht s w) else none).getD toss =
      (if z then selected C hb ht s w else toss) := by intro z; cases z <;> rfl
  unfold selected at hd he ⊢
  simp only [device3,he,hd,completeRow]

def fair (d : ℝ) (R : Bool → Row) (ask : Bool) :=
  (excess d (R false) ask + excess d (R true) ask)/2

theorem fair_formula (a b : Bool) (hx : 0 ≤ x) :
    fair (sgn a*x) (fun toss => completeRow (fun z => if z then b else toss)) true =
      scale*x/4 + excess (sgn a*x) (completeRow (fun _ => b)) true/2 := by
  unfold fair
  rw [(exact_formula (complete_correct _) _).2,(exact_formula (complete_correct _) _).2,
    (attained a b hx).2]
  simp only [completeRow,Bool.false_eq_true,ite_false,ite_true,fee_miss a _ hx]
  cases a <;> cases b <;> norm_num [scale,miss] <;> ring

theorem online3 [Fintype S] (C : Code b S J) (hb : 0 < b) (ht : n < t*b)
    (hn : b ≤ n+1) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (mass : S → ℝ) (total : ∑ s, mass s = 1)
    (hC : ∀ (v : Digits b) i, ∑ s, mass s * miss (v i) (C.dec s (C.enc s v) i) ≤ p)
    (w : Word) (ask : Bool) :
    (∑ s, mass s * fair (signal false n q w)
      (fun toss => (device3 C hb ht s toss).row w) ask) ≤ scale*q*(1/4+p/2) := by
  simp only [row3]
  cases ask
  · simp only [fair,(exact_formula (complete_correct _) _).1,add_zero,zero_div,
      mul_zero,Finset.sum_const_zero]
    exact mul_nonneg (mul_nonneg scale_pos.le hq) (by linarith only [hp])
  obtain ⟨x,hx,hu,hd⟩ := signed_cell w hq n
  have h := online C hb ht hn hq hp mass hC w true
  simp only [row_compiled,hd] at h
  simp only [hd,fair_formula _ _ hx]
  simp only [div_eq_mul_inv,mul_add,←mul_assoc,Finset.sum_add_distrib,←Finset.sum_mul,
    total,one_mul]
  linarith only [h,mul_le_mul_of_nonneg_left hu scale_pos.le]

theorem same_modes (Y Z : Row) (h : ∀ z, Y.cmd z = Z.cmd z) (hx : 0 ≤ x) (hu : x ≤ 1) :
    scale*x ≤ excess (sgn true*x) Y true + excess (sgn false*x) Z true := by
  have h₀ := mode_lower true Y hx hu
  have h₁ := mode_lower false Z hx hu
  simp only [h] at h₀
  change scale*x*frac Z true ≤ _ at h₀
  change scale*x*frac Z false ≤ _ at h₁
  have hc : scale*x*(frac Z true + frac Z false) = scale*x := by rw [frac_sum,mul_one]
  linarith only [h₀,h₁,hc]

theorem no_gain_two [Fintype K] (hk : Fintype.card K ≤ 2)
    (Y Z : Row) (act : K → Cmd) (f g : Bool → K)
    (hf : ∀ z, Y.cmd z = act (f z)) (hg : ∀ z, Z.cmd z = act (g z))
    (hx : 0 ≤ x) (hu : x ≤ 1) :
    scale*x ≤ excess (sgn true*x) Y true + excess (sgn false*x) Z true := by
  have h₀ := signed_mild true hx hu
  have h₁ := signed_mild false hx hu
  by_cases ry : ∀ z, (Y.cmd z).1 = z
  · by_cases rz : ∀ z, (Z.cmd z).1 = z
    · have inj : Function.Injective f := by
        intro i j h
        rw [←ry i,←ry j,hf,hf,h]
      have card := Fintype.card_le_of_injective f inj
      have surj := inj.surjective_of_finite
        (Fintype.equivOfCardEq (show Fintype.card Bool = Fintype.card K by
          simp only [Fintype.card_bool] at card ⊢; omega))
      apply same_modes _ _ _ hx hu
      intro z
      obtain ⟨i,hi⟩ := surj (g z)
      have eq : Y.cmd i = Z.cmd z := by rw [hf,hg,hi]
      have hie : i = z := by rw [←ry i,←rz z,eq]
      exact hie ▸ eq
    push Not at rz
    obtain ⟨z,hz⟩ := rz
    unfold scale
    linarith only [oracle_lower h₀ Y true,split_gap h₁ Z z,gap_wrong h₁ hz,hu]
  push Not at ry
  obtain ⟨z,hz⟩ := ry
  unfold scale
  linarith only [oracle_lower h₁ Z true,split_gap h₀ Y z,gap_wrong h₀ hz,hu]

theorem late_loss [Fintype L] (hL : Fintype.card L < 4)
    (R : Row) (F : Bool → Bool → L) (G : L → Bool → Bool)
    (h : ∀ z y a, R.out z y a = G (F z y) a) (hd : mild x) :
    1/16 ≤ excess x R true + excess x R false := by
  by_contra! hn
  have hg := normalized hd hn (R:=R) (by
    intro ask
    cases ask <;> linarith only [oracle_lower hd R true,oracle_lower hd R false])
  let j := fun p : Pair => F p.1 p.2
  have inj : Function.Injective j := by
    intro u v e
    change F u.1 u.2 = F v.1 v.2 at e
    have eq (a : Bool) : bit a u.1 u.2 = bit a v.1 v.2 := by
      rw [←hg.2,←hg.2,h,h,e]
    exact Prod.ext (eq false) (eq true)
  have hh := Fintype.card_le_of_injective j inj
  simp [Pair] at hh
  omega

end Coins
end Twin
