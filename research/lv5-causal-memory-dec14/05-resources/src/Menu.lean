import Late
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

/- A schedule assigns one nonzero linear form (a color) to each slot.
   A pilot indexes an edge; it can select one of finitely many schedules. -/
noncomputable section
namespace PilotPalette

open Finset

variable {E V C I : Type} [Fintype E] [DecidableEq C] [Fintype I]

def mono {D : Type} [DecidableEq D] (u v : E → V) (w : E → ℝ)
    (paint : V → D) := ∑ e, if paint (u e) = paint (v e) then w e else 0

def hit (u v : E → V) (w : E → ℝ) (menu : I → V → C) (pick : E → I) :=
  ∑ e, if menu (pick e) (u e) = menu (pick e) (v e) then w e else 0

def fused (menu : I → V → C) : V → I → C := fun v i => menu i v

theorem lower (u v : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (menu : I → V → C) (pick : E → I) :
    mono u v w (fused menu) ≤ hit u v w menu pick := by
  unfold mono hit
  apply sum_le_sum
  intro e _
  by_cases eq : fused menu (u e) = fused menu (v e)
  · have h : menu (pick e) (u e) = menu (pick e) (v e) := congrFun eq (pick e)
    simp [eq,h]
  · rw [ite_eq_right eq]
    split
    · exact hw e
    · exact le_rfl

theorem choice [Nonempty I] (u v : E → V) (w : E → ℝ) (menu : I → V → C) :
    ∃ pick : E → I, hit u v w menu pick = mono u v w (fused menu) := by
  have witness (e : E) : ∃ i, (menu i (u e) = menu i (v e) ↔
      fused menu (u e) = fused menu (v e)) := by
    by_cases he : fused menu (u e) = fused menu (v e)
    · let i := Classical.arbitrary I
      exact ⟨i, fun _ => he, fun _ => congrFun he i⟩
    · have bad : ∃ i, menu i (u e) ≠ menu i (v e) := by
        by_contra! h
        exact he (funext h)
      obtain ⟨i,hi⟩ := bad
      exact ⟨i, iff_of_false hi he⟩
  choose pick hp using witness
  exact ⟨pick,sum_congr rfl fun e _ => if_congr (hp e) rfl rfl⟩

theorem palette_iff [Nonempty I] (u v : E → V) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (limit : ℝ) :
    (∃ menu : I → V → C, ∃ pick, hit u v w menu pick ≤ limit) ↔
      ∃ paint : V → I → C, mono u v w paint ≤ limit := by
  constructor
  · rintro ⟨menu,pick,hm⟩
    exact ⟨fused menu, le_trans (lower u v w hw menu pick) hm⟩
  · rintro ⟨paint,hc⟩
    let menu : I → V → C := fun i x => paint x i
    obtain ⟨pick,hp⟩ := choice u v w menu
    exact ⟨menu,pick,hp.le.trans hc⟩

theorem sharp_zero [Nonempty I] (u v : E → V) (w : E → ℝ)
    (hw : ∀ e, 0 < w e) :
    (∃ menu : I → V → C, ∃ pick, hit u v w menu pick ≤ 0) ↔
      ∃ paint : V → I → C, ∀ e, paint (u e) ≠ paint (v e) := by
  rw [palette_iff u v w (fun e => (hw e).le)]
  constructor
  · rintro ⟨paint,hc⟩
    refine ⟨paint, ?_⟩
    intro e he
    have h : w e ≤ mono u v w paint := by
      unfold mono
      have hs := single_le_sum (f := fun j => if paint (u j) = paint (v j) then w j else 0)
        (fun j _ => by split; exact (hw j).le; exact le_rfl) (mem_univ e)
      rw [ite_eq_left he] at hs
      exact hs
    exact (not_le.mpr (hw e)) (h.trans hc)
  · rintro ⟨paint,hc⟩
    exact ⟨paint, by simp [mono,hc]⟩

omit [Fintype I] in
theorem pair_capacity (u v : E → V) (w : E → ℝ) (hw : ∑ e, w e = 1)
    (menu : I → V → C) (pick : E → I) (base deficit : ℝ) :
    (∑ e, w e * (if menu (pick e) (u e) = menu (pick e) (v e)
      then base-deficit else base)) = base - deficit * hit u v w menu pick := by
  have h : base = ∑ e, w e * base := by rw [←sum_mul,hw,one_mul]
  unfold hit
  conv_rhs => lhs; rw [h]
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  split <;> ring

omit [DecidableEq C] in
theorem palette_size [Fintype C] [DecidableEq I] : Fintype.card (I → C) =
    (Fintype.card C) ^ (Fintype.card I) := Fintype.card_fun

/- p is the physical flip rate. Conditioned on two noisy copies of the
   same fair bit the rail mismatch probability is delta = 2p(1-p). -/
theorem duplicate_probability (p : ℝ) :
    ((1-p)^2+p^2)/2 = (1-2*p*(1-p))/2 ∧
    ((1-p)*p+p*(1-p))/2 = (2*p*(1-p))/2 := by
  constructor <;> ring

theorem duplicate_deficit (h p : ℝ) :
    2*(1-h)-(1+p-2*h) = 1-p := by ring

theorem pilot_risk (p e : ℝ) :
    ((1-p)*e + p*(1-e)) - p = (1-2*p)*e := by ring

/- The K4 pilot law uses two copies of edges 01,23 and one each of 02,03,12,13. -/
def charge (a b c d : Fin 3) : ℕ :=
  (if a=b then 2 else 0)+(if c=d then 2 else 0)+
  (if a=c then 1 else 0)+(if a=d then 1 else 0)+
  (if b=c then 1 else 0)+(if b=d then 1 else 0)

theorem min_one : ∀ a b c d : Fin 3, 1 ≤ charge a b c d := by decide

theorem one_attained : charge 0 1 0 2 = 1 := by decide

theorem two_schedules : Function.Injective
    (fun i : Fin 4 => ((i.val / 2 : ℕ), i.val % 2)) := by
  intro x y h
  have h1 : x.val / 2 = y.val / 2 := congrArg Prod.fst h
  have h2 : x.val % 2 = y.val % 2 := congrArg Prod.snd h
  exact Fin.ext (by omega)

theorem single_strict :
    (1:ℝ)/256 + 1/256 ≤ 1/64 ∧ (1:ℝ)/64 < (1/8)*(1/4) := by norm_num

end PilotPalette

