import Physical
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

namespace ChoiceBarrier
set_option linter.unusedSectionVars false
variable {V E A : Type} [Fintype V] [Nonempty V] [Fintype E] [Nonempty E] [Fintype A]

theorem cut_maximum (g : Endpoints V E) : ∃ c : V → Bool, ∀ d, cut g d ≤ cut g c := by
  classical
  obtain ⟨c,_,h⟩ := Finset.exists_max_image (Finset.univ : Finset (V → Bool)) (cut g)
    Finset.univ_nonempty
  exact ⟨c,fun d => h d (Finset.mem_univ d)⟩

def mix (p : A → ℚ) (f : A → ℚ) := ∑ a, p a * f a

theorem mix_mono (p : A → ℚ) (hp : ∀ a, 0 ≤ p a) {f h : A → ℚ}
    (bound : ∀ a, f a ≤ h a) : mix p f ≤ mix p h :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (bound a) (hp a)

theorem mix_const (p : A → ℚ) (hs : ∑ a, p a = 1) (c : ℚ) : mix p (fun _ => c) = c := by
  simp only [mix,← Finset.sum_mul,hs,one_mul]

theorem mix_exchange (g : Endpoints V E) (P : A → Plan V E) (p : A → ℚ)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (k : ℚ)
    (cap : ∀ c : V → Bool, cut g c ≤ k) :
    tariff*(1-k) ≤ mix p (fun a => excessU g (P a)) + mix p (fun a => excessV g (P a))/16 := by
  have h := mix_mono p hp (fun a => physical_exchange g (P a) k cap)
  rw [mix_const p hs] at h
  simpa only [mix,mul_add,Finset.sum_add_distrib,div_eq_mul_inv,←mul_assoc,Finset.sum_mul] using h

theorem exact_cut (g : Endpoints V E) (e : ℚ) :
    (∃ P : Plan V E, excessV g P ≤ 0 ∧ excessU g P ≤ e) ↔
      ∃ c : V → Bool, tariff*(1-cut g c) ≤ e := by
  constructor
  · rintro ⟨P,hv,hu⟩
    obtain ⟨c,hm⟩ := cut_maximum g
    have hl := physical_exchange g P (cut g c) hm
    exact ⟨c,by linarith only [hl,hv,hu]⟩
  rintro ⟨c,h⟩
  obtain ⟨hu,hv⟩ := physical_attained g c
  exact ⟨compiler g c,hv.le,hu.trans_le h⟩

def gate : ℚ := tariff * (117/1024)
def margin : ℚ := tariff / 512

theorem margin_pos : 0 < margin ∧ margin < gate := by norm_num [gate,margin,tariff]

theorem yes_gate (g : Endpoints V E) (c : V → Bool) (h : 1023/1152 ≤ cut g c) :
    excessU g (compiler g c) ≤ gate-margin ∧ excessV g (compiler g c) ≤ gate-margin := by
  obtain ⟨hu,hv⟩ := physical_attained g c
  rw [hu,hv]
  unfold gate margin tariff
  constructor <;> linarith only [h]

theorem no_gate (g : Endpoints V E) (P : A → Plan V E) (p : A → ℚ)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (cap : ∀ c : V → Bool, cut g c ≤ 1009/1152) :
    gate+margin < mix p (fun a => excessU g (P a)) ∨
    gate+margin < mix p (fun a => excessV g (P a)) := by
  have h := mix_exchange g P p hp hs (1009/1152) cap
  by_contra! hn
  unfold gate margin tariff at *
  linarith only [h,hn.1,hn.2]

theorem full_support_categorical {n : ℕ} (hn : 0 < n) (agree : Bool) :
    (1/4:ℚ)/(n:ℚ) ≤ (3/4)*one (agree=true)+(1/4)/(n:ℚ) ∧ 0 < (1/4:ℚ)/(n:ℚ) := by
  constructor
  · linarith only [one_nonneg (agree=true)]
  exact div_pos (by norm_num) (by exact_mod_cast hn)

def triangle (a b c : Bool) : ℚ :=
  one (a≠b) + one (b≠c) + one (a≠c)

def hinge (a b c f y : Bool) : ℚ := triangle a b y + triangle (!y) c f

def clause (a b c f : Bool) : Prop := a≠f ∨ b≠f ∨ c≠f

instance (a b c f : Bool) : Decidable (clause a b c f) := by unfold clause; infer_instance

theorem triangle_gate (a b c : Bool) :
    triangle a b c = 2 * one (a≠b ∨ b≠c) := by
  cases a <;> cases b <;> cases c <;> norm_num [triangle,one]

theorem hinge_bound (a b c f y : Bool) :
    hinge a b c f y ≤ 2+2*one (clause a b c f) := by
  cases a <;> cases b <;> cases c <;> cases f <;> cases y <;> norm_num [hinge,triangle,clause,one]

theorem hinge_attained (a b c f : Bool) :
    ∃ y : Bool, hinge a b c f y = 2+2*one (clause a b c f) := by
  refine ⟨if a=b then !a else c, ?_⟩
  cases a <;> cases b <;> cases c <;> cases f <;> norm_num [hinge,triangle,clause,one]

def parityClauses (a b c : Bool) : ℚ :=
  one (a || b || !c) + one (a || !b || c) +
  one (!a || b || c) + one (!a || !b || !c)

theorem parity_gadget (a b c : Bool) :
    parityClauses a b c = 3 + one (((a ^^ b) ^^ c) = false) := by
  cases a <;> cases b <;> cases c <;> norm_num [parityClauses,one]

end ChoiceBarrier
