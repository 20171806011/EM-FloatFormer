import ExactVolume
import Mathlib.Algebra.BigOperators.Fin

/-! No finite table assumptions: a concrete eight-coin program reaches
the 133-bit upper bound. The same seed is reused at all block boundaries. -/
noncomputable section
namespace Twin
namespace Coins
open _root_.Twin.Ring
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev Seed := Block 7
abbrev Packet := Block 8
def last : Fin 9 := Fin.last 8

def pad (s : Seed) (i : Fin 9) : Bool := if h : i.val < 8 then s ⟨i.val,h⟩ else false
def mask (v : Packet) (s : Seed) : Packet := fun i => v i ^^ pad s i
def relative (v : Packet) (i : Fin 9) : Seed :=
  fun j => v (Equiv.swap last i j.castSucc) ^^ v i
def majority (v : Packet) := decide ((5:ℝ) ≤ dist v (fun _ => false))
def majorityCode : Code 9 Seed Bool where
  enc s v := majority (mask v s)
  dec s a i := a ^^ pad s i

theorem pivot (v : Packet) (s : Seed) : mask v s last = v last := by
  simp [mask,pad,last]

theorem rel_inj (v : Packet) (i : Fin 9) :
    Function.Injective (fun s => relative (mask v s) i) := by
  intro s t h
  have eq (z : Fin 9) :
      (mask v s z ^^ mask v s i) = (mask v t z ^^ mask v t i) := by
    obtain ⟨k,rfl⟩ := (Equiv.swap last i).surjective z
    refine Fin.lastCases ?_ (fun j => ?_) k
    · change (mask v s (Equiv.swap last i last) ^^ mask v s i) =
        (mask v t (Equiv.swap last i last) ^^ mask v t i)
      simp
    exact congrFun h j
  have eqi : mask v s i = mask v t i := by
    have hh := eq last
    rw [pivot,pivot] at hh
    exact Bool.xor_right_inj.mp hh
  funext j
  have ht := eq j.castSucc
  rw [eqi,Bool.xor_left_inj] at ht
  simpa [mask,pad,j.isLt] using ht

theorem rel_count (v : Packet) (i : Fin 9) :
    dist (relative v i) (fun _ => false) = ∑ j, miss (v j) (v i) := by
  rw [←Equiv.sum_comp (Equiv.swap last i) (fun j => miss (v j) (v i)),
     Fin.sum_univ_castSucc]
  have hh : Equiv.swap last i (Fin.last 8) = i := Equiv.swap_apply_left _ _
  rw [hh,show miss (v i) (v i) = 0 by simp [miss],add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [relative]
  cases v (Equiv.swap last i j.castSucc) <;> cases v i <;> rfl

theorem packet_integer (v : Packet) :
    ∃ k : ℕ, dist v (fun _ => false) = k := by
  refine ⟨(picks 8 v).card,?_⟩
  simp only [picks,Equiv.coe_fn_mk,Finset.card_filter,Nat.cast_sum,dist]
  apply Finset.sum_congr rfl
  intro j _
  cases v j <;> norm_num [miss]

theorem bad_bit (v : Packet) (i : Fin 9) :
    miss (v i) (majority v) =
      if 5 ≤ dist (relative v i) (fun _ => false) then 1 else 0 := by
  rw [rel_count]
  have total :
      (∑ j, miss (v j) true) + dist v (fun _ => false) = 9 := by
    rw [dist,← Finset.sum_add_distrib]
    have aux (b : Bool) : miss b true + miss b false = 1 := by cases b <;> norm_num [miss]
    simp [aux]
  obtain ⟨k,hk⟩ := packet_integer v
  unfold majority
  rw [hk]
  cases h : v i
  · change miss false (decide ((5:ℝ) ≤ k)) =
      if 5 ≤ dist v (fun _ => false) then 1 else 0
    rw [hk]
    by_cases h₀ : (5:ℝ) ≤ k <;> simp [miss,h₀]
  by_cases h₁ : 5 ≤ k
  · have ha : (5:ℝ) ≤ k := by exact_mod_cast h₁
    have hb : ¬(5:ℝ) ≤ ∑ j, miss (v j) true := by linarith only [total,ha,hk]
    rw [ite_eq_right hb]
    simp [miss,ha]
  have ha : (k:ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
  have hb : (5:ℝ) ≤ ∑ j, miss (v j) true := by linarith only [total,ha,hk]
  have hc : ¬(5:ℝ) ≤ k := by linarith only [ha]
  rw [ite_eq_left hb]
  simp [miss,hc]

theorem nine_count : (∑ w : Seed, if 5 ≤ dist w (fun _ => false) then (1:ℝ) else 0)
    = 93 := by
  rw [shells (n:=7) (fun _ => false) (fun d => if 5 ≤ d then 1 else 0)]
  norm_num [weight,Finset.sum_range_succ,Nat.choose]

theorem exact_majority (v : Packet) (i : Fin 9) :
    (∑ s : Seed, uniform s * miss (v i) (majorityCode.dec s (majorityCode.enc s v) i))
      = 93/256 := by
  have h : (∑ s : Seed, miss (v i) (majorityCode.dec s (majorityCode.enc s v) i)) = 93 := by
    apply Eq.trans _ nine_count
    apply Fintype.sum_bijective (fun s => relative (mask v s) i) (rel_inj v i).bijective_of_finite
    intro s
    rw [←bad_bit]
    have aux (a b c : Bool) : miss a (b ^^ c) = miss (a ^^ c) b := by
      cases a <;> cases b <;> cases c <;> rfl
    exact aux (v i) (majority (mask v s)) (pad s i)
  simp only [uniform,← Finset.mul_sum,h]
  norm_num [Seed,Block]

theorem private_133 {q : ℝ} (hq : 0 ≤ q) (hn : (2*q)^1000 = 2) :
    Fintype.card (State 9 112 Seed Bool) ≤ 2^133 ∧
    ∀ (w : Word) (ask : Bool),
      (∑ s, uniform s * excess (signal false 999 q w)
       ((device majorityCode (by decide) (by decide : 999 < 112*9) s).row w) ask)
    < 9/2048 := by
  constructor
  · rw [budget]
    norm_num [Seed,Block]
  intro w ask
  exact (online majorityCode (by decide) (by decide : 999 < 112*9) (by decide)
    hq (by norm_num : (0:ℝ) ≤ 93/256) uniform
    (fun v i => (exact_majority v i).le) w ask).trans_lt (majority_gate (by decide) q hn)

end Coins
end Twin
