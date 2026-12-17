import Witness
import Envelope
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Coefficient vectors represent the actual Bayes risk; all bounds hold at every
   noise rate, not just the nominal rational point. -/
noncomputable section
namespace RF4
open Width Cut

def ev (p : ℝ) (u : V) : ℝ :=
  (u.k0*(1-2*p)^3 + u.k1*p*(1-2*p)^2 + u.k2*p^2*(1-2*p) + u.k3*p^3)/8

theorem evPlus (p : ℝ) (u v : V) :
    ev p (plus u v) = ev p u + ev p v := by
  simp only [ev,plus,Nat.cast_add]
  ring

theorem evMonotone {p : ℝ} (hp : 0 ≤ p) (hq : 2*p ≤ 1) {u v : V} (h : le u v) :
    ev p u ≤ ev p v := by
  have hd : 0 ≤ 1-2*p := sub_nonneg.mpr hq
  rcases h with ⟨h0,h1,h2,h3,_,_⟩
  unfold ev
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h0) (by positivity)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) hp) (by positivity)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) (by positivity)) hd
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h3) (by positivity)

def channel (p : ℝ) (x : Digit) (i : Cut) (r : Bool) : ℝ :=
  if observed i x == r then 1-p else p

def lowBit : Digit → Bool
  | .a | .c => false
  | .b | .d => true

def mismatch (x y : Digit) : ℝ :=
  (if observed mid x == observed mid y then 0 else 1) +
  (if lowBit x == lowBit y then 0 else 1)

theorem evPath (p : ℝ) (i j k : Cut) (r s t : Bool) (x : Digit) :
    ev p (cost i j k r s t x) = channel p x i r * channel p x j s * channel p x k t / 8 := by
  simp only [cost,flip,channel]
  split_ifs <;> norm_num [ev,charge,liftV] <;> ring

def overX (f : Digit → ℝ) : ℝ := f .a + f .b + f .c + f .d

theorem evRead (p : ℝ) (f : Digit → V) (out : Digit) :
   ev p ((prediction f).read out) = overX (fun x => mismatch x out * ev p (f x)) := by
   cases out <;> simp [prediction,Quad.read,evPlus,overX,mismatch,observed,lowBit] <;> ring

def lastCost (p : ℝ) (x : Digit) (h : Tail) : ℝ :=
   channel p x h.cut false * mismatch x h.neg + channel p x h.cut true * mismatch x h.pos

def residual (p : ℝ) (x : Digit) (j : Cut) (u v : Tail) : ℝ :=
   channel p x j false * lastCost p x u + channel p x j true * lastCost p x v

def bayes (p : ℝ) (T : Tree) : ℝ :=
  overX (fun x =>
    (channel p x T.first false * residual p x T.left T.p T.q +
     channel p x T.first true * residual p x T.right T.r T.s)/8)

theorem evSlot (p : ℝ) (i j : Cut) (r s : Bool) (h : Tail) :
    ev p (single (line i j r s) h) =
      overX (fun x => channel p x i r * channel p x j s * lastCost p x h / 8) := by
   simp only [single,line,evPlus,evRead,overX,evPath,lastCost]
   ring

theorem evScore (p : ℝ) (T : Tree) :
    ev p (score T) = bayes p T := by
   simp only [score,evPlus,evSlot,bayes,overX,residual]
   ring

theorem channelTotal (p : ℝ) (x : Digit) (i : Cut) :
   channel p x i false + channel p x i true = 1 := by
   unfold channel
   cases observed i x <;> simp

theorem dropReceipt (p : ℝ) (x : Digit) (i : Cut) (v : ℝ) :
   channel p x i false*v + channel p x i true*v = v := by
   rw [←add_mul,channelTotal,one_mul]

theorem discardFirst (p : ℝ) (i j : Cut) (u v : Tail) :
   bayes p ⟨i,j,j,u,v,u,v⟩ = overX (fun x => residual p x j u v / 8) := by
   simp only [bayes, dropReceipt]

theorem discardFirstTwo (p : ℝ) (i j k : Cut) (u : Tail) :
   bayes p ⟨i,j,k,u,u,u,u⟩ = overX (fun x => lastCost p x u / 8) := by
   simp only [bayes, residual, dropReceipt]

def optimum (p : ℝ) (keep : Bool) (K L : Width) (active : Bool) : ℝ :=
  min (ev p (candidate keep K L active false)) (ev p (candidate keep K L active true))

theorem allPolicies {p : ℝ} (hp : 0 ≤ p) (hq : 2*p ≤ 1)
   {keep active : Bool} {K L : Width} {B : Book} {T : Tree}
   (h : fits keep K L active B T) :
   optimum p keep K L active ≤ bayes p T := by
  rw [←evScore]
  rcases envelopeLower h with h' | h'
  · exact le_trans (min_le_left _ _) (evMonotone hp hq h')
  · exact le_trans (min_le_right _ _) (evMonotone hp hq h')

theorem attaining (p : ℝ) (keep : Bool) (K L : Width) (active : Bool) :
   ∃ B T, fits keep K L active B T ∧ bayes p T = optimum p keep K L active := by
   have h0 := realize keep K L active false
   have h1 := realize keep K L active true
   unfold optimum
   rcases le_total (ev p (candidate keep K L active false))
                   (ev p (candidate keep K L active true)) with ha | hb
   · rw [min_eq_left ha]
     refine ⟨_,_,h0.1,?_⟩
     rw [←evScore,h0.2]; rfl
   · rw [min_eq_right hb]
     refine ⟨_,_,h1.1,?_⟩
     rw [←evScore,h1.2]; rfl

theorem exactResource {p : ℝ} (hp : 0 ≤ p) (hq : 2*p ≤ 1) (keep active : Bool)
    (K L : Width) (target : ℝ) :
    (∃ B T, fits keep K L active B T ∧ bayes p T ≤ target) ↔
    optimum p keep K L active ≤ target := by
  constructor
  · rintro ⟨B,T,h,h'⟩
    exact le_trans (allPolicies hp hq h) h'
  · intro h
    obtain ⟨B,T,ht,he⟩ := attaining p keep K L active
    exact ⟨B,T,ht,he.trans_le h⟩

end RF4
