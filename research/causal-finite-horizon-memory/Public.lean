import Controller

noncomputable section
namespace Marginal
variable {M : Type} {p n K : ℕ} {η δ : ℝ}

def scale (p : ℕ) (η δ : ℝ) := η / (48*p*δ)
def drift (b : Bool) := if b then Input.more else Input.idle

variable (C : Certified M p η δ)

def active (T n j : ℕ) (m : M) (u : ℝ) :=
  ∃ w : Word, w.length=T+j ∧ label C.toMachine w=m ∧ age η w=u+j ∧
    1 ≤ u ∧ u ≤ n+1+j*η

theorem carry (e : 0 ≤ η) {T n j : ℕ} {m : M} {u : ℝ}
    (z : active C T n j m u) (b : Bool) :
    active C T n (j+1) (C.next (T+j) m (drift b)) (u + if b then η else 0) := by
  rcases z with ⟨w,l,r,f,lo,hi⟩
  refine ⟨drift b::w,by simp [l,Nat.add_assoc],by rw [label,l,r],?_,?_,?_⟩
  · cases b <;> simp [drift,age,f] <;> ring
  · cases b <;> simp <;> linarith
  cases b <;> simp <;> linarith

theorem finish (hp : 0 < p) (hd : 0 < δ) (he : 0 < η) (ee : η ≤ 1)
    (hn : 0 < n) (bound : 4*(n:ℝ) ≤ (scale p η δ)^p)
    {T : ℕ} {m : M} {x y : ℝ} (a : active C T n n m x) (b : active C T n n m y) :
    x-y ≤ n*η/4 := by
  obtain ⟨w,l,r,f,_,hi⟩ := a
  obtain ⟨v,k,s,g,_,hj⟩ := b
  have i : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have j : (n:ℝ)*η ≤ n := mul_le_of_le_one_right (by positivity) ee
  have p' : 0 < (p:ℝ) := by exact_mod_cast hp
  have t := same_age C hp hd.le he.le (l.trans k.symm) (r.trans s.symm)
    (show 0 < scale p η δ by unfold scale; positivity)
    (by linarith : age η w ≤ 4*n) (by linarith)
  have d : scale p η δ*p*(3*δ)*(4*n) = n*η/4 := by
    unfold scale
    field_simp
    ring
  rw [d] at t
  linarith

def asGame (hp : 0 < p) (hd : 0 < δ) (he : 0 < η) (ee : η ≤ 1)
    (hn : 0 < n) (bound : 4*(n:ℝ) ≤ (scale p η δ)^p)
    (P : Pack η η n K) : Game (Fin (K+1)) M n η where
  offset i := age η (P.w i)
  sep := P.sep
  init i := label C.toMachine (P.w i)
  next j m b := C.next (P.date+j) m (drift b)
  reach := active C P.date n
  start i := ⟨P.w i,P.len i,rfl,by simp,P.low i,by simpa using P.high i⟩
  step _ w b := carry C he.le w b
  finish := finish C hp hd he ee hn bound

variable [Fintype M]
include C

theorem public_layer (hp : 0 < p) (hd : 0 < δ) (he : 0 < η) (ee : η ≤ 1)
    (hn : 0 < n) (bound : 4*(n:ℝ) ≤ (scale p η δ)^p) :
    3*(n:ℝ) < 8*η*Fintype.card M := by
  let k := ⌊n/(2*η)⌋₊
  have h : (k:ℝ) ≤ n/(2*η) := Nat.floor_le (by positivity)
  have size : 2*η*k ≤ n := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp h
  obtain ⟨P⟩ := load_pack η he.le hn he size
  have z := marks_lower (asGame C hp hd he ee hn bound P) he hn
  rw [Fintype.card_fin,Nat.cast_succ] at z
  have zz : (n:ℝ)/(2*η) < k+1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (by positivity)] at zz
  nlinarith [mul_le_mul_of_nonneg_left z he.le]

theorem public_scale (hp : 0 < p) (hd : 0 < δ) (he : 0 < η) (ee : η ≤ 1) :
    (scale p η δ)^p < 4 + 32/3*η*Fintype.card M := by
  let n := ⌊(scale p η δ)^p/4⌋₊
  have hr : 0 < scale p η δ := by unfold scale; positivity
  have up : (scale p η δ)^p/4 < n+1 := Nat.lt_floor_add_one _
  by_cases z : 0 < n
  · have low : (n:ℝ) ≤ (scale p η δ)^p/4 := Nat.floor_le (by positivity)
    have a := public_layer C hp hd he ee z (by linarith)
    linarith
  have eq : n = 0 := by omega
  rw [eq,Nat.cast_zero] at up
  have h : 0 ≤ η*(Fintype.card M:ℝ) := by positivity
  linarith

theorem base_grid (hp : 0 < p) (hd : 0 < δ) (he : 0 ≤ η) :
    1 < 32*p*δ*Fintype.card M := by
  let r := 16*(p:ℝ)*δ
  have hr : 0 < r := by unfold r; positivity
  let k := ⌊1/(2*r)⌋₊
  have h : (k:ℝ) ≤ 1/(2*r) := Nat.floor_le (by positivity)
  have size : 2*r*k ≤ (1:ℕ) := by
    rw [Nat.cast_one,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h
  obtain ⟨P⟩ := load_pack η he (by decide : 0 < 1) hr size
  have inj : Function.Injective (fun i => label C.toMachine (P.w i)) := by
    have two : (2:ℝ) ≤ 2^p := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ p by omega)
    have u (i : Fin (k+1)) : age η (P.w i) ≤ 2 := by
      have a := P.high i
      norm_num at a
      exact a
    have sep (i j : Fin (k+1)) (a : label C.toMachine (P.w i) = label C.toMachine (P.w j)) :
        age η (P.w i)-age η (P.w j) < r := by
      have z := same_age C hp hd.le he ((P.len i).trans (P.len j).symm) a
        (by norm_num : (0:ℝ) < 2) (u i) ((u j).trans two)
      have t : 0 < (p:ℝ)*δ := by positivity
      unfold r
      linarith
    intro i j e
    by_contra z
    rcases P.sep i j z with w|w <;> linarith [sep i j e,sep j i e.symm]
  have ca := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at ca
  have cn : (k:ℝ)+1 ≤ Fintype.card M := by exact_mod_cast ca
  have u : 1/(2*r) < k+1 := Nat.lt_floor_add_one _
  have w := (div_lt_iff₀ (by positivity : 0 < 2*r)).mp (u.trans_le cn)
  unfold r at w
  linarith

end Marginal
#print axioms Marginal.carry
#print axioms Marginal.finish
#print axioms Marginal.public_layer
#print axioms Marginal.public_scale
#print axioms Marginal.base_grid
