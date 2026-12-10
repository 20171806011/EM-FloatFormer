import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Set
open scoped BigOperators
namespace RevProfile

/-- The two conditional price curves obey different conjugacies, one per fixed route. -/
theorem routeOrderIff {X Y : Type*} (v w : X → ℝ) (a b : Y → ℝ) (cost : X → Y → ℝ)
    (minorA : ∀ x y, a y ≤ v x + cost x y)
    (minorB : ∀ x y, b y ≤ w x + cost x y)
    (touchA : ∀ x, ∃ y, a y = v x + cost x y)
    (touchB : ∀ y, ∃ x, b y = w x + cost x y) :
    (∀ x, v x ≤ w x) ↔ (∀ y, a y ≤ b y) := by
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := touchB y
    rw [hx]
    exact (minorA x y).trans (add_le_add_left (h x) _)
  · intro h x
    obtain ⟨y,hy⟩ := touchA x
    linarith [h y,minorB x y]

theorem extendOrder {a b : ℝ → ℝ} (h : ∀ l, 0 ≤ l → a l ≤ b l)
    (tail : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) {l : ℝ} (hl : 0 ≤ l) :
    a (l+r) + tail l ≤ b (l+r) + tail l :=
  add_le_add_left (h _ (add_nonneg hl hr)) _

theorem priceBound (t m l : ℝ) (ht : 0<t) (hm : 0≤m+l) :
    2*Real.sqrt (m+l) ≤ 1/t + (m+l)*t := by
  have hs := Real.sq_sqrt hm
  have hq := sq_nonneg (t*Real.sqrt (m+l)-1)
  have h₁ : 2*Real.sqrt (m+l)*t ≤ 1+((m+l)*t)*t := by
    nlinarith [show (t*Real.sqrt (m+l))^2=t^2*(m+l) by rw [mul_pow,hs]]
  have ht' := (le_div_iff₀ ht).2 h₁
  calc
    2*Real.sqrt (m+l) ≤ (1+((m+l)*t)*t)/t := ht'
    _ = _ := by field_simp

theorem capComparison {k : ℕ} (a b c : Fin k → ℝ)
    (nn : ∀i,0 ≤ c i) (h : ∀i,a i ≤ b i) :
    ∑ i, c i*a i ≤ ∑ i, c i*b i :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (nn i))

theorem capAppend {k : ℕ} (a b z : Fin k → ℝ) (h : ∀i,a i ≤ b i) :
    ∀i, a i+z i ≤ b i+z i := fun i => add_le_add_left (h i) _

theorem positiveRoot (x m : ℝ) (hx : 0 ≤ x) (hm : 0 < m) :
    0 < Real.sqrt (x + m) := Real.sqrt_pos.2 (by linarith)

theorem quotientTerm (p a b x : ℝ) (ha : 0 < x+a) (hb : 0 < x+b) :
  HasDerivAt (fun t : ℝ => (t+a)^p / (t+b)^p)
    (p*(b-a)*(x+a)^(p-1) / ((x+b)^p*(x+b))) x := by
  have da : HasDerivAt (fun t : ℝ => t+a) 1 x := (hasDerivAt_id x).add_const a
  have db : HasDerivAt (fun t : ℝ => t+b) 1 x := (hasDerivAt_id x).add_const b
  have ea := da.rpow_const (p:=p) (Or.inl ha.ne')
  have eb := db.rpow_const (p:=p) (Or.inl hb.ne')
  have hb' := (Real.rpow_pos_of_pos hb p).ne'
  convert (ea.div eb hb') using 1
  rw [Real.rpow_sub_one ha.ne',Real.rpow_sub_one hb.ne']
  field_simp
  ring

def Roots (f : ℝ → ℝ) (k : ℕ) : Prop :=
    ∃ xs : Fin k → ℝ, StrictMono xs ∧ ∀ i, 0 ≤ xs i ∧ f (xs i)=0

theorem positiveNormalizer {f norm : ℝ → ℝ} {k : ℕ} (h : Roots f k) :
    Roots (fun x=>f x/norm x) k := by
  obtain ⟨w,hw,hp⟩ := h
  exact ⟨w,hw,fun i => ⟨(hp i).1,by simp [(hp i).2]⟩⟩

/-- Every successive gap contains a distinct zero of the compressed derivative. -/
theorem rolleRoots {f g factor : ℝ → ℝ} {k : ℕ}
    (der : ∀ x, 0≤x → HasDerivAt f (factor x*g x) x)
    (nn : ∀ x, 0≤x → factor x ≠ 0) (rs : Roots f (k+1)) : Roots g k := by
  obtain ⟨w,hw,hp⟩ := rs
  have bet : ∀ i : Fin k, ∃ y, w i.castSucc<y ∧ y<w i.succ ∧ g y=0 := by
    intro i
    have hl : w i.castSucc < w i.succ := hw Fin.castSucc_lt_succ
    have hc : ContinuousOn f (Icc (w i.castSucc) (w i.succ)) :=
      fun t ht => (der t (le_trans (hp _).1 ht.1)).continuousAt.continuousWithinAt
    obtain ⟨y,hy,hz⟩ := exists_hasDerivAt_eq_zero hl hc ((hp _).2.trans (hp _).2.symm)
      (fun t ht => der t (le_trans (hp _).1 ht.1.le))
    exact ⟨y,hy.1,hy.2,(mul_eq_zero.mp hz).resolve_left (nn y (le_trans (hp _).1 hy.1.le))⟩
  choose y hy0 hy1 hy2 using bet
  refine ⟨y,?_,fun i=>⟨le_trans (hp _).1 (hy0 i).le,hy2 i⟩⟩
  intro i j hij
  have hij' : i.succ ≤ j.castSucc := by exact hij
  exact (hy1 i).trans_le ((hw.monotone hij').trans (hy0 j).le)

theorem compressRoots {f g norm factor : ℝ → ℝ} {k : ℕ}
    (der : ∀ x, 0≤x → HasDerivAt (fun t => f t / norm t) (factor x*g x) x)
    (nn : ∀ x, 0≤x → factor x ≠ 0) (rs : Roots f (k+1)) : Roots g k :=
  rolleRoots der nn (positiveNormalizer rs)

theorem monoRootContr {f : ℝ → ℝ} (h : ∀x, 0≤x → f x ≠ 0) : ¬Roots f 1 := by
  rintro ⟨w,_,hp⟩
  exact h _ (hp 0).1 (hp 0).2

theorem compressionContr {f g : ℝ → ℝ} {k : ℕ} (h : Roots f (k+1) → Roots g k)
    (ih : ¬Roots g k) : ¬Roots f (k+1) := fun rs=> ih (h rs)

theorem diffSignBounds {a b al ah bl bh : ℝ} (hal : al≤a) (hah : a≤ah)
    (hbl : bl≤b) (hbh : b≤bh) : al-bh ≤ a-b ∧ a-b ≤ ah-bl := by constructor <;> linarith

/-- A kernel-evaluated path check uses actual reversible line toggles and forbids repeated states. -/
def steps (n : Nat) (xs : List Nat) (s : Nat) (seen : List Nat) : Bool :=
  match xs with
  | [] => s == 2^(n-1)
  | i::tail =>
    let t := Nat.xor s (2^(i-1))
    1 ≤ i && i ≤ n && (i==1 || s.testBit (i-2)) && !(seen.contains t) &&
      steps n tail t (t::seen)
def firstRoute : List Nat := [1,2,3,2,1,4,1,2,3,2,1,5,6,7,8,9,10,9,8,7,6,5,1,2,1,3,4,3,1,2,1,11,12,11,13,14,15,16,17,16,15,14,13,18,13,14,15,14,13,16,17,16,13,14,15,14,13,11,12,11,1,2,3,4,5,6,7,8,9,8,7,6,5,4,3,2,1,10,1,2,3,4,5,6,7,8,9,8,7,6,5,4,3,2,1,19,20,19,21,22,23,22,21,24,21,22,21,23,21,22,21,19,20,19,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]
def secondRoute : List Nat := [1,2,1,3,4,3,5,3,4,3,6,7,8,7,9,7,8,7,6,3,4,5,4,3,10,11,12,13,12,11,10,14,15,14,16,14,15,14,10,11,10,12,13,12,10,11,10,17,18,17,19,20,19,17,18,17,10,11,12,11,10,13,14,15,14,13,10,11,12,11,10,16,10,11,12,13,12,11,10,14,15,14,10,11,12,13,12,11,10,21,22,21,23,24,23,21,22,21,10,11,12,13,12,11,14,15,16,15,14,11,12,13,12,11,17,18,19,20,19,18,17,11,12,11,13,14,15,16,15,14,13,11,12,11,10,3,4,5,6,7,8,9,8,7,6,5,4,3,1,2,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem concreteSimpleRoutes :
    firstRoute.length=149 ∧ secondRoute.length=151 ∧
    steps 24 firstRoute 0 [0] = true ∧ steps 24 secondRoute 0 [0]=true := by decide

noncomputable def kernel (p : ℝ) (l : List (ℝ × ℝ)) (x : ℝ) : ℝ :=
    (l.map fun e => e.2*(x+e.1)^p).sum

def lower (b : ℝ) (l : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
    l.map fun e => (e.1,e.2*(b-e.1))

def Good (l : List (ℝ × ℝ)) : Prop :=
    (∀ e∈l, 0<e.1 ∧ e.2≠0) ∧ (l.map Prod.fst).Nodup

theorem lowerGood {a : ℝ × ℝ} {l : List (ℝ × ℝ)} (h : Good (a::l)) :
    Good (lower a.1 l) := by
  obtain ⟨hv,hn⟩:=h
  simp only [List.map_cons,List.nodup_cons] at hn
  constructor
  · intro e he
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp he
    obtain ⟨hp,hq⟩:=hv z (List.mem_cons_of_mem _ hz)
    refine ⟨hp,mul_ne_zero hq (sub_ne_zero.mpr ?_)⟩
    intro h
    exact hn.1 (List.mem_map.mpr ⟨z,hz,h.symm⟩)
  · simpa [lower,List.map_map,Function.comp_def] using hn.2

theorem kernelQuotDeriv {l : List (ℝ × ℝ)} {x p b : ℝ}
    (hb : 0<x+b) (ha : ∀e∈l,0<x+e.1) :
    HasDerivAt (fun t => kernel p l t / (t+b)^p)
      (p / ((x+b)^p*(x+b)) * kernel (p-1) (lower b l) x) x := by
  induction l with
  | nil => simpa [kernel,lower] using (hasDerivAt_const x (0:ℝ))
  | cons a l ih =>
    have h1 := (quotientTerm p a.1 b x (ha _ (by simp)) hb).const_mul a.2
    have h2 := ih (fun e he=>ha _ (by simp [he]))
    convert h1.add h2 using 1
    · funext t
      simp [kernel,add_div]
      ring
    · simp [kernel,lower]
      ring

theorem chebyshevRoots (n : ℕ) (p : ℝ) (hp : ∀ k : ℕ, p≠(k:ℝ))
    (l : List (ℝ × ℝ)) (hlen : l.length=n+1) (good : Good l) :
    ¬Roots (kernel p l) (n+1) := by
  induction n generalizing p l with
  | zero =>
    cases l with
    | nil => simp at hlen
    | cons a tail =>
      have hl0 : tail=[] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst tail
      apply monoRootContr
      intro x hx
      have h := good.1 a (by simp)
      have hpos : 0<x+a.1 := by linarith [h.1]
      simpa [kernel] using (mul_ne_zero h.2 (Real.rpow_pos_of_pos hpos p).ne')
  | succ n ih =>
    cases l with
    | nil => simp at hlen
    | cons a l =>
      have ah := good.1 a (by simp)
      have hnew : ∀ k : ℕ, p-1≠(k:ℝ) := by
        intro k hk
        apply hp (k+1)
        push_cast
        linarith
      have tl : (lower a.1 l).length=n+1 := by simpa [lower] using hlen
      apply compressionContr (g:=kernel (p-1) (lower a.1 l))
      · apply compressRoots (norm:=fun x => (x+a.1)^p)
          (factor:=fun x => p / ((x+a.1)^p*(x+a.1)))
        · intro x hx
          have ha0 : 0<x+a.1 := by linarith [ah.1]
          have hh := kernelQuotDeriv (l:=a::l) (p:=p) ha0 (fun e he=>by
            linarith [(good.1 e he).1])
          simpa [lower,kernel] using hh
        · intro x hx
          have ha0 : 0<x+a.1 := by linarith [ah.1]
          exact div_ne_zero (by simpa using hp 0)
            (mul_ne_zero (Real.rpow_pos_of_pos ha0 p).ne' ha0.ne')
      · exact ih _ hnew _ tl (lowerGood good)

theorem halfRootBound (n : ℕ) (l : List (ℝ × ℝ)) (hlen : l.length=n+1)
    (good : Good l) : ¬Roots (kernel ((1:ℝ)/2) l) (n+1) := by
  apply chebyshevRoots n _ _ l hlen good
  intro k hk
  cases k with
  | zero => norm_num at hk
  | succ k =>
    have h : 0≤(k:ℝ) := Nat.cast_nonneg _
    push_cast at hk
    linarith

theorem negativeHalfRootBound (n : ℕ) (l : List (ℝ × ℝ)) (hlen : l.length=n+1)
    (good : Good l) : ¬Roots (kernel (-(1:ℝ)/2) l) (n+1) := by
  apply chebyshevRoots n _ _ l hlen good
  intro k hk
  have h : 0≤(k:ℝ) := Nat.cast_nonneg _
  linarith

end RevProfile
#print axioms RevProfile.routeOrderIff
#print axioms RevProfile.extendOrder
#print axioms RevProfile.priceBound
#print axioms RevProfile.capComparison
#print axioms RevProfile.capAppend
#print axioms RevProfile.positiveRoot
#print axioms RevProfile.quotientTerm
#print axioms RevProfile.positiveNormalizer
#print axioms RevProfile.rolleRoots
#print axioms RevProfile.compressRoots
#print axioms RevProfile.monoRootContr
#print axioms RevProfile.compressionContr
#print axioms RevProfile.diffSignBounds
#print axioms RevProfile.concreteSimpleRoutes
#print axioms RevProfile.lowerGood
#print axioms RevProfile.kernelQuotDeriv
#print axioms RevProfile.chebyshevRoots
#print axioms RevProfile.halfRootBound
#print axioms RevProfile.negativeHalfRootBound
