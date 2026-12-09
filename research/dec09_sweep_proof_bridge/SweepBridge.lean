import SweepBlocks
set_option autoImplicit false
universe u

namespace SweepBridge

/-- The specific elementary laws needed over a commutative star domain.
    No ordered field, division, completeness or analytic result is assumed. -/
class Scalar (K : Type u) extends Zero K, OfNat K 1, Add K, Sub K, Mul K where
  conj : K → K
  addSwap : ∀ x y : K, x+y=y+x
  addCancelL : ∀ x y z : K, x+y=x+z → y=z
  addCancelR : ∀ x y z : K, x+z=y+z → x=y
  subEqZero : ∀ x y : K, x-y=0 ↔ x=y
  subCommon : ∀ x y z : K, (x+z)-(y+z)=x-y
  subReorder : ∀ a b c d : K, (a-b)-(c-d)=(a+d)-(b+c)
  removeFirst : ∀ x y : K, (x+y)-x=y
  mulAdd : ∀ x y z : K, x*(y+z)=x*y+x*z
  mulSub : ∀ x y z : K, x*(y-z)=x*y-x*z
  subMul : ∀ x y z : K, (x-y)*z=x*z-y*z
  prodAssoc : ∀ x y z : K, (x*y)*z=x*(y*z)
  prodSwap : ∀ x y : K, x*y=y*x
  noZeroDiv : ∀ x y : K, x*y=0 → x=0 ∨ y=0
  leftOne : ∀ x : K, 1*x=x
  zeroRight : ∀ x : K, x*0=0
  conjInvolution : ∀ x : K, conj (conj x)=x
  conjAdd : ∀ x y : K, conj (x+y)=conj x+conj y
  conjMul : ∀ x y : K, conj (x*y)=conj x*conj y
  conjZero : conj (0 : K)=0
  conjOne : conj (1 : K)=1

namespace Scalar

variable {K : Type u} [Scalar K]
local notation "adj" => Scalar.conj

theorem prodLeftSwap (a b c : K) : a*(b*c)=b*(a*c) := by
  rw [← prodAssoc, prodSwap a b, prodAssoc]

theorem adjInj {x y : K} (h : adj x=adj y) : x=y := by
  have h' := congrArg adj h
  simpa only [conjInvolution] using h'

theorem mulCancel {a x y : K} (ha : a≠0) (h : a*x=a*y) : x=y := by
  have hz : a*(x-y)=0 := by
    rw [mulSub,h]
    exact (subEqZero _ _).mpr rfl
  rcases noZeroDiv _ _ hz with hn | hb
  · exact False.elim (ha hn)
  · exact (subEqZero _ _).mp hb

def p (x : K) : K := x*adj x

theorem pAdj (x : K) : p (adj x)=p x := by
  unfold p
  rw [conjInvolution, prodSwap]

theorem pMul (x y : K) : p (x*y)=p x*p y := by
  unfold p
  simp only [conjMul, prodAssoc, prodSwap, prodLeftSwap]

theorem exchangePowers (a b c d : K) (hs : a+b=c+d) (hp : a*b=c*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have zeroProduct : (a-c)*(a-d)=0 := by
    calc
      (a-c)*(a-d) = (a*a-a*d)-(c*a-c*d) := by rw [subMul,mulSub,mulSub]
      _ = (a*a+c*d)-(a*d+c*a) := by rw [subReorder]
      _ = (a*a+a*b)-(a*(d+c)) := by
        rw [←hp,mulAdd,prodSwap a c]
      _ = 0 := by
        rw [addSwap d c,←hs,mulAdd]
        exact (subEqZero _ _).mpr rfl
  rcases noZeroDiv _ _ zeroProduct with h | h
  · have h' := (subEqZero _ _).mp h
    exact Or.inl ⟨h',addCancelL c b d (h' ▸ hs)⟩
  · have h' := (subEqZero _ _).mp h
    rw [h',addSwap c d] at hs
    exact Or.inr ⟨h',addCancelL d b c hs⟩

theorem twoTapPowerChoices {x y z w : K} (hs : p x+p y=p z+p w)
    (hp : x*adj y=z*adj w) :
    (p x=p z ∧ p y=p w) ∨ (p x=p w ∧ p y=p z) := by
  apply exchangePowers _ _ _ _ hs
  have h := congrArg p hp
  simpa only [pMul,pAdj] using h

theorem rowAtSum {x y c : K} (h : x+y=c) :
    x*adj c=p x+x*adj y := by rw [←h,conjAdd,mulAdd,p]

theorem changedIdentity {x y z w c : K} (h₀ : x+y=c) (h₁ : z+w=c)
    (cross : x*adj y=z*adj w) : (z-x)*adj c=p z-p x := by
  rw [subMul, rowAtSum h₀, rowAtSum h₁, ←cross, subCommon]

theorem edgeSumIdentified {x z c₁ c₂ : K} (hm : p z≠p x)
    (h₁ : (z-x)*adj c₁=p z-p x) (h₂ : (z-x)*adj c₂=p z-p x) :
    c₁=c₂ := by
  have hz : z-x≠0 := by
    intro h
    exact hm (congrArg p ((subEqZero _ _).mp h))
  exact adjInj (mulCancel hz (h₁.trans h₂.symm))

theorem stableTapAmplitude {x y z w c : K} (h₀ : x+y=c) (h₁ : z+w=c)
    (cross : x*adj y=z*adj w) (stable : p z=p x) (hn : c≠0) : z=x := by
  have hc : adj c≠0 := by
    intro hz
    exact hn (adjInj (hz.trans conjZero.symm))
  have hs := changedIdentity h₀ h₁ cross
  rw [stable,(subEqZero _ _).mpr rfl] at hs
  rcases noZeroDiv _ _ hs with hz | hnc
  · exact (subEqZero _ _).mp hz
  · exact False.elim (hc hnc)

/-- Orientation switch uses c², not division; |c|²=1 is explicit. -/
def turn (c x : K) : K := (c*c)*adj x

theorem turnPower {c : K} (h : p c=1) (x : K) : p (turn c x)=p x := by
  simp only [turn,pMul,pAdj,h,leftOne]

theorem turnCommon {c x y : K} (hp : p c=1) (h : x+y=c) :
    turn c y+turn c x=c := by
  calc
    turn c y+turn c x = turn c (x+y) := by
      simp only [turn,conjAdd,mulAdd,addSwap]
    _ = (c*c)*adj c := by rw [h]; rfl
    _ = c := by
      rw [prodAssoc]
      change c * p c = c
      rw [hp, prodSwap c 1, leftOne]

theorem turnCross {c : K} (hp : p c=1) (x y : K) :
    turn c y*adj (turn c x)=x*adj y := by
  let q := c*c
  have hq : p q=1 := by simp only [q,pMul,hp,leftOne]
  change (q*adj y)*adj (q*adj x)=x*adj y
  calc
    (q*adj y)*adj (q*adj x) = p q*(x*adj y) := by
      unfold p
      simp only [conjMul,conjInvolution,prodAssoc,prodSwap,prodLeftSwap]
    _ = x*adj y := by rw [hq,leftOne]

theorem turnConjugateProduct {c : K} (hp : p c=1) (x y : K) :
    turn c x*adj (turn c y)=adj (x*adj y) := by
  rw [turnCross hp,conjMul,conjInvolution,prodSwap]

theorem turnOrthogonalPair {c x y z w : K} (hp : p c=1)
    (h : x*adj z+y*adj w=0) :
    turn c y*adj (turn c w)+turn c x*adj (turn c z)=0 := by
  rw [turnConjugateProduct hp,turnConjugateProduct hp,←conjAdd,addSwap,h,conjZero]

end Scalar

open SweepBlocks (Two Symm)
open Scalar (p)

abbrev Matrix (X : Type) (K : Type u) := X → X → K

structure PairReceipt {X : Type} {K : Type u} [Scalar K]
    (E : X → X → Prop) (U V : Matrix X K) (c : X → K) : Prop where
  recU : ∀ i j, U i j=U j i
  recV : ∀ i j, V i j=V j i
  sumsU : ∀ i a b, Two E i a b → U i a+U i b=c i
  sumsV : ∀ i a b, Two E i a b → V i a+V i b=c i
  rowPowers : ∀ i a b, Two E i a b → p (U i a)+p (U i b)=p (V i a)+p (V i b)
  crosses : ∀ i a b, Two E i a b →
    U i a*Scalar.conj (U i b)=V i a*Scalar.conj (V i b)

inductive Walk {X : Type} (E : X → X → Prop) : X → X → Prop where
  | nil (i : X) : Walk E i i
  | extend {i j k : X} : E i j → Walk E j k → Walk E i k

section Receipt
variable {X : Type} {K : Type u} [Scalar K]
variable {E : X → X → Prop} {U V : Matrix X K} {c : X → K}

def Changed (U V : Matrix X K) (i a : X) : Prop := p (V i a)≠p (U i a)

theorem rowStatusUniform (r : PairReceipt E U V c)
    (two : ∀ i, ∃ x y, Two E i x y) {i a b : X} (ha : E i a) (hb : E i b) :
    Changed U V i a ↔ Changed U V i b := by
  have f : ∀ (x y : X), E i x → E i y → Changed U V i x → Changed U V i y := by
    intro x y hx hy hd
    by_cases he : x=y
    · exact he ▸ hd
    · have htwo := SweepBlocks.pair_from_two (two i) he hx hy
      intro hs
      have hh := r.rowPowers i x y htwo
      rw [hs] at hh
      exact hd (Scalar.addCancelR _ _ _ hh).symm
  exact ⟨f a b ha hb, f b a hb ha⟩

theorem changedSymm (r : PairReceipt E U V c) {i j : X} :
    Changed U V i j ↔ Changed U V j i := by
  unfold Changed
  rw [r.recU i j,r.recV i j]

theorem changedForcesSameSum (r : PairReceipt E U V c)
    (two : ∀ i, ∃ a b, Two E i a b) (es : Symm E)
    {i j : X} (h : E i j) (changed : Changed U V i j) : c i=c j := by
  obtain ⟨b, hb⟩ := SweepBlocks.second_neighbor (two i) h
  obtain ⟨a, ha⟩ := SweepBlocks.second_neighbor (two j) (es i j h)
  have q₁ := Scalar.changedIdentity (r.sumsU i j b hb) (r.sumsV i j b hb) (r.crosses i j b hb)
  have q₂ := Scalar.changedIdentity (r.sumsU j i a ha) (r.sumsV j i a ha) (r.crosses j i a ha)
  rw [←r.recU i j,←r.recV i j] at q₂
  exact Scalar.edgeSumIdentified changed q₁ q₂

theorem everyTapStatusOnWalk (r : PairReceipt E U V c)
    (two : ∀ i, ∃ a b, Two E i a b) (es : Symm E)
    {i l a d : X} (walk : Walk E i l) (ha : E i a) (hd : E l d) :
    Changed U V i a ↔ Changed U V l d := by
  induction walk generalizing a with
  | nil v => exact rowStatusUniform r two ha hd
  | @extend x y z hxy _ ih =>
    exact (rowStatusUniform r two ha hxy).trans
      ((changedSymm r).trans (ih (es x y hxy) hd))

theorem changedWalkSameSum (r : PairReceipt E U V c)
    (two : ∀ i, ∃ a b, Two E i a b) (es : Symm E)
    {i l a : X} (walk : Walk E i l) (ha : E i a) (hc : Changed U V i a) :
    c i=c l := by
  induction walk generalizing a with
  | nil v => rfl
  | @extend x y z hxy _ ih =>
    have hchange := (rowStatusUniform r two ha hxy).mp hc
    have eqs := changedForcesSameSum r two es hxy hchange
    exact eqs.trans (ih (es x y hxy) ((changedSymm r).mp hchange))

def Realizes {X : Type} {K : Type u} [Scalar K]
    (E : X → X → Prop) (U V : Matrix X K) (s : Bool) (i : X) : Prop :=
  ∀ a b, Two E i a b →
    if s then p (V i a)=p (U i b) ∧ p (V i b)=p (U i a)
    else p (V i a)=p (U i a) ∧ p (V i b)=p (U i b)

theorem onePowerOrientationOnComponent (r : PairReceipt E U V c)
    (two : ∀ i, ∃ a b, Two E i a b) (es : Symm E)
    {i a : X} (ha : E i a) :
    ∃ s : Bool, ∀ l, Walk E i l → Realizes E U V s l ∧ (s=true → c i=c l) := by
  classical
  by_cases stable : p (V i a)=p (U i a)
  · refine ⟨false,fun l walk => ⟨?_,by simp⟩⟩
    intro x y hxy
    have hx := (hxy.2 x).mpr (Or.inl rfl)
    have hy := (hxy.2 y).mpr (Or.inr rfl)
    have nx : ¬ Changed U V l x := fun hc =>
      ((everyTapStatusOnWalk r two es walk ha hx).mpr hc) stable
    have ny : ¬ Changed U V l y := fun hc =>
      ((everyTapStatusOnWalk r two es walk ha hy).mpr hc) stable
    simp only [Bool.false_eq_true,if_false]
    exact ⟨Classical.byContradiction nx,Classical.byContradiction ny⟩
  · refine ⟨true,fun l walk => ⟨?_,fun _ => changedWalkSameSum r two es walk ha stable⟩⟩
    intro x y hxy
    have hx := (hxy.2 x).mpr (Or.inl rfl)
    have nx := (everyTapStatusOnWalk r two es walk ha hx).mp stable
    rcases Scalar.twoTapPowerChoices (r.rowPowers l x y hxy) (r.crosses l x y hxy) with hs | hf
    · exact False.elim (nx hs.1.symm)
    · exact ⟨hf.2.symm,hf.1.symm⟩
end Receipt


/-- A two-tap region after the support reduction. With no singleton
    intersections, different live rows that overlap have both columns in
    common. Ortho is the reduced two-term row orthogonality condition. -/
structure TwoTapNet {X : Type} {K : Type u} [Scalar K]
    (E : X → X → Prop) (U : Matrix X K) (c : X → K) : Prop where
  es : Symm E
  meet : SweepBlocks.Meet E
  two : ∀ i, ∃ a b, Two E i a b
  reciprocal : ∀ i j, U i j=U j i
  support : ∀ i j, E i j ↔ U i j≠0
  common : ∀ i a b, Two E i a b → U i a+U i b=c i
  rowUnit : ∀ i a b, Two E i a b → p (U i a)+p (U i b)=1
  ortho : ∀ i j a b, i≠j → Two E i a b → Two E j a b →
    U i a*Scalar.conj (U j a)+U i b*Scalar.conj (U j b)=0

section Switch
variable {X : Type} {K : Type u} [Scalar K]
variable {E : X → X → Prop} {U : Matrix X K} {c : X → K}

/-- A switch policy must be constant on edges; common c and |c|²=1
    are needed only on selected components, not globally. -/
structure GateCertificate (E : X → X → Prop) (c : X → K) (flag : X → Bool) : Prop where
  sameFlag : ∀ i j, E i j → flag i=flag j
  sameAnchor : ∀ i j, flag i=true → E i j → c i=c j
  anchorUnit : ∀ i, flag i=true → p (c i)=1

noncomputable def switched (E : X → X → Prop) (U : Matrix X K)
    (c : X → K) (flag : X → Bool) : Matrix X K := by
  classical
  exact fun i j => if flag i=true ∧ E i j then Scalar.turn (c i) (c i-U i j) else U i j

theorem powerZeroIff {x : K} : p x=0 ↔ x=0 := by
  constructor
  · intro hx
    rcases Scalar.noZeroDiv x (Scalar.conj x) hx with h | h
    · exact h
    · exact Scalar.adjInj (h.trans Scalar.conjZero.symm)
  · intro h
    subst x
    unfold p
    rw [Scalar.conjZero,Scalar.zeroRight]

theorem switchOff (flag : X → Bool) {i j : X} (h : flag i≠true) :
    switched E U c flag i j = U i j := by
  classical
  simp [switched,h]

theorem switchValues {flag : X → Bool} (n : TwoTapNet E U c)
    {i a b : X} (h : flag i=true) (row : Two E i a b) :
    switched E U c flag i a = Scalar.turn (c i) (U i b) ∧
    switched E U c flag i b = Scalar.turn (c i) (U i a) := by
  classical
  have ea := (row.2 a).mpr (Or.inl rfl)
  have eb := (row.2 b).mpr (Or.inr rfl)
  have hb : c i-U i a=U i b := by
    rw [←n.common i a b row,Scalar.removeFirst]
  have ha : c i-U i b=U i a := by
    rw [←n.common i a b row,Scalar.addSwap (U i a) (U i b),Scalar.removeFirst]
  simp [switched,h,ea,eb,ha,hb]

theorem switchOrientation {flag : X → Bool} (n : TwoTapNet E U c)
    (cert : GateCertificate E c flag) (i : X) :
    Realizes E U (switched E U c flag) (flag i) i := by
  intro a b row
  by_cases h : flag i=true
  · have hv := switchValues n h row
    simp only [h,if_true,hv.1,hv.2,Scalar.turnPower (cert.anchorUnit i h),and_self]
  · have h' : flag i=false := by cases hh : flag i <;> simp_all
    simp only [h',Bool.false_eq_true,if_false,switchOff flag h,and_self]

theorem switchReciprocal {flag : X → Bool} (n : TwoTapNet E U c)
    (cert : GateCertificate E c flag) (i j : X) :
    switched E U c flag i j=switched E U c flag j i := by
  classical
  by_cases h : E i j
  · have hji := n.es i j h
    have hf := cert.sameFlag i j h
    by_cases hb : flag i=true
    · have hc := cert.sameAnchor i j hb h
      have hb' := hf.symm.trans hb
      simp only [switched,h,hji,hb,hb',and_self,if_true,hc,n.reciprocal i j]
    · have hb' : flag j≠true := fun hh => hb (hf.trans hh)
      rw [switchOff flag hb,switchOff flag hb',n.reciprocal]
  · have hji : ¬E j i := fun hj => h (n.es j i hj)
    simp [switched,h,hji,n.reciprocal i j]

theorem switchSupport {flag : X → Bool} (n : TwoTapNet E U c)
    (cert : GateCertificate E c flag) (i a : X) :
    E i a ↔ switched E U c flag i a≠0 := by
  classical
  by_cases e : E i a
  · simp only [e,true_iff]
    by_cases f : flag i=true
    · obtain ⟨b, hb⟩ := SweepBlocks.second_neighbor (n.two i) e
      have hpow := switchOrientation n cert i a b hb
      have hpow' : p (switched E U c flag i a)=p (U i b) := (if_pos f ▸ hpow).1
      intro h
      rw [h] at hpow'
      have hz : p (U i b)=0 := hpow'.symm.trans (powerZeroIff.mpr rfl)
      exact (n.support i b).mp ((hb.2 b).mpr (Or.inr rfl)) (powerZeroIff.mp hz)
    · rw [switchOff flag f]
      exact (n.support i a).mp e
  · have h : U i a=0 := by
      by_cases h' : U i a=0
      · exact h'
      · exact False.elim (e ((n.support i a).mpr h'))
    simp [switched,e,h]

theorem switchCommon {flag : X → Bool} (n : TwoTapNet E U c)
    (cert : GateCertificate E c flag) {i a b : X} (row : Two E i a b) :
    switched E U c flag i a+switched E U c flag i b=c i := by
  by_cases f : flag i=true
  · have h := switchValues n f row
    rw [h.1,h.2]
    exact Scalar.turnCommon (cert.anchorUnit i f) (n.common i a b row)
  · rw [switchOff flag f,switchOff flag f]
    exact n.common i a b row

theorem switchRowSumPowers {flag : X → Bool} (n : TwoTapNet E U c)
    (cert : GateCertificate E c flag) {i a b : X} (row : Two E i a b) :
    p (switched E U c flag i a)+p (switched E U c flag i b)=p (U i a)+p (U i b) := by
  by_cases f : flag i=true
  · have h := switchValues n f row
    rw [h.1,h.2,Scalar.turnPower (cert.anchorUnit i f),Scalar.turnPower (cert.anchorUnit i f)]
    exact Scalar.addSwap _ _
  · rw [switchOff flag f,switchOff flag f]

theorem switchBalancedCross {flag : X → Bool} (n : TwoTapNet E U c)
    (cert : GateCertificate E c flag) {i a b : X} (row : Two E i a b) :
    switched E U c flag i a*Scalar.conj (switched E U c flag i b)=
        U i a*Scalar.conj (U i b) := by
  by_cases f : flag i=true
  · have h := switchValues n f row
    rw [h.1,h.2]
    exact Scalar.turnCross (cert.anchorUnit i f) _ _
  · rw [switchOff flag f,switchOff flag f]

theorem switchRowOrtho {flag : X → Bool} (n : TwoTapNet E U c)
    (cert : GateCertificate E c flag) {i j a b : X} (hne : i≠j)
    (r₁ : Two E i a b) (r₂ : Two E j a b) :
    switched E U c flag i a*Scalar.conj (switched E U c flag j a)+
         switched E U c flag i b*Scalar.conj (switched E U c flag j b)=0 := by
  have ei := (r₁.2 a).mpr (Or.inl rfl)
  have ej := (r₂.2 a).mpr (Or.inl rfl)
  have hf := (cert.sameFlag i a ei).trans (cert.sameFlag j a ej).symm
  by_cases h : flag i=true
  · have h' := hf.symm.trans h
    have he := (cert.sameAnchor i a h ei).trans (cert.sameAnchor j a h' ej).symm
    have sw₁ := switchValues n h r₁
    have sw₂ := switchValues n h' r₂
    rw [sw₁.1,sw₁.2,sw₂.1,sw₂.2,←he]
    exact Scalar.turnOrthogonalPair (cert.anchorUnit i h) (n.ortho i j a b hne r₁ r₂)
  · have h' : flag j≠true := fun hh => h (hf.trans hh)
    rw [switchOff flag h,switchOff flag h,switchOff flag h',switchOff flag h']
    exact n.ortho i j a b hne r₁ r₂

/-- Arbitrary component flags preserve the entire reduced network data and
    balanced receipt, not just the paired powers of an example. -/
theorem arbitraryComponentSwitch {flag : X → Bool} (n : TwoTapNet E U c)
    (cert : GateCertificate E c flag) :
    TwoTapNet E (switched E U c flag) c ∧
    PairReceipt E U (switched E U c flag) c ∧
    ∀ i, Realizes E U (switched E U c flag) (flag i) i := by
  refine ⟨⟨n.es,n.meet,n.two,switchReciprocal n cert,switchSupport n cert,?_,?_,?_⟩,
    ⟨n.reciprocal,switchReciprocal n cert,n.common,?_,?_,?_⟩, switchOrientation n cert⟩
  · exact fun _ _ _ h => switchCommon n cert h
  · exact fun i a b h => (switchRowSumPowers n cert h).trans (n.rowUnit i a b h)
  · exact fun _ _ _ _ h h₁ h₂ => switchRowOrtho n cert h h₁ h₂
  · exact fun _ _ _ h => switchCommon n cert h
  · exact fun _ _ _ h => (switchRowSumPowers n cert h).symm
  · exact fun _ _ _ h => (switchBalancedCross n cert h).symm

theorem distinctEnabledOrientations {f g : X → Bool} (n : TwoTapNet E U c)
    (cf : GateCertificate E c f) (cg : GateCertificate E c g) {i a b : X}
    (row : Two E i a b) (unbalanced : p (U i a)≠p (U i b))
    (different : f i≠g i) :
    p (switched E U c f i a)≠p (switched E U c g i a) := by
  have r₁ := switchOrientation n cf i a b row
  have r₂ := switchOrientation n cg i a b row
  cases h₁ : f i <;> cases h₂ : g i
  · simp [h₁,h₂] at different
  · simp only [h₁,h₂,Bool.false_eq_true,if_false,if_true] at r₁ r₂
    rw [r₁.1,r₂.1]
    exact unbalanced
  · simp only [h₁,h₂,Bool.false_eq_true,if_false,if_true] at r₁ r₂
    rw [r₁.1,r₂.1]
    exact Ne.symm unbalanced
  · simp [h₁,h₂] at different


theorem switchAllBalancedProducts {flag : X → Bool} (n : TwoTapNet E U c)
    (cert : GateCertificate E c flag) {i a b : X} (hne : a≠b) :
    switched E U c flag i a*Scalar.conj (switched E U c flag i b)=
        U i a*Scalar.conj (U i b) := by
  have n' := (arbitraryComponentSwitch n cert).1
  by_cases ha : E i a
  · by_cases hb : E i b
    · exact switchBalancedCross n cert (SweepBlocks.pair_from_two (n.two i) hne ha hb)
    · have hz : U i b=0 := Classical.byContradiction (fun h => hb ((n.support i b).mpr h))
      have hz' : switched E U c flag i b=0 :=
        Classical.byContradiction (fun h => hb ((n'.support i b).mpr h))
      simp only [hz,hz',Scalar.conjZero,Scalar.zeroRight]
  · have hz : U i a=0 := Classical.byContradiction (fun h => ha ((n.support i a).mpr h))
    have hz' : switched E U c flag i a=0 :=
      Classical.byContradiction (fun h => ha ((n'.support i a).mpr h))
    have zl (x : K) : (0 : K)*x=0 := by rw [Scalar.prodSwap,Scalar.zeroRight]
    simp only [hz,hz',zl]

end Switch

#print axioms Scalar.exchangePowers
#print axioms Scalar.twoTapPowerChoices
#print axioms Scalar.changedIdentity
#print axioms Scalar.edgeSumIdentified
#print axioms Scalar.stableTapAmplitude
#print axioms Scalar.turnPower
#print axioms Scalar.turnCommon
#print axioms Scalar.turnCross
#print axioms Scalar.turnOrthogonalPair
#print axioms rowStatusUniform
#print axioms changedForcesSameSum
#print axioms everyTapStatusOnWalk
#print axioms changedWalkSameSum
#print axioms onePowerOrientationOnComponent
#print axioms switchReciprocal
#print axioms switchSupport
#print axioms switchCommon
#print axioms switchBalancedCross
#print axioms switchRowOrtho
#print axioms arbitraryComponentSwitch
#print axioms distinctEnabledOrientations
#print axioms switchAllBalancedProducts

end SweepBridge
