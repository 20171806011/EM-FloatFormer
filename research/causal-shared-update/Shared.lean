import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Shared
open Finset

-- Smaller profiles have smaller risk and smaller usage in every coordinate.
-- A bank is indexed by paid names. Aliasing unused names is intentional.
section Banks
variable {I J X Y A O : Type} [Preorder X] [Preorder Y]

def fits (d : I → X) (v : J → X) : Prop := ∀ j, ∃ i, d i ≤ v j

theorem fits_self (d : I → X) : fits d d := fun i => ⟨i,le_rfl⟩

theorem writer_iff (d : I → X) (v : J → X) :
    fits d v ↔ ∃ write : J → I, ∀ j, d (write j) ≤ v j := by
  constructor
  · intro h
    exact ⟨fun j => Classical.choose (h j),fun j => Classical.choose_spec (h j)⟩
  rintro ⟨w,h⟩ j
  exact ⟨w j,h j⟩

theorem fits_trans {K : Type} {d : I → X} {e : J → X} {v : K → X}
    (h : fits d e) (g : fits e v) : fits d v := by
  intro k
  obtain ⟨j,hj⟩ := g k
  obtain ⟨i,hi⟩ := h j
  exact ⟨i,le_trans hi hj⟩

def accepts (F : Set (I → X)) (v : J → X) : Prop := ∃ d ∈ F, fits d v
def replaces (F G : Set (I → X)) : Prop := ∀ d ∈ G, accepts F d

theorem transfer {F G : Set (I → X)} (h : replaces F G) {v : J → X}
    (good : accepts G v) : accepts F v := by
  obtain ⟨d,hd,hv⟩ := good
  obtain ⟨e,he,hes⟩ := h d hd
  exact ⟨e,he,fits_trans hes hv⟩

-- It suffices to test I request slots, no matter how many are available.
theorem contexts (F G : Set (I → X)) :
    replaces F G ↔ ∀ v : I → X, accepts G v → accepts F v := by
  constructor
  · exact fun h _ hv => transfer h hv
  exact fun h d hd => h d ⟨d,hd,fits_self d⟩

theorem witness {F G : Set (I → X)} (bad : ¬ replaces F G) :
    ∃ v : I → X, accepts G v ∧ ¬ accepts F v := by
  by_contra z
  apply bad
  intro d hd
  exact not_not.mp (fun hn => z ⟨d,⟨d,hd,fits_self d⟩,hn⟩)

def upward (d : I → X) : Set X := {x | ∃ i, d i ≤ x}

theorem cone {d e : I → X} : fits d e ↔ upward e ⊆ upward d := by
  constructor
  · intro h x hx
    obtain ⟨j,hj⟩ := hx
    obtain ⟨i,hi⟩ := h j
    exact ⟨i,le_trans hi hj⟩
  exact fun h j => h ⟨j,le_rfl⟩

def irreducible (F : Set (I → X)) : Prop :=
  ∀ d ∈ F, ∀ e ∈ F, fits d e → fits e d

theorem canonical {F G : Set (I → X)}
    (p : replaces F G) (q : replaces G F) (h : irreducible F) (k : irreducible G) :
    upward '' F = upward '' G := by
  apply Set.Subset.antisymm
  · rintro _ ⟨d,hd,rfl⟩
    obtain ⟨e,he,ed⟩ := q d hd
    obtain ⟨f,hf,fe⟩ := p e he
    have df := h f hf d hd (fits_trans fe ed)
    exact ⟨e,he,Set.Subset.antisymm (cone.mp (fits_trans df fe)) (cone.mp ed)⟩
  rintro _ ⟨d,hd,rfl⟩
  obtain ⟨e,he,ed⟩ := p d hd
  obtain ⟨f,hf,fe⟩ := q e he
  have df := k f hf d hd (fits_trans fe ed)
  exact ⟨e,he,Set.Subset.antisymm (cone.mp (fits_trans df fe)) (cone.mp ed)⟩

-- One-step rule.  An action is chosen before the new receipt.  The next
-- name must be available in one common bank, across all current names.
def one (K : A → (O → X) → Y) (D : I → X) : Set Y :=
  {r | ∃ (a : A) (w : O → I), K a (D ∘ w) = r}

def layer (K : A → (O → X) → Y) (F : Set (I → X)) : Set (I → Y) :=
  {R | ∃ D ∈ F, ∀ i, R i ∈ one K D}

omit [Preorder X] [Preorder Y] in
theorem local_witness (K : A → (O → X) → Y) (F : Set (I → X)) (R : I → Y) :
    R ∈ layer K F ↔ ∃ D ∈ F, ∃ (a : I → A) (w : I → O → I),
                          ∀ i, K (a i) (D ∘ w i) = R i := by
  constructor
  · rintro ⟨D,hD,h⟩
    have h' (i : I) : ∃ (a : A) (w : O → I), K a (D ∘ w) = R i := h i
    exact ⟨D,hD,fun i => Classical.choose (h' i),
        fun i => Classical.choose (Classical.choose_spec (h' i)),
        fun i => Classical.choose_spec (Classical.choose_spec (h' i))⟩
  rintro ⟨D,hD,a,w,h⟩
  exact ⟨D,hD,fun i => ⟨a i,w i,h i⟩⟩

theorem replace_one (K : A → (O → X) → Y) (pos : ∀ a, Monotone (K a))
    {d e : I → X} (better : fits d e) {r : Y} (avail : r ∈ one K e) :
    ∃ u ∈ one K d, u ≤ r := by
  obtain ⟨f,hf⟩ := (writer_iff d e).mp better
  obtain ⟨a,w,rfl⟩ := avail
  exact ⟨K a (d ∘ f ∘ w),⟨a,f ∘ w,rfl⟩,pos a (fun o => hf (w o))⟩

theorem compose (K : A → (O → X) → Y) (pos : ∀ a, Monotone (K a))
    {F G : Set (I → X)} (h : replaces F G) : replaces (layer K F) (layer K G) := by
  intro R hR
  obtain ⟨D,hD,s⟩ := hR
  obtain ⟨d,hd,fit⟩ := h D hD
  have a := fun i => replace_one K pos fit (s i)
  exact ⟨fun i => Classical.choose (a i),
    ⟨d,hd, fun i => (Classical.choose_spec (a i)).1⟩,
    fun i => ⟨i,(Classical.choose_spec (a i)).2⟩⟩

-- Pruning a raw row pool before taking W-subsets preserves feasibility.
theorem row_prune (S T : Set Y)
    (sub : T ⊆ S) (hit : ∀ x ∈ S, ∃ y ∈ T, y ≤ x) (v : J → Y) :
    accepts {d : I → Y | ∀ i, d i ∈ S} v ↔ accepts {d : I → Y | ∀ i, d i ∈ T} v := by
  constructor
  · rintro ⟨d,hd,hv⟩
    have h := fun i => hit (d i) (hd i)
    let e := fun i => Classical.choose (h i)
    have good : fits e d := fun i => ⟨i,(Classical.choose_spec (h i)).2⟩
    exact ⟨e,fun i => (Classical.choose_spec (h i)).1,fits_trans good hv⟩
  rintro ⟨d,hd,hv⟩
  exact ⟨d,fun i => sub (hd i),hv⟩
end Banks

-- Finite dominance reduction, applicable to both row and bank levels.
theorem keep_min {X : Type} (r : X → X → Prop)
    (self : ∀ x, r x x) (trans : ∀ x y z, r x y → r y z → r x z)
    (S : Finset X) {x : X} (hx : x ∈ S) :
    ∃ y ∈ S, r y x ∧ ∀ z ∈ S, r z y → r y z := by
  classical
  let pre := fun v => S.filter fun z => r z v
  have xin : x ∈ pre x := mem_filter.mpr ⟨hx,self x⟩
  obtain ⟨y,hy,minimal⟩ := Finset.exists_min_image (pre x) (fun v => (pre v).card) ⟨x,xin⟩
  obtain ⟨ys,yx⟩ := mem_filter.mp hy
  refine ⟨y,ys,yx,?_⟩
  intro z zs zy
  by_contra yz
  have zin : z ∈ pre x := mem_filter.mpr ⟨zs,trans _ _ _ zy yx⟩
  have small : pre z ⊂ pre y := by
    constructor
    · intro w hw
      obtain ⟨ws,wz⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨ws,trans _ _ _ wz zy⟩
    intro back
    have yy : y ∈ pre y := mem_filter.mpr ⟨ys,self _⟩
    exact yz (mem_filter.mp (back yy)).2
  exact (not_lt.mpr (minimal z zin)) (card_lt_card small)

section Numeric
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem expected_mono {I : Type} (S : Finset I) (p x y : I → R)
    (nonneg : ∀ i ∈ S, 0 ≤ p i) (dom : ∀ i ∈ S, x i ≤ y i) (c : R) :
    c+(∑ i ∈ S, p i*x i) ≤ c+(∑ i ∈ S, p i*y i) :=
  add_le_add_right (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (dom i hi) (nonneg i hi))) _

theorem separated {I : Type} (S : Finset I) (w p g : I → R)
    (nn : ∀ i ∈ S, 0 ≤ w i)
    (unit : ∑ i ∈ S, w i = 1)
    (price : ∀ i ∈ S, 56*g i ≤ 9*p i+3/2) :
    56*(∑ i ∈ S, w i*g i) ≤ 9*(∑ i ∈ S, w i*p i)+3/2 := by
  have h := sum_le_sum (s:=S) fun i hi =>
    mul_le_mul_of_nonneg_left (price i hi) (nn i hi)
  simp only [mul_add,←sum_mul,sum_add_distrib] at h
  rw [unit] at h
  have h1 : ∑ i ∈ S, w i*(56*g i) = 56*∑ i ∈ S, w i*g i :=
    sum_congr_reorder 56 g
  have h2 : ∑ i ∈ S, w i*(9*p i) = 9*∑ i ∈ S, w i*p i :=
    sum_congr_reorder 9 p
  linarith
where
  sum_congr_reorder (k : R) (f : I → R) :
      ∑ i ∈ S, w i*(k*f i) = k*∑ i ∈ S, w i*f i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
end Numeric

-- A genuinely shared update means the same address and receipt routing
-- for every visit to one name. The public clock is fixed in these lemmas.
section Width
variable {I J K : Type} [Fintype I] [Fintype J]

theorem reserve (f : J → K) (bound : Fintype.card J < Fintype.card I) :
    ∃ (u : I → Option K) (put : J → I) (stop : I),
      u stop = none ∧ ∀ j, u (put j) = some (f j) := by
  classical
  have le : Fintype.card (Option J) ≤ Fintype.card I := by
    rw [Fintype.card_option]
    exact bound
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let inv := Function.invFun e
  have hi : Function.LeftInverse inv e := Function.leftInverse_invFun e.injective
  refine ⟨fun i => Option.map f (inv i),fun j => e (some j), e none, ?_,?_⟩
  · exact congrArg (Option.map f) (hi none)
  intro j
  exact congrArg (Option.map f) (hi (some j))

theorem count_actions (u : I → Option K) (f : J → K) (inj : Function.Injective f)
    (raw : ∀ j, ∃ i, u i = some (f j)) (idle : ∃ i, u i = none) :
    Fintype.card J + 1 ≤ Fintype.card I := by
  let put : Option J → I := fun x =>
    match x with
    | none => Classical.choose idle
    | some j => Classical.choose (raw j)
  have h : ∀ x, u (put x) = Option.map f x := by
    intro x
    cases x with
    | none => exact Classical.choose_spec idle
    | some j => exact Classical.choose_spec (raw j)
  have mono : Function.Injective put := by
    intro x y eq
    have z := (h x).symm.trans ((congrArg u eq).trans (h y))
    cases x <;> cases y <;> simp_all only [Option.map_none,Option.map_some,
      reduceCtorEq,Option.some.injEq,inj.eq_iff]
  have fin := Fintype.card_le_of_injective put mono
  rwa [Fintype.card_option] at fin

-- A local gate forcing two paid updates cannot also offer a stop.
theorem both_no_stop (u : Bool → Option Bool)
    (exists0 : ∃ i, u i = some false)
    (exists1 : ∃ i, u i = some true) :
    ¬ ∃ i, u i = none := by
  intro exists2
  have h := count_actions u id Function.injective_id (by
     intro i; cases i
     · exact exists0
     · exact exists1) exists2
  omega
end Width

section Physical
-- Exact 1/8 Bernoulli weights. B = 2 or 4 selects the weak-pilot prior.
def hot (plus : Bool) : ℕ := if plus then 7 else 1
def cold (B : ℕ) (plus : Bool) : ℕ := if plus then B-1 else B+1
def err (truth : ℕ) (report : Bool) : ℕ := if report then 8-truth else truth

theorem cancel :
    ∀ b : Bool, hot b+3*cold 2 b = 10 ∧ hot b+3*cold 4 b = 16 := by decide

theorem positive :
    ∀ b : Bool, 0 < hot b ∧ hot b < 8 ∧ 0 < cold 2 b ∧ cold 2 b < 8 ∧
         0 < cold 4 b ∧ cold 4 b < 8 := by decide

theorem truth_tables :
    ∀ z r : Bool, err (hot z) r = (if z == r then 1 else 7) ∧
      err (cold 4 z) r = (if z == r then 5 else 3) ∧
      err (cold 2 z) r ≥ err (cold 2 z) false ∧
      (err (cold 2 z) r = err (cold 2 z) false ↔ r = false) := by decide

theorem strict_report {Z : Type} [Fintype Z] (mask got : Z → Bool)
    (minimal : (∑ z, err (hot (mask z)) (got z)) ≤ Fintype.card Z) : got = mask := by
  funext v
  have sum : (∑ z : Z, 1) ≤ ∑ z, err (hot (mask z)) (got z) := by
    apply sum_le_sum
    intro z _
    rw [(truth_tables _ _).1]
    split <;> omega
  have eq : (∑ z : Z, 1) = ∑ z, err (hot (mask z)) (got z) :=
    le_antisymm sum (by simpa using minimal)
  have eq' := (sum_eq_sum_iff_of_le (s:=univ)
    (f:=fun _ : Z => 1) (g:=fun z => err (hot (mask z)) (got z))
    (fun z _ => by rw [(truth_tables _ _).1]; split <;> omega)).mp eq v (mem_univ v)
  cases hg : got v <;> cases hm : mask v <;> simp [hg,hm,hot,err] at eq' ⊢

-- The lower cost model. Gain is scaled by 64, acquisition by 8.
-- f and u count useful (strong,weak) cells, not names.
theorem envelope {f u g c : ℤ} (nf : 0 ≤ f) (nu : 0 ≤ u)
    (hf : f ≤ 2) (hu : u ≤ 2)
    (cost : f+3*u ≤ c) (gain : g ≤ 3*(f+u)) :
    g ≤ 3*c ∧ g ≤ 4+c := by omega

theorem oriented_envelope {f u g c : ℤ} (nf : 0 ≤ f) (nu : 0 ≤ u)
    (hf : f ≤ 2) (hu : u ≤ 2)
    (cost : f+3*u ≤ c) (gain : g ≤ 3*(f+u))
    (split : c=8 ∨ (f≤1 ∧ u≤1)) :
    7*g ≤ 9*c+12 ∧ (c ≤ 2 → g ≤ 3) := by omega

theorem prices :
    (32-3*2:ℕ) = 26 ∧ (6*3+12 : ℕ) = 30 ∧
    (6*1+8 : ℕ) = 14 ∧ (7*3 : ℕ) = 9*1+12 ∧
    (7*12 : ℕ) = 9*8+12 ∧ (32*7-30:ℕ) = 2*97 ∧ (13*7:ℕ) < 97 ∧ 2*97 < 29*7 := by decide
end Physical

-- The above lower-bound geometry is meaningful for arbitrarily many
-- labels. Local dominance for a rare informative query uses only a tally
-- of good-positive and bad-positive answers, not a list of all policies.
def prior_err (r : Bool) : ℕ := if r then 11 else 5

theorem keep_positive :
    ∀ z r : Bool, err (hot z) (z && r) ≤ err (hot z) r ∧
      prior_err (z && r) ≤ prior_err r ∧ prior_err false ≤ prior_err r := by decide

theorem cold_no_benefit {Z : Type} [Fintype Z] (mask got : Z → Bool) :
    (∑ z, err (cold 2 (mask z)) false) ≤ ∑ z, err (cold 2 (mask z)) (got z) :=
  sum_le_sum fun z _ => (truth_tables (mask z) (got z)).2.2.1

theorem component_bound {weak strong n : ℕ} (positive : 0 < n)
    (lo : 2*n ≤ weak) (hi : n ≤ strong) (sharp : 3*weak+strong ≤ 7*n) :
    strong = n ∧ weak = 2*n ∧ strong < 4*n := by omega

-- With a quarter of a purchase available per request, buying the hot
-- pilot necessarily leaves the three-quarter branch unpurchased.
theorem pilot_fee (coldBuy : Bool) (cap : (if coldBuy then 3 else 0)+1 ≤ (1:ℕ)) :
    coldBuy = false := by
  cases coldBuy <;> simp_all

theorem incompatible {S I Z : Type} [Fintype S] [Fintype I] [Fintype Z] [Nonempty S]
    (mask : S → Z → Bool) (inj : Function.Injective mask)
    (u : I → Option (Z → Bool)) (hotSlot coldSlot : S → I) (got : S → Z → Bool)
    (exactHot : ∀ s, u (hotSlot s) = some (got s))
    (peak : ∀ s, (∑ z, err (hot (mask s z)) (got s z)) ≤ Fintype.card Z)
    (idle : ∀ s, u (coldSlot s) = none) :
    Fintype.card S + 1 ≤ Fintype.card I := by
  have eq : ∀ s, got s = mask s := fun s => strict_report _ _ (peak s)
  apply count_actions u mask inj
  · intro s
    exact ⟨hotSlot s,by rw [exactHot,eq]⟩
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  exact ⟨coldSlot s,idle s⟩

-- A family of n different balanced masks: H_i is a singleton on the
-- left, and its complement on the right.  A common alphabet is n x Bool.
def signMask {S : Type} [DecidableEq S] (i : S) (z : S × Bool) : Bool :=
  (decide (i = z.1)) ^^ z.2

theorem mask_pair {S : Type} [DecidableEq S] (i j : S) :
    signMask i (j,false) ≠ signMask i (j,true) := by
  simp [signMask]

theorem mask_injective (S : Type) [DecidableEq S] :
    Function.Injective (signMask (S:=S)) := by
  intro i j eq
  have t := congrFun eq (i,false)
  simpa [signMask, eq_comm] using t.symm

-- The b = 1/4 experiment, with the final two-name readout compressed
-- into each program. Every paid intermediate name has just one program.
-- This is an exact reduction for width >= 2 with unconstrained rewrites.
inductive Job (Z : Type) where
  | stop (answer : Bool)
  | buy (lookup : Z → Bool)

structure Device (S I Z : Type) where
  addr : I → S
  put : I → Bool → I
  job : I → Job Z

section Coding
variable {S I J Z : Type}

def say (j : Job Z) : Z → Bool := match j with
  | .stop b => fun _ => b
  | .buy h => h

def mark (j : Job Z) : Option (Z → Bool) := match j with
  | .stop _ => none
  | .buy h => some h

def fee (j : Job Z) : ℕ := match j with
  | .stop _ => 0
  | .buy _ => 1

def rotate (e : Z ≃ Z) (j : Job Z) : Job Z := match j with
  | .stop b => .stop b
  | .buy h => .buy (h ∘ e)

variable [Fintype Z] [DecidableEq S]

-- Denominator 16 times |Z|. A wrong address makes the target
-- independent of both observed values, with prior 5/16.
def loss (m : S → Z → Bool) (s a : S) (y : Bool) (j : Job Z) : ℕ :=
  ∑ z, if s = a then
    2 * err (if y then hot (m a z) else cold 2 (m a z)) (say j z)
    else prior_err (say j z)

def score (m : S → Z → Bool) (d : Device S I Z) (i : I) (s : S) : ℕ :=
  3 * loss m s (d.addr i) false (d.job (d.put i false)) +
      loss m s (d.addr i) true (d.job (d.put i true))

def spend (d : Device S I Z) (i : I) : ℕ :=
  3 * fee (d.job (d.put i false)) + fee (d.job (d.put i true))

theorem rotated (m n : S → Z → Bool) (s a : S) (y : Bool) (j : Job Z)
    (e : Z ≃ Z) (he : ∀ z, n a z = m a (e z)) :
    loss n s a y (rotate e j) = loss m s a y j := by
  unfold loss
  refine Fintype.sum_equiv e _ _ (fun z => ?_)
  have h : say (rotate e j) z = say j (e z) := by cases j <;> rfl
  rw [h,he]

theorem cold_fallback (m n : S → Z → Bool) (s a : S) (j : Job Z)
    (e : Z ≃ Z) (he : ∀ z, n a z = m a (e z)) :
    loss n s a false (.stop false) ≤ loss m s a false j := by
  rw [←rotated m n s a false j e he]
  apply sum_le_sum
  intro z _
  by_cases eq : s = a
  · simp only [eq,ite_true,Bool.false_eq_true,ite_false,say]
    exact Nat.mul_le_mul_left _ (truth_tables _ _).2.2.1
  simp only [eq,ite_false,say]
  exact (keep_positive false _).2.2

-- All smaller simultaneous tests, including every hidden-state
-- component, are dominated by a single destination implementation.
theorem proper_transfer [Fintype I] [Fintype J] (m n : S → Z → Bool)
    (p : S → Z ≃ Z) (he : ∀ a z, n a z = m a (p a z))
    (width : Fintype.card J < Fintype.card I) (d : Device S I Z) (w : J → I) :
    ∃ (d' : Device S I Z) (w' : J → I), ∀ j,
      spend d' (w' j) ≤ spend d (w j) ∧ ∀ s,
      score n d' (w' j) s ≤ score m d (w j) s := by
  classical
  have le : Fintype.card (Option J) ≤ Fintype.card I := by
    rw [Fintype.card_option]
    exact width
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let inv := Function.invFun e
  have hi : Function.LeftInverse inv e := Function.leftInverse_invFun e.injective
  let d' : Device S I Z := {
    addr := fun i => d.addr (Option.elim (inv i) i w)
    put := fun i y => if y then i else e none
    job := fun i => Option.elim (inv i) (.stop false)
      (fun j => rotate (p (d.addr (w j))) (d.job (d.put (w j) true))) }
  refine ⟨d', fun j => e (some j), ?_⟩
  intro j
  have js : d'.job (d'.put (e (some j)) false) = .stop false := by
    simp [d',hi none]
  have jh : d'.job (d'.put (e (some j)) true) =
      rotate (p (d.addr (w j))) (d.job (d.put (w j) true)) := by
    simp [d',hi (some j)]
  have ja : d'.addr (e (some j)) = d.addr (w j) := by
    simp [d',hi (some j)]
  constructor
  · unfold spend
    rw [js,jh]
    have coin : ∀ (a : S) (g : Job Z), fee (rotate (p a) g) = fee g := by
      intro a g; cases g <;> rfl
    rw [coin]
    simp [fee]
  intro s
  unfold score
  rw [js,jh,ja,rotated m n _ _ _ _ _ (he _)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 (cold_fallback m n _ _ _ _ (he _))) _

theorem wrong_address (m : S → Z → Bool) (s a : S) (y : Bool) (j : Job Z)
    (neq : s ≠ a) : 5 * Fintype.card Z ≤ loss m s a y j := by
  have h : (∑ _ : Z, 5) ≤ loss m s a y j := by
    apply sum_le_sum
    intro z _
    simp only [neq,ite_false]
    exact (keep_positive false _).2.2
  simpa [Nat.mul_comm] using h

theorem minimum_hot (m : Z → Bool) (j : Job Z) :
    Fintype.card Z ≤ ∑ z, err (hot (m z)) (say j z) := by
  have h : (∑ _ : Z, 1) ≤ ∑ z, err (hot (m z)) (say j z) := by
    apply sum_le_sum
    intro z _
    rw [(truth_tables _ _).1]
    split <;> omega
  simpa using h

theorem force_hot [Nonempty Z] (m : S → Z → Bool)
    (bal : ∀ a, (∑ z, err (cold 2 (m a z)) false) = 2*Fintype.card Z)
    (vary : ∀ a b, ∃ z, m a z ≠ b)
    (d : Device S I Z) (i : I) (s : S)
    (score_cap : score m d i s ≤ 14 * Fintype.card Z)
    :
    d.addr i = s ∧ mark (d.job (d.put i true)) = some (m s) ∧
    14 * Fintype.card Z ≤ score m d i s ∧ 1 ≤ spend d i := by
  have pos : 0 < Fintype.card Z := Fintype.card_pos
  unfold score at score_cap
  have same : d.addr i = s := by
    by_contra bad
    have f := wrong_address m s _ false (d.job (d.put i false)) (Ne.symm bad)
    have t := wrong_address m s _ true (d.job (d.put i true)) (Ne.symm bad)
    omega
  rw [same] at score_cap
  simp only [loss,ite_true,Bool.false_eq_true,ite_false,←mul_sum] at score_cap
  have lo := cold_no_benefit (m s) (say (d.job (d.put i false)))
  rw [bal s] at lo
  have hi := minimum_hot (m s) (d.job (d.put i true))
  have hh : (∑ z, err (hot (m s z)) (say (d.job (d.put i true)) z)) ≤
            Fintype.card Z := by omega
  have eq := strict_report (m s) _ hh
  have gate : mark (d.job (d.put i true)) = some (m s) := by
    cases e : d.job (d.put i true) with
    | stop b =>
      obtain ⟨z,hz⟩ := vary s b
      rw [e] at eq
      exact False.elim (hz (congrFun eq.symm z))
    | buy h =>
      rw [e] at eq
      exact congrArg some eq
  refine ⟨same,gate,?_,?_⟩
  · unfold score
    rw [same]
    simp only [loss,ite_true,Bool.false_eq_true,ite_false,←mul_sum]
    omega
  unfold spend
  cases e : d.job (d.put i true) with
  | stop b => rw [e] at gate; cases gate
  | buy h => simp [fee]

theorem force_program [Nonempty Z] (m : S → Z → Bool)
    (bal : ∀ a, (∑ z, err (cold 2 (m a z)) false) = 2*Fintype.card Z)
    (vary : ∀ a b, ∃ z, m a z ≠ b)
    (d : Device S I Z) (i : I) (s : S)
    (score_cap : score m d i s ≤ 14 * Fintype.card Z)
    (fee_cap : spend d i ≤ 1) :
    d.addr i = s ∧ mark (d.job (d.put i true)) = some (m s) ∧
    mark (d.job (d.put i false)) = none := by
  have force := force_hot m bal vary d i s score_cap
  refine ⟨force.1,force.2.1,?_⟩
  unfold spend at fee_cap
  cases e : d.job (d.put i false) with
  | stop b => rfl
  | buy h =>
    rw [e] at fee_cap
    simp only [fee] at fee_cap
    omega

theorem sharp_width [Nonempty Z] [Fintype S] [Fintype I] [Nonempty S]
    (m : S → Z → Bool) (inj : Function.Injective m)
    (bal : ∀ a, (∑ z, err (cold 2 (m a z)) false) = 2*Fintype.card Z)
    (vary : ∀ a b, ∃ z, m a z ≠ b)
    (d : Device S I Z) (w : S → I)
    (succeeds : ∀ s, score m d (w s) s ≤ 14 * Fintype.card Z ∧ spend d (w s) ≤ 1) :
    Fintype.card S + 1 ≤ Fintype.card I := by
  have force (s : S) := force_program m bal vary d (w s) s (succeeds s).1 (succeeds s).2
  apply count_actions (fun i => mark (d.job i)) m inj
  · exact fun s => ⟨d.put (w s) true,(force s).2.1⟩
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  exact ⟨d.put (w s) false,(force s).2.2⟩


-- Upper witness: n first addresses but only |J| distinct responses.
theorem attain [Fintype I] [Fintype S] [Fintype J] [Nonempty S]
    (mask : J → Z → Bool) (key : S → J)
    (bal : ∀ j, (∑ z, err (cold 2 (mask j z)) false) = 2*Fintype.card Z)
    (addresses : Fintype.card S ≤ Fintype.card I)
    (room : Fintype.card J < Fintype.card I) :
    ∃ (d : Device S I Z) (w : S → I), ∀ s,
      score (mask ∘ key) d (w s) s = 14*Fintype.card Z ∧ spend d (w s) = 1 := by
  classical
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le addresses
  let inv := Function.invFun w
  have hi : Function.LeftInverse inv w := Function.leftInverse_invFun w.injective
  obtain ⟨u,put,stop,hs,hb⟩ := reserve mask room
  let d : Device S I Z := {
    addr := inv
    put := fun i y => if y then put (key (inv i)) else stop
    job := fun i => Option.elim (u i) (.stop false) Job.buy }
  refine ⟨d,w,?_⟩
  intro s
  have hot_eq :
      (∑ z, err (hot (mask (key s) z)) (mask (key s) z)) = Fintype.card Z := by
    simp [(truth_tables _ _).1]
  have wg : d.job (d.put (w s) false) = .stop false := by simp [d,hs]
  have hg : d.job (d.put (w s) true) = .buy (mask (key s)) := by simp [d,hi s,hb]
  have ad : d.addr (w s) = s := hi s
  constructor
  · unfold score
    rw [wg,hg,ad]
    simp only [loss,Function.comp_apply,ite_true,Bool.false_eq_true,ite_false,say,←mul_sum]
    rw [bal,hot_eq]
    omega
  unfold spend
  rw [wg,hg]
  rfl

end Coding

section Family
variable {S : Type} [DecidableEq S]

def twist (a b : S) : S × Bool ≃ S × Bool where
  toFun z := (z.1,((decide (a = z.1)) ^^ (decide (b = z.1))) ^^ z.2)
  invFun z := (z.1,((decide (a = z.1)) ^^ (decide (b = z.1))) ^^ z.2)
  left_inv := by
    rintro ⟨i,c⟩
    by_cases e : a = i <;> by_cases f : b = i <;> cases c <;> simp [e,f]
  right_inv := by
    rintro ⟨i,c⟩
    by_cases e : a = i <;> by_cases f : b = i <;> cases c <;> simp [e,f]

theorem interlace (a b : S) (z : S × Bool) :
    signMask b z = signMask a (twist a b z) := by
  rcases z with ⟨i,c⟩
  by_cases e : a = i <;> by_cases f : b = i <;> cases c <;> simp [signMask,twist,e,f]

theorem nonconstant (a : S) (b : Bool) : ∃ z, signMask a z ≠ b := by
  refine ⟨(a,b),?_⟩
  cases b <;> simp [signMask]

theorem balanced [Fintype S] (a : S) :
    (∑ z, err (cold 2 (signMask a z)) false) = 2*Fintype.card (S × Bool) := by
  let flip : S × Bool ≃ S × Bool :=
    { toFun := fun z => (z.1,!z.2)
      invFun := fun z => (z.1,!z.2)
      left_inv := by simp [Function.LeftInverse]
      right_inv := by simp [Function.RightInverse,Function.LeftInverse] }
  let F (z : S × Bool) := err (cold 2 (signMask a z)) false
  have h : (∑ z, (F z + F (flip z))) = ∑ _z : S × Bool, 4 := by
    apply sum_congr rfl
    rintro ⟨i,c⟩ _
    by_cases eq : a = i <;> cases c <;> simp [flip,F,signMask,cold,err,eq]
  rw [sum_add_distrib,Equiv.sum_comp] at h
  simp at h
  change (∑ z, F z) = _
  rw [Fintype.card_prod,Fintype.card_bool]
  omega
end Family

-- Metric form of the obstruction. The following sums are unnormalized:
-- one mismatch in a hot response costs twelve units in score (64 |Z|).
section Metric
variable {S I Z : Type} [Fintype Z] [DecidableEq S]

def off (a b : Bool) : ℕ := if a = b then 0 else 1
def delta (x y : Z → Bool) : ℕ := ∑ z, off (x z) (y z)

theorem point_cost :
    ∀ a b h c : Bool,
      6*err (cold 2 a) false + 2 + 12 * (off a h + off false c) ≤
      6*err (cold 2 a) c + 2*err (hot a) h ∧
      off a b ≤ off a h + off b h := by decide

theorem triangle (x y z : Z → Bool) :
    delta x y ≤ delta x z + delta y z := by
  unfold delta
  rw [←sum_add_distrib]
  exact sum_le_sum (fun i _ => (point_cost (x i) (y i) (z i) false).2)

theorem loss_gap (m : S → Z → Bool) (s : S)
    (bal : (∑ z, err (cold 2 (m s z)) false) = 2*Fintype.card Z)
    (d : Device S I Z) (i : I) (same : d.addr i = s) :
    14 * Fintype.card Z + 12 * (delta (m s) (say (d.job (d.put i true))) +
      delta (fun _ => false) (say (d.job (d.put i false)))) ≤ score m d i s := by
  have h := sum_le_sum (s := (univ : Finset Z)) fun z _ =>
    (point_cost (m s z) false (say (d.job (d.put i true)) z)
      (say (d.job (d.put i false)) z)).1
  simp only [sum_add_distrib,←mul_sum,bal] at h
  have h2 : (∑ _ : Z, 2) = Fintype.card Z * 2 := by simp
  rw [h2] at h
  unfold score delta
  rw [same]
  simp only [loss,ite_true,Bool.false_eq_true,ite_false,←mul_sum]
  omega

theorem one_le {T : Type} [Fintype T] (f : T → ℕ) (a : T) :
    f a ≤ ∑ t, f t :=
  single_le_sum (fun i _ => Nat.zero_le (f i)) (mem_univ a)

theorem pair_le {T : Type} [Fintype T] (f : T → ℕ) {a b : T} (neq : a ≠ b) :
    f a + f b ≤ ∑ t, f t := by
  classical
  have h := sum_le_sum_of_subset_of_nonneg (f:=f)
    (subset_univ ({a,b}:Finset T)) (fun i _ _ => Nat.zero_le (f i))
  simpa [neq] using h

-- The cold call can share a name with a hot call but then they share
-- their entire printed Boolean function, including at equal indices.
theorem packing [Fintype S] [Fintype I] [Nonempty S]
    (m : S → Z → Bool) (gap : ℕ)
    (sep : ∀ a b, a ≠ b → gap ≤ delta (m a) (m b))
    (away : ∀ a, gap ≤ delta (m a) (fun _ => false))
    (h c : S → I) (v : I → Z → Bool) (cap : Fintype.card I ≤ Fintype.card S) :
    gap ≤ ∑ s, (delta (m s) (v (h s)) + delta (fun _ => false) (v (c s))) := by
  let H := fun s => delta (m s) (v (h s))
  let C := fun s => delta (fun _ => false) (v (c s))
  change gap ≤ ∑ s, (H s + C s)
  rw [sum_add_distrib]
  by_contra small
  have inj : Function.Injective h := by
    intro a b eq
    by_contra bad
    have q := le_trans (sep a b bad) (triangle _ _ (v (h a)))
    have j : gap ≤ H a + H b := by
      unfold H
      rwa [←eq]
    have u := pair_le H bad
    omega
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  have free (a : S) : h a ≠ c s := by
    intro eq
    have q := le_trans (away a) (triangle _ _ (v (h a)))
    have j : gap ≤ H a + C s := by
      unfold H C
      rwa [←eq]
    have u := one_le H a
    have w := one_le C s
    omega
  let emb := fun i : Option S => Option.elim i (c s) h
  have mono : Function.Injective emb := by
    intro i j eq
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some a => exact False.elim (free a eq.symm)
    | some a =>
      cases j with
      | none => exact False.elim (free a eq)
      | some b => exact congrArg some (inj eq)
  have big := Fintype.card_le_of_injective emb mono
  rw [Fintype.card_option] at big
  omega

theorem global_gap [Fintype S] [Fintype I] [Nonempty S]
    (m : S → Z → Bool)
    (bal : ∀ a, (∑ z, err (cold 2 (m a z)) false) = 2*Fintype.card Z)
    (gap : ℕ) (small : 2*gap ≤ Fintype.card Z)
    (sep : ∀ a b, a ≠ b → gap ≤ delta (m a) (m b))
    (away : ∀ a, gap ≤ delta (m a) (fun _ => false))
    (d : Device S I Z) (w : S → I) (cap : Fintype.card I ≤ Fintype.card S) :
    12 * gap ≤ ∑ s, (score m d (w s) s - 14*Fintype.card Z) := by
  by_cases same : ∀ s, d.addr (w s) = s
  · have p := packing m gap sep away (fun s => d.put (w s) true)
      (fun s => d.put (w s) false) (fun i => say (d.job i)) cap
    have g := Nat.mul_le_mul_left 12 p
    rw [mul_sum] at g
    apply g.trans
    apply sum_le_sum
    intro s _
    have h := loss_gap m s (bal s) d (w s) (same s)
    omega
  obtain ⟨s,bad⟩ := not_forall.mp same
  apply le_trans _ (one_le (fun x => score m d (w x) x - 14*Fintype.card Z) s)
  unfold score
  have f := wrong_address m s _ false (d.job (d.put (w s) false)) (Ne.symm bad)
  have t := wrong_address m s _ true (d.job (d.put (w s) true)) (Ne.symm bad)
  omega

-- A skipped hot purchase costs half a balanced row, regardless of
-- whether the readout answers zero or one and of how fees are allocated.
theorem skipped (m : S → Z → Bool) (s : S)
    (bal : (∑ z, err (cold 2 (m s z)) false) = 2*Fintype.card Z)
    (away : ∀ b : Bool, Fintype.card Z ≤ 2*delta (m s) (fun _ => b))
    (d : Device S I Z) (i : I) (skip : fee (d.job (d.put i true)) = 0) :
    6*Fintype.card Z ≤ score m d i s - 14*Fintype.card Z := by
  by_cases addr : d.addr i = s
  · have h := loss_gap m s bal d i addr
    cases e : d.job (d.put i true) with
    | stop b =>
      rw [e] at h
      simp only [say] at h
      have u := away b
      omega
    | buy a => rw [e] at skip; cases skip
  unfold score
  have f := wrong_address m s _ false (d.job (d.put i false)) (Ne.symm addr)
  have t := wrong_address m s _ true (d.job (d.put i true)) (Ne.symm addr)
  omega

theorem tally [Fintype S] (m : S → Z → Bool)
    (bal : ∀ a, (∑ z, err (cold 2 (m a z)) false) = 2*Fintype.card Z)
    (away : ∀ s (b : Bool), Fintype.card Z ≤ 2*delta (m s) (fun _ => b))
    (d : Device S I Z) (w : S → I) :
    let k := ∑ s, fee (d.job (d.put (w s) true))
    k ≤ Fintype.card S ∧ k ≤ (∑ s, spend d (w s)) ∧
    6*Fintype.card Z * (Fintype.card S - k) ≤
      ∑ s, (score m d (w s) s - 14*Fintype.card Z) := by
  let f := fun s => fee (d.job (d.put (w s) true))
  have small (s : S) : f s ≤ 1 := by
    unfold f
    cases d.job (d.put (w s) true) <;> simp [fee]
  have hh : (∑ s, (1-f s)) + (∑ s, f s) = Fintype.card S := by
    rw [←sum_add_distrib]
    simp [Nat.sub_add_cancel (small _)]
  refine ⟨?_,?_,?_⟩
  · change (∑ s, f s) ≤ _
    omega
  · apply sum_le_sum
    intro s _
    unfold spend
    omega
  have eq : Fintype.card S - (∑ s, f s) = ∑ s, (1 - f s) := by omega
  change 6*Fintype.card Z * (Fintype.card S - ∑ s, f s) ≤ _
  rw [eq,mul_sum]
  apply sum_le_sum
  intro s _
  by_cases h : f s = 0
  · rw [h,Nat.sub_zero,Nat.mul_one]
    exact skipped m s (bal s) (away s) d (w s) h
  have z : f s = 1 := by have up := small s; omega
  simp [z]

-- Line segment for the public-mixture lower bound when the integer
-- number k of hot purchases may vary with the public draw.
theorem interpolation {n k L d E : ℕ} (cap : k ≤ n) (half : 2*d ≤ L)
    (geo : 12*d ≤ E) (tally : 6*L*(n-k) ≤ E) :
    12*d + (6*L-12*d)*(n-k) ≤ E := by
  have scale : 12*d ≤ 6*L := by omega
  by_cases eq : k = n
  · simpa [eq] using geo
  have t : 1 ≤ n-k := by omega
  have hh := Nat.mul_le_mul_left (12*d) t
  rw [Nat.mul_one] at hh
  rw [Nat.sub_mul]
  have tt := Nat.mul_le_mul_right (n-k) scale
  omega

end Metric

-- Soft replacement with a free uniform draw among the omitted slots.
-- p t is one particular entry/component of the expected response when
-- slot t is omitted. Divide the whole bound by |I| to form the average.
theorem omission {I R : Type} [Fintype I] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (i : I) (p : I → R) (v : R) (rest : ∀ t, t ≠ i → p t ≤ v) (missed : p i ≤ 1) :
    (∑ t, p t) ≤ (∑ _t : I, v) + (1 - v) := by
  classical
  have h : (∑ t, p t) ≤ ∑ t, (v + if t = i then 1 - v else 0) := by
    apply sum_le_sum
    intro t _
    by_cases h : t = i
    · simp only [h,ite_true]
      linarith
    simpa [h] using rest t h
  simpa [sum_add_distrib] using h
end Shared
end

#print axioms Shared.fits_self
#print axioms Shared.writer_iff
#print axioms Shared.fits_trans
#print axioms Shared.transfer
#print axioms Shared.contexts
#print axioms Shared.witness
#print axioms Shared.cone
#print axioms Shared.canonical
#print axioms Shared.local_witness
#print axioms Shared.replace_one
#print axioms Shared.compose
#print axioms Shared.row_prune
#print axioms Shared.keep_min
#print axioms Shared.expected_mono
#print axioms Shared.separated
#print axioms Shared.reserve
#print axioms Shared.count_actions
#print axioms Shared.both_no_stop
#print axioms Shared.cancel
#print axioms Shared.positive
#print axioms Shared.truth_tables
#print axioms Shared.strict_report
#print axioms Shared.envelope
#print axioms Shared.oriented_envelope
#print axioms Shared.prices
#print axioms Shared.keep_positive
#print axioms Shared.cold_no_benefit
#print axioms Shared.component_bound
#print axioms Shared.pilot_fee
#print axioms Shared.incompatible
#print axioms Shared.mask_pair
#print axioms Shared.mask_injective
#print axioms Shared.rotated
#print axioms Shared.cold_fallback
#print axioms Shared.proper_transfer
#print axioms Shared.wrong_address
#print axioms Shared.minimum_hot
#print axioms Shared.force_hot
#print axioms Shared.force_program
#print axioms Shared.sharp_width
#print axioms Shared.attain
#print axioms Shared.interlace
#print axioms Shared.nonconstant
#print axioms Shared.balanced
#print axioms Shared.point_cost
#print axioms Shared.triangle
#print axioms Shared.loss_gap
#print axioms Shared.one_le
#print axioms Shared.pair_le
#print axioms Shared.packing
#print axioms Shared.global_gap
#print axioms Shared.skipped
#print axioms Shared.tally
#print axioms Shared.interpolation
#print axioms Shared.omission
