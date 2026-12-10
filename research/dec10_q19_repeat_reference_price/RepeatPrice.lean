import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Group.Basic

namespace RepeatPrice

structure Count where
  e : ℕ
  s : ℕ
  d : ℕ
  deriving DecidableEq, Repr

def plus (a b : Count) : Count := ⟨a.e+b.e,a.s+b.s,a.d+b.d⟩
def dom (a b : Count) : Bool := a.e ≤ b.e && a.s ≤ b.s && a.d ≤ b.d

abbrev W := Fin 4
abbrev F := Fin 16
abbrev Act := Fin 9

def src (q : Bool) (w : W) : Bool := w.val.testBit (if q then 0 else 1)
def bit (f : F) (w : W) : Bool := f.val.testBit w.val

/-- 0=skip, 1=read X, 2=read Y. Two trits choose separately for the two old messages. -/
def action (f : F) (a : Act) (w : W) : ℕ :=
  if bit f w then a.val / 3 else a.val % 3

def hist (f : F) (a : Act) (w : W) : ℕ :=
  (if bit f w then 3 else 0) +
    if action f a w = 0 then 0
    else if src (action f a w = 2) w then 2 else 1

def worlds : List W := List.finRange 4

def lacks {T : Type*} [BEq T] (key : W → T) (q : Bool) (w : W) : Bool :=
  worlds.any (fun v => (key v == key w) && (src q v != src q w))

def tagOK (f : F) (q : Bool) (a : Act) : Bool :=
  worlds.all (fun w => !lacks (hist f a) q w)

def updateOK (f : F) (a : Act) (g : F) : Bool :=
  worlds.all (fun w => worlds.all (fun v => (hist f a w != hist f a v) || (bit g w == bit g v)))

def v11 (f : F) (q : Bool) (a : Act) (g : F) : Count :=
  ⟨worlds.countP (fun w => action f a w != 0),
    worlds.countP (lacks (bit g) q), worlds.countP (lacks (bit g) (!q))⟩

def v12 (f : F) (q : Bool) (a : Act) : Count :=
  ⟨worlds.countP (fun w => action f a w != 0),
    worlds.countP (lacks (hist f a) q), worlds.countP (lacks (hist f a) (!q))⟩

def v21 (q : Bool) (g : F) : Count :=
  ⟨0, worlds.countP (lacks (bit g) q),worlds.countP (lacks (bit g) (!q))⟩

def isStored (f : F) (q : Bool) : Bool :=
  if q then f.val == 5 || f.val == 10 else f.val == 3 || f.val == 12

def cls11 (f : F) (q : Bool) : List Count :=
  if f.val == 0 || f.val == 15 then [⟨4,0,4⟩]
  else if f.val == 6 || f.val == 9 then [⟨4,0,4⟩,⟨4,3,3⟩,⟨4,4,0⟩]
  else if isStored f q then [⟨0,0,4⟩,⟨2,3,3⟩,⟨4,4,0⟩]
  else if isStored f (!q) then [⟨4,0,4⟩,⟨4,3,3⟩,⟨4,4,0⟩]
  else [⟨3,0,4⟩,⟨3,3,3⟩]

def cls12 (f : F) (q : Bool) : List Count :=
  if f.val == 0 || f.val == 15 then [⟨4,0,4⟩]
  else if f.val == 6 || f.val == 9 then [⟨4,0,0⟩]
  else if isStored f q then [⟨0,0,4⟩,⟨2,0,2⟩,⟨4,0,0⟩]
  else if isStored f (!q) then [⟨4,0,0⟩]
  else [⟨3,0,2⟩]

def front11 : List Count :=
  [⟨4,0,8⟩,⟨4,3,7⟩,⟨4,4,4⟩,⟨6,7,3⟩,⟨8,8,0⟩]

def front12 : List Count := [⟨4,0,4⟩,⟨6,0,2⟩,⟨8,0,0⟩]
def front21Half : List Count := [⟨0,4,0⟩,⟨0,3,3⟩,⟨0,0,4⟩]

/-- Pure Boolean closed checks of every admissible deterministic plan. -/
def good11 (f : F) (q : Bool) (a : Act) (g : F) : Bool :=
  !(tagOK f q a && updateOK f a g) || (cls11 f q).any (fun p => dom p (v11 f q a g))

def all11 (f : F) (q : Bool) : Bool :=
  (List.finRange 9).all (fun a => (List.finRange 16).all (fun g => good11 f q a g))

def good12 (f : F) (q : Bool) (a : Act) : Bool :=
  !tagOK f q a || (cls12 f q).any (fun p => dom p (v12 f q a))

def all12 (f : F) (q : Bool) : Bool := (List.finRange 9).all (fun a => good12 f q a)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem certify_orbits11 (f : F) (q : Bool) : all11 f q = true := by
  fin_cases f <;> cases q <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem certify_orbits12 (f : F) (q : Bool) : all12 f q = true := by
  fin_cases f <;> cases q <;> decide

def combines (table : F → Bool → List Count) (front : List Count) (f : F) : Bool :=
  (table f false).all (fun x => (table f true).all (fun y => front.any (fun p => dom p (plus x y))))

theorem certify_combine11 (f : F) : combines cls11 front11 f = true := by
  fin_cases f <;> decide

theorem certify_combine12 (f : F) : combines cls12 front12 f = true := by
  fin_cases f <;> decide

theorem certify_21 (q : Bool) (g : F) : front21Half.any (fun p => dom p (v21 q g)) = true := by
  cases q <;> fin_cases g <;> decide

def val (x y z : ℝ) (p : Count) : ℝ := x*p.e+y*p.s+z*p.d

theorem dom_val (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (p q : Count) (h : dom p q = true) : val x y z p ≤ val x y z q := by
  simp [dom] at h
  unfold val
  gcongr
  · exact_mod_cast h.1.1
  · exact_mod_cast h.1.2
  · exact_mod_cast h.2

theorem val_plus (x y z : ℝ) (p q : Count) :
    val x y z (plus p q) = val x y z p + val x y z q := by
  unfold val plus
  push_cast
  ring

def optimum11 (x y z : ℝ) : ℝ := min (4*x+8*z) (min (4*x+4*y+4*z) (8*x+8*y))
def optimum12 (x z : ℝ) : ℝ := min (4*x+4*z) (8*x)
def optimum21 (y z : ℝ) : ℝ := min (8*y) (8*z)

theorem front11_lower (x y z : ℝ) (hy : 0≤y) (_hz : 0≤z) {p : Count}
    (h : p ∈ front11) : optimum11 x y z ≤ val x y z p := by
  have ha : optimum11 x y z ≤ 4*x+8*z := min_le_left _ _
  have hb : optimum11 x y z ≤ 4*x+4*y+4*z := (min_le_right _ _).trans (min_le_left _ _)
  have hc : optimum11 x y z ≤ 8*x+8*y := (min_le_right _ _).trans (min_le_right _ _)
  simp [front11] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [val, Nat.cast_ofNat, Nat.cast_zero] <;>
    linarith

theorem front12_lower (x y z : ℝ) {p : Count}
    (h : p ∈ front12) : optimum12 x z ≤ val x y z p := by
  have ha : optimum12 x z ≤ 4*x+4*z := min_le_left _ _
  have hb : optimum12 x z ≤ 8*x := min_le_right _ _
  simp [front12] at h
  rcases h with rfl | rfl | rfl <;> simp only [val, Nat.cast_ofNat, Nat.cast_zero] <;>
    linarith

theorem front21_half_lower (x y z : ℝ) (_hy : 0≤y) (hz : 0≤z) {p : Count}
    (h : p ∈ front21Half) : optimum21 y z / 2 ≤ val x y z p := by
  have ha : optimum21 y z ≤ 8*y := min_le_left _ _
  have hb : optimum21 y z ≤ 8*z := min_le_right _ _
  simp [front21Half] at h
  rcases h with rfl | rfl | rfl <;> simp only [val, Nat.cast_ofNat, Nat.cast_zero] <;>
    linarith

theorem cover_half11 (f : F) (q : Bool) (a : Act) (g : F)
    (h : tagOK f q a = true) (u : updateOK f a g = true) :
    ∃ v ∈ cls11 f q, dom v (v11 f q a g) = true := by
  have k := List.all_eq_true.mp (certify_orbits11 f q) a (by simp)
  have k := List.all_eq_true.mp k g (by simp)
  exact List.any_eq_true.mp (by simpa [good11, h,u] using k)

theorem cover_half12 (f : F) (q : Bool) (a : Act) (h : tagOK f q a = true) :
    ∃ v ∈ cls12 f q, dom v (v12 f q a) = true := by
  have k := List.all_eq_true.mp (certify_orbits12 f q) a (by simp)
  exact List.any_eq_true.mp (by simpa [good12,h] using k)

theorem combine_count_bound (t : F → Bool → List Count) (front : List Count)
    (f : F) (u v : Count) (hc : combines t front f = true)
    (hu : u ∈ t f false) (hv : v ∈ t f true) :
    ∃ a ∈ front, dom a (plus u v) = true :=
  List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc u hu) v hv)

/-- The original cache is shared by both possible first questions. Their
chosen action tables and post-query write tables may differ freely. -/
theorem all_protocols11 (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (f : F) (a b : Act) (g k : F)
    (h₁ : tagOK f false a = true) (h₂ : tagOK f true b = true)
    (u₁ : updateOK f a g = true) (u₂ : updateOK f b k = true) :
    optimum11 x y z ≤ val x y z (plus (v11 f false a g) (v11 f true b k)) := by
  obtain ⟨l,hl,ld⟩ := cover_half11 f false a g h₁ u₁
  obtain ⟨r,hr,rd⟩ := cover_half11 f true b k h₂ u₂
  obtain ⟨p,hp,pd⟩ := combine_count_bound _ _ f l r (certify_combine11 f) hl hr
  have ia := (front11_lower x y z hy hz hp).trans (dom_val x y z hx hy hz _ _ pd)
  rw [val_plus] at ia ⊢
  exact ia.trans (add_le_add (dom_val x y z hx hy hz _ _ ld) (dom_val x y z hx hy hz _ _ rd))

theorem all_protocols12 (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (f : F) (a b : Act) (h₁ : tagOK f false a = true) (h₂ : tagOK f true b = true) :
    optimum12 x z ≤ val x y z (plus (v12 f false a) (v12 f true b)) := by
  obtain ⟨l,hl,ld⟩ := cover_half12 f false a h₁
  obtain ⟨r,hr,rd⟩ := cover_half12 f true b h₂
  obtain ⟨p,hp,pd⟩ := combine_count_bound _ _ f l r (certify_combine12 f) hl hr
  have ia := (front12_lower x y z hp).trans (dom_val x y z hx hy hz _ _ pd)
  rw [val_plus] at ia ⊢
  exact ia.trans (add_le_add (dom_val x y z hx hy hz _ _ ld) (dom_val x y z hx hy hz _ _ rd))

theorem all_protocols21 (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (g k : F) :
    optimum21 y z ≤ val x y z (plus (v21 false g) (v21 true k)) := by
  obtain ⟨l,hl,ld⟩ := List.any_eq_true.mp (certify_21 false g)
  obtain ⟨r,hr,rd⟩ := List.any_eq_true.mp (certify_21 true k)
  have a := (front21_half_lower x y z hy hz hl).trans (dom_val x y z hx hy hz _ _ ld)
  have b := (front21_half_lower x y z hy hz hr).trans (dom_val x y z hx hy hz _ _ rd)
  rw [val_plus]
  linarith

theorem keep_first :
    tagOK 12 false 0 = true ∧ updateOK 12 0 12 = true ∧
    tagOK 12 true 8 = true ∧ updateOK 12 8 10 = true ∧
    plus (v11 12 false 0 12) (v11 12 true 8 10) = ⟨4,0,8⟩ := by decide

theorem keep_fixed :
    tagOK 12 false 0 = true ∧ updateOK 12 0 12 = true ∧
    tagOK 12 true 8 = true ∧ updateOK 12 8 12 = true ∧
    plus (v11 12 false 0 12) (v11 12 true 8 12) = ⟨4,4,4⟩ := by decide

theorem keep_other :
    tagOK 12 false 8 = true ∧ updateOK 12 8 10 = true ∧
    tagOK 12 true 8 = true ∧ updateOK 12 8 12 = true ∧
    plus (v11 12 false 8 10) (v11 12 true 8 12) = ⟨8,8,0⟩ := by decide

theorem carry2_attains :
    tagOK 12 false 0 = true ∧ tagOK 12 false 8 = true ∧ tagOK 12 true 8 = true ∧
    plus (v12 12 false 0) (v12 12 true 8) = ⟨4,0,4⟩ ∧
    plus (v12 12 false 8) (v12 12 true 8) = ⟨8,0,0⟩ := by decide

theorem pre2_attains :
    plus (v21 false 12) (v21 true 10) = ⟨0,0,8⟩ ∧
    plus (v21 false 10) (v21 true 12) = ⟨0,8,0⟩ := by decide

theorem strict_reversal :
    (optimum11 (2/5) (9/20) (11/20) / 8 = (7/10 : ℝ)) ∧
    (optimum12 (2/5) (11/20) / 8 = (2/5 : ℝ)) ∧
    (optimum21 (9/20) (11/20) / 8 = (9/20 : ℝ)) ∧
    (optimum11 (2/5) (19/20) (1/20) / 8 = (1/4 : ℝ)) ∧
    (optimum12 (2/5) (1/20) / 8 = (9/40 : ℝ)) ∧
    (optimum21 (19/20) (1/20) / 8 = (1/20 : ℝ)) := by
  norm_num [optimum11, optimum12, optimum21, min_def]

def oneTaskCount (f : F) : ℕ :=
  worlds.countP (lacks (bit f) false) + worlds.countP (lacks (bit f) true)

theorem one_task_bound (f : F) : 4 ≤ oneTaskCount f := by
  fin_cases f <;> decide

theorem one_task_attains : oneTaskCount 12 = 4 := by decide

theorem joint_has_same_marginals (r : ℝ) :
    r/2+(1-r)/2 = (1/2 : ℝ) := by ring

theorem carry_wins_open_middle (r : ℝ) (a : (2/5 : ℝ) < r) (b : r < (3/5 : ℝ)) :
    optimum12 (2/5) (1-r) < optimum21 r (1-r) := by
  unfold optimum12 optimum21
  apply lt_min
  · exact (min_le_right _ _).trans_lt (by linarith)
  · exact (min_le_right _ _).trans_lt (by linarith)

theorem before_wins_above (r : ℝ) (h : (3/5 : ℝ) < r) :
    optimum21 r (1-r) < optimum12 (2/5) (1-r) := by
  unfold optimum21 optimum12
  apply lt_min
  · exact (min_le_right _ _).trans_lt (by linarith)
  · exact (min_le_right _ _).trans_lt (by linarith)

theorem before_wins_below (r : ℝ) (h : r < (2/5 : ℝ)) :
    optimum21 r (1-r) < optimum12 (2/5) (1-r) := by
  unfold optimum21 optimum12
  apply lt_min
  · exact (min_le_left _ _).trans_lt (by linarith)
  · exact (min_le_left _ _).trans_lt (by linarith)

def rankCode (g : W → Bool) : F :=
  ⟨(g 0).toNat+2*(g 1).toNat+4*(g 2).toNat+8*(g 3).toNat, by
    have h₀ : (g 0).toNat ≤ 1 := by cases g 0 <;> decide
    have h₁ : (g 1).toNat ≤ 1 := by cases g 1 <;> decide
    have h₂ : (g 2).toNat ≤ 1 := by cases g 2 <;> decide
    have h₃ : (g 3).toNat ≤ 1 := by cases g 3 <;> decide
    omega⟩

theorem every_binary_map_in_table : Function.Surjective (fun f : F => bit f) := by
  intro g
  refine ⟨rankCode g, ?_⟩
  funext w
  cases h₀ : g 0 <;> cases h₁ : g 1 <;> cases h₂ : g 2 <;> cases h₃ : g 3 <;>
    fin_cases w <;> simp [bit,rankCode,h₀,h₁,h₂,h₃] <;> decide

def rankAct (s : Bool → Fin 3) : Act :=
  ⟨(s false).val+3*(s true).val, by have := (s false).isLt; have := (s true).isLt; omega⟩

theorem every_value_conditioned_action (s : Bool → Fin 3) (f : F) (w : W) :
    action f (rankAct s) w = (s (bit f w)).val := by
  have ha := (s false).isLt
  have hb := (s true).isLt
  cases h : bit f w <;> simp only [action,rankAct,h, Bool.false_eq_true, ite_false, ite_true] <;>
    omega

theorem hist_has_at_most_four_receipts (f : F) (a : Act) :
    (Finset.univ.image (hist f a)).card ≤ 4 := by
  exact Finset.card_image_le.trans (by simp)

theorem tagOK_semantics (f : F) (q : Bool) (a : Act) :
    tagOK f q a = true ↔ ∀ w v, hist f a w = hist f a v → src q w = src q v := by
  unfold tagOK lacks
  simp only [List.all_eq_true, Bool.not_eq_true', List.any_eq_false, worlds, List.mem_finRange,
    forall_true_left, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · intro h w v e
    by_contra n
    exact h w v ⟨e.symm, Ne.symm n⟩
  · intro h w v k
    exact k.2 (h v w k.1)

theorem updateOK_semantics (f : F) (a : Act) (g : F) :
    updateOK f a g = true ↔ ∀ w v, hist f a w = hist f a v → bit g w = bit g v := by
  unfold updateOK worlds
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq]
  constructor
  · intro h w v he
    exact (h w v).resolve_left (fun ne => ne he)
  · intro h w v
    by_cases e : hist f a w = hist f a v
    · exact Or.inr (h w v e)
    · exact Or.inl e

#print axioms certify_orbits11
#print axioms certify_orbits12
#print axioms certify_combine11
#print axioms certify_combine12
#print axioms certify_21
#print axioms dom_val
#print axioms val_plus
#print axioms front11_lower
#print axioms front12_lower
#print axioms front21_half_lower
#print axioms cover_half11
#print axioms cover_half12
#print axioms combine_count_bound
#print axioms all_protocols11
#print axioms all_protocols12
#print axioms all_protocols21
#print axioms keep_first
#print axioms keep_fixed
#print axioms keep_other
#print axioms carry2_attains
#print axioms pre2_attains
#print axioms strict_reversal
#print axioms one_task_bound
#print axioms one_task_attains
#print axioms joint_has_same_marginals
#print axioms carry_wins_open_middle
#print axioms before_wins_above
#print axioms before_wins_below
#print axioms every_binary_map_in_table
#print axioms every_value_conditioned_action
#print axioms hist_has_at_most_four_receipts
#print axioms tagOK_semantics
#print axioms updateOK_semantics

end RepeatPrice
