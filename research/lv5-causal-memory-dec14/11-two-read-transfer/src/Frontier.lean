import Coupled

/-!
Exact resource region, all deterministic online writers, unbounded stopping time.
The latest input appears at the head of the history; none is the reset marker.
No persistent history state is passed to the second read, except the K-label.
-/
noncomputable section
namespace Twin
variable {I M K L : Type}
abbrev Hist (I : Type) := List (Option I)
abbrev Pair := Bool × Bool

def usual : Hist I → Bool
  | [] => true
  | none::_ => false
  | some _::_ => true

structure Dial (I : Type) where
  val : Hist I → ℝ
  on : ∀ w, usual w = true → 0 ≤ val w ∧ val w ≤ 5/28
  off : ∀ w, usual w = false → val w = -3/8

theorem Dial.basic (D : Dial I) (w : Hist I) : mild (D.val w) := by
  cases h : usual w
  · rw [D.off w h]
    norm_num [mild]
  obtain ⟨h₀,h₁⟩ := D.on w h
  constructor <;> linarith only [h₀,h₁]

structure Machine (I M K L : Type) where
  init : M
  step : M → Option I → M
  send : M → Bool → K
  act : K → Cmd
  save : K → Bool → L
  read : L → Bool → Bool

def Machine.run (C : Machine I M K L) : Hist I → M
  | [] => C.init
  | x::w => C.step (C.run w) x

def Machine.row (C : Machine I M K L) (w : Hist I) : Row where
  cmd z := C.act (C.send (C.run w) z)
  out z y q := C.read (C.save (C.send (C.run w) z) y) q

def Fits (D : Dial I) (M K L : Type) (e : ℝ) :=
  ∃ C : Machine I M K L, ∀ w, passes (D.val w) (C.row w) e

def tariff (m k : ℕ) (d e : ℝ) :=
  ((m ≤ 1 ∨ k ≤ 2) → 3/128 * d ≤ e) ∧ (k ≤ 3 → 3/256 * d ≤ e)

variable {D : Dial I} {C : Machine I M K L} {w : Hist I} {e : ℝ}

theorem machine_slots [Fintype M] [Fintype K] [Fintype L] (h : correct (C.row w)) :
    1 ≤ Fintype.card M ∧ 2 ≤ Fintype.card K ∧ 4 ≤ Fintype.card L := by
  have hK : Function.Injective (C.send (C.run w)) := by
    intro x y hh
    have hx : C.act (C.send (C.run w) x) = C.act (C.send (C.run w) y) := congrArg C.act hh
    exact (h.1 x).symm.trans ((congrArg Prod.fst hx).trans (h.1 y))
  let S (p : Pair) := C.save (C.send (C.run w) p.1) p.2
  have hL : Function.Injective S := by
    intro a b hh
    have hr (q : Bool) : bit q a.1 a.2 = bit q b.1 b.2 :=
      (h.2 _ _ _).symm.trans ((congrArg (fun l => C.read l q) hh).trans (h.2 _ _ _))
    exact Prod.ext (hr false) (hr true)
  refine ⟨Fintype.card_pos_iff.mpr ⟨C.init⟩,?_,?_⟩
  · simpa using Fintype.card_le_of_injective _ hK
  simpa [Pair] using Fintype.card_le_of_injective _ hL

def resetWord (I : Type) : Hist I := [none]

theorem reset_mode (he : e < 9/2048) (hp : passes (D.val (resetWord I)) (C.row (resetWord I)) e)
    (z : Bool) : ((C.row (resetWord I)).cmd z).2 = false := by
  have hc := normalized (D.basic _) (by linarith only [he]) hp
  have h := ((exact_formula hc (D.val (resetWord I))).2.symm.le.trans (hp true))
  rw [D.off _ (show usual (resetWord I) = false from rfl)] at h
  cases z <;> cases h₀ : ((C.row (resetWord I)).cmd false).2 <;>
    cases h₁ : ((C.row (resetWord I)).cmd true).2 <;>
    norm_num [h₀,h₁,fee] at h ⊢ <;> linarith only [he,h]

theorem must_have_three [Fintype K] (h₀ : correct (C.row (resetWord I)))
    (ha : ∀ z, ((C.row (resetWord I)).cmd z).2 = false) {z : Bool}
    (hb : ((C.row w).cmd z).2 = true) : 3 ≤ Fintype.card K := by
  let f : Option Bool → K
    | none => C.send (C.run w) z
    | some x => C.send (C.run (resetWord I)) x
  have hf : Function.Injective f := by
    intro i j h
    have h' := congrArg C.act h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some y =>
        have hh : ((C.row w).cmd z).2 = ((C.row (resetWord I)).cmd y).2 := congrArg Prod.snd h'
        rw [ha,hb] at hh
        contradiction
    | some x =>
      cases j with
      | none =>
        have hh : ((C.row (resetWord I)).cmd x).2 = ((C.row w).cmd z).2 := congrArg Prod.snd h'
        rw [ha,hb] at hh
        contradiction
      | some y =>
        exact congrArg some ((h₀.1 x).symm.trans ((congrArg Prod.fst h').trans (h₀.1 y)))
  simpa using Fintype.card_le_of_injective _ hf

theorem must_have_four [Fintype K] (h₀ : correct (C.row (resetWord I)))
    (ha : ∀ z, ((C.row (resetWord I)).cmd z).2 = false)
    (h₁ : correct (C.row w))
    (hb : ∀ z, ((C.row w).cmd z).2 = true) : 4 ≤ Fintype.card K := by
  let f (p : Pair) := C.send (C.run (if p.2 then w else resetWord I)) p.1
  have hs (p : Pair) : C.act (f p) = p := by
    rcases p with ⟨z,b⟩
    cases b
    · exact Prod.ext (h₀.1 z) (ha z)
    exact Prod.ext (h₁.1 z) (hb z)
  have hf : Function.Injective f := Function.LeftInverse.injective (g:=C.act) hs
  simpa [Pair] using Fintype.card_le_of_injective _ hf

theorem need_tariff [Fintype M] [Fintype K] (he : e < 1/16)
    (hp : ∀ w, passes (D.val w) (C.row w) e) (hw : usual w = true) :
    tariff (Fintype.card M) (Fintype.card K) (D.val w) e := by
  obtain ⟨h₀,h₁⟩ := D.on w hw
  rcases le_or_gt (9/2048 : ℝ) e with he'|he'
  · constructor <;> intro <;> linarith only [h₁,he']
  have hc := normalized (D.basic w) he (hp w)
  have hr := normalized (D.basic (resetWord I)) he (hp _)
  have ha := reset_mode he' (hp (resetWord I))
  have hh := ((exact_formula hc (D.val w)).2.symm.le.trans (hp w true))
  have hboth (z : Bool) (h : Fintype.card M ≤ 1 ∨ Fintype.card K ≤ 2) :
      ((C.row w).cmd z).2 = false := by
    rcases h with hm|hk
    · have heq := Fintype.card_le_one_iff.mp hm (C.run w) (C.run (resetWord I))
      change (C.act (C.send (C.run w) z)).2 = false
      rw [heq]
      exact ha z
    cases h' : ((C.row w).cmd z).2
    · rfl
    have h3 := must_have_three hr ha h'
    omega
  constructor
  · intro h
    rw [hboth _ h, hboth _ h] at hh
    simp only [fee,Bool.false_eq_true,ite_false,max_eq_left h₀] at hh
    linarith only [hh]
  intro hn
  cases hx : ((C.row w).cmd false).2 <;> cases hy : ((C.row w).cmd true).2
  · simp only [hx,hy,fee,Bool.false_eq_true,ite_false,max_eq_left h₀] at hh
    linarith only [hh,h₀]
  · simp only [hx,hy,fee,Bool.false_eq_true,ite_false,ite_true,max_eq_left h₀,
      max_eq_right (neg_nonpos.mpr h₀)] at hh
    linarith only [hh]
  · simp only [hx,hy,fee,Bool.false_eq_true,ite_false,ite_true,max_eq_left h₀,
      max_eq_right (neg_nonpos.mpr h₀)] at hh
    linarith only [hh]
  have h4 := must_have_four hr ha hc (by intro z; cases z; exact hx; exact hy)
  omega

theorem fits_extend {M' K' L' : Type} [Nonempty M] [Nonempty K] [Nonempty L]
    (i : M ↪ M') (j : K ↪ K') (k : L ↪ L') (h : Fits D M K L e) :
    Fits D M' K' L' e := by
  obtain ⟨C,hC⟩ := h
  let C' : Machine I M' K' L' := {
    init := i C.init
    step := fun m a => i (C.step (Function.invFun i m) a)
    send := fun m z => j (C.send (Function.invFun i m) z)
    act := fun t => C.act (Function.invFun j t)
    save := fun t y => k (C.save (Function.invFun j t) y)
    read := fun r => C.read (Function.invFun k r) }
  have hi := Function.leftInverse_invFun i.injective
  have hj := Function.leftInverse_invFun j.injective
  have hk := Function.leftInverse_invFun k.injective
  have hr (w : Hist I) : C'.run w = i (C.run w) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [Machine.run,ih,Machine.run]
      change i (C.step (Function.invFun i (i (C.run w))) a) = _
      rw [hi]
  have hs (w : Hist I) : C'.row w = C.row w := by
    unfold Machine.row
    rw [hr]
    simp only [C',hi _,hj _,hk _]
  exact ⟨C', fun w => (hs w).symm ▸ hC w⟩

def cheap (I : Type) : Machine I Unit Bool Pair where
  init := ()
  step _ _ := ()
  send _ z := z
  act z := (z,false)
  save z y := (z,y)
  read r q := bit q r.1 r.2

def extra : Option Bool → Cmd
  | none => (true,true)
  | some z => (z,false)

def half (I : Type) : Machine I Bool (Option Bool) Pair where
  init := true
  step _ i := i.isSome
  send b z := if b && z then none else some z
  act := extra
  save a y := ((extra a).1,y)
  read r q := bit q r.1 r.2

def exactKit (I : Type) : Machine I Bool Cmd Pair where
  init := true
  step _ i := i.isSome
  send b z := (z,b)
  act a := a
  save a y := (a.1,y)
  read r q := bit q r.1 r.2

theorem exact_run (w : Hist I) : (exactKit I).run w = usual w ∧ (half I).run w = usual w := by
  cases w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w => cases a <;> exact ⟨rfl,rfl⟩

theorem kit_rows (w : Hist I) :
    (cheap I).row w = completeRow (fun _ => false) ∧
    (half I).row w = completeRow (fun z => usual w && z) ∧
    (exactKit I).row w = completeRow (fun _ => usual w) := by
  refine ⟨rfl,?_,?_⟩
  · unfold Machine.row
    rw [(exact_run w).2]
    cases usual w <;> simp only [half,completeRow] <;>
      congr 1 <;> funext z <;> cases z <;> rfl
  unfold Machine.row
  rw [(exact_run w).1]
  rfl

theorem kit_safe (he : 0 ≤ e) (H : ∀ w, usual w = true → 3/128 * D.val w ≤ e) :
    Fits D Unit Bool Pair e := by
  refine ⟨cheap I,?_⟩
  intro w
  rw [(kit_rows w).1]
  have hh := exact_formula (complete_correct fun _ => false) (D.val w)
  intro q
  cases q
  · exact hh.1.trans_le he
  rw [hh.2]
  cases hw : usual w
  · rw [D.off _ hw]
    norm_num [completeRow,fee]
    exact he
  simp only [completeRow,fee,Bool.false_eq_true,ite_false,max_eq_left (D.on w hw).1]
  linarith only [H w hw]

theorem kit_half (he : 0 ≤ e) (H : ∀ w, usual w = true → 3/256 * D.val w ≤ e) :
    Fits D Bool (Option Bool) Pair e := by
  refine ⟨half I,?_⟩
  intro w
  rw [(kit_rows w).2.1]
  have hh := exact_formula (complete_correct fun z => usual w && z) (D.val w)
  intro q
  cases q
  · exact hh.1.trans_le he
  rw [hh.2]
  cases hw : usual w
  · rw [D.off _ hw]
    norm_num [completeRow,fee,hw]
    exact he
  simp [completeRow,fee,(D.on w hw).1]
  linarith only [H w hw]

theorem kit_perfect (he : 0 ≤ e) : Fits D Bool Cmd Pair e := by
  refine ⟨exactKit I,?_⟩
  intro w
  rw [(kit_rows w).2.2]
  have hh := exact_formula (complete_correct fun _ => usual w) (D.val w)
  intro q
  cases q
  · exact hh.1.trans_le he
  rw [hh.2]
  cases hw : usual w
  · rw [D.off _ hw]
    norm_num [completeRow,fee,hw]
    exact he
  simpa [completeRow,fee,hw,(D.on w hw).1] using he

theorem capacity [Fintype M] [Fintype K] [Fintype L] (he : e < 1/16) :
    Fits D M K L e ↔
    1 ≤ Fintype.card M ∧ 2 ≤ Fintype.card K ∧ 4 ≤ Fintype.card L ∧
    0 ≤ e ∧ ∀ w, usual w = true → tariff (Fintype.card M) (Fintype.card K) (D.val w) e := by
  constructor
  · rintro ⟨C,hC⟩
    have hc := normalized (D.basic []) he (hC [])
    obtain ⟨hm,hk,hl⟩ := machine_slots hc
    exact ⟨hm,hk,hl,(oracle_lower (D.basic []) (C.row []) true).trans (hC [] true),
      fun _ hw => need_tariff he hC hw⟩
  rintro ⟨hm,hk,hl,hz,h⟩
  obtain ⟨iL⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card Pair ≤ Fintype.card L
    by simpa [Pair])
  by_cases hx : Fintype.card M ≤ 1 ∨ Fintype.card K ≤ 2
  · obtain ⟨iM⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card Unit ≤ Fintype.card M
      by simpa)
    obtain ⟨iK⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card Bool ≤ Fintype.card K
      by simpa)
    exact fits_extend iM iK iL (kit_safe hz (fun w hw => (h w hw).1 hx))
  obtain ⟨iM⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card Bool ≤ Fintype.card M
    by simp; omega)
  rcases le_or_gt (Fintype.card K) 3 with h3|h4
  · obtain ⟨iK⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Option Bool) ≤ Fintype.card K by simp; omega)
    exact fits_extend iM iK iL (kit_half hz (fun w hw => (h w hw).2 h3))
  obtain ⟨iK⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card Cmd ≤ Fintype.card K
    by simp [Cmd]; omega)
  exact fits_extend iM iK iL (kit_perfect hz)

end Twin
