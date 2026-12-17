import Hall
import Blocks

/-! An all-budget tractable subclass of two late queries with two candidate
reads each. Each message commits to a pair of actions. For a fixed pair the
union of its two conflict graphs must be a disjoint union of cliques.
A clique is one resource per message copy. Its computed fingerprint is the
closed-neighborhood membership row, not a vector of the two readings. -/
namespace M5.Structure

abbrev Plan := M5.OneBit.Plan
abbrev Bad (H : Type) := Bool → Bool → H → H → Bool

abbrev action := M5.OneBit.action

/-- Equal points are included for canonical closed-neighborhood signatures. -/
def joined {H : Type} [DecidableEq H] (bad : Bad H) (t : Plan) (x y : H) : Bool :=
  decide (x = y) || bad false (action t false) x y || bad true (action t true) x y

def closed {H : Type} [DecidableEq H] (bad : Bad H) (t : Plan) : Prop :=
  ∀ x y z, joined bad t x y = true → joined bad t y z = true → joined bad t x z = true

def signature {H : Type} [DecidableEq H] (rows : List H) (bad : Bad H)
    (t : Plan) (x : H) := rows.map (joined bad t x)

def palette : List Plan := [.aa,.ab,.ba,.bb]

private theorem joined_refl {H : Type} [DecidableEq H] (b : Bad H) (t : Plan) (x : H) :
    joined b t x x = true := by simp [joined]

private theorem joined_symm {H : Type} [DecidableEq H] {b : Bad H}
    (sym : ∀ q a x y, b q a x y = b q a y x) (t : Plan) (x y : H) :
    joined b t x y = joined b t y x := by simp [joined, eq_comm, sym false (action t false) x y, sym true (action t true) x y]

private theorem map_at {H V : Type} {rows : List H} {f g : H → V}
    (he : rows.map f = rows.map g) {z : H} (hz : z ∈ rows) : f z = g z := by
  induction rows with
  | nil => simp at hz
  | cons x xs ih =>
    simp only [List.map_cons, List.cons.injEq] at he
    rcases List.mem_cons.mp hz with rfl | hm
    · exact he.1
    · exact ih he.2 hm

theorem same_signature_iff {H : Type} [DecidableEq H] {bad : Bad H} {t : Plan}
    (sym : ∀ q a x y, bad q a x y = bad q a y x) (hc : closed bad t)
    (rows : List H) {x y : H} (hy : y ∈ rows) :
    signature rows bad t x = signature rows bad t y ↔ joined bad t x y = true := by
  constructor
  · intro h
    exact (map_at h hy).trans (joined_refl bad t y)
  · intro edge
    apply List.map_congr_left
    intro z _
    apply Bool.eq_iff_iff.mpr
    constructor
    · exact hc y x z (by rwa [joined_symm sym t y x])
    · exact hc x y z edge

/-- The recognition test is necessary for ANY reduction to equality of one
per-plan resource key. An open two-edge path prevents such a reduction. -/
theorem key_forces_closed {H Y : Type} [DecidableEq H] {b : Bad H} {t : Plan}
    (key : H → Y) (law : ∀ x y, joined b t x y = true ↔ key x = key y) :
    closed b t := by
  intro x y z hxy hyz
  exact (law x z).2 (((law x y).1 hxy).trans ((law y z).1 hyz))

theorem no_open_path_iff {H : Type} [DecidableEq H] (b : Bad H) (t : Plan) :
    closed b t ↔ ¬ ∃ x y z, joined b t x y = true ∧ joined b t y z = true ∧
        joined b t x z = false := by
  constructor
  · rintro h ⟨x,y,z,xy,yz,xz⟩
    exact Bool.noConfusion ((h x y z xy yz).symm.trans xz)
  · intro h x y z xy yz
    cases hx : joined b t x z
    · exact (h ⟨x,y,z,xy,yz,hx⟩).elim
    · rfl

/-- A legal message copy is named by the plan and a local copy index.
Every query uses ONE action for the entire fiber of the encoder. -/
def Legal {H : Type} (b : Bad H) (rows : List H) (k : Plan → Nat) : Prop :=
  ∃ enc : {x // x ∈ rows} → Plan × Nat, (∀ x, enc x ∈ M5.Hall.copies palette k) ∧
    ∀ x y, enc x = enc y → ∀ q, b q (action (enc x).1 q) x.val y.val = false

theorem legal_iff_exact {H : Type} [DecidableEq H] {b : Bad H}
    (sym : ∀ q a x y, b q a x y = b q a y x)
    (irr : ∀ q a x, b q a x x = false) (hc : ∀ t, closed b t)
    (rows : List H) (k : Plan → Nat) :
    Legal b rows k ↔ M5.Hall.ExactCode
      (fun (m : Plan × Nat) x => signature rows b m.1 x) rows (M5.Hall.copies palette k) := by
  classical
  constructor
  · rintro ⟨enc, henc, safe⟩
    let D := fun (m : Plan × Nat) (key : List Bool) =>
      if h : ∃ x, enc x = m ∧ signature rows b m.1 x.val = key then some h.choose.val else none
    refine ⟨enc,D,?_⟩
    intro x
    let m := enc x
    have h : ∃ z, enc z = m ∧ signature rows b m.1 z.val = signature rows b m.1 x.val :=
      ⟨x,rfl,rfl⟩
    obtain ⟨hm,hs⟩ := h.choose_spec
    have e := (same_signature_iff sym (hc m.1) rows x.property).1 hs
    have sf := safe h.choose x hm false
    have st := safe h.choose x hm true
    rw [hm] at sf st
    have eq : h.choose.val = x.val := by simpa [joined,sf,st] using e
    exact ⟨henc _,by simp only [D,dif_pos h,eq,m]⟩
  · rintro ⟨enc,dec,ok⟩
    refine ⟨enc,fun x => (ok x).1,?_⟩
    intro x y hm q
    by_cases eq : x.val = y.val
    · rw [eq,irr]
    · cases hq : b q (action (enc x).1 q) x.val y.val
      · rfl
      · have je : joined b (enc x).1 x.val y.val = true := by
          cases q <;> simp [joined,hq]
        have hs := (same_signature_iff sym (hc _) rows y.property).2 je
        have hy := (ok y).2
        change dec (enc y) (signature rows b (enc y).1 y.val) = some y.val at hy
        rw [←hm,←hs] at hy
        exact (eq (Option.some.inj ((ok x).2.symm.trans hy))).elim

def distinct {Y : Type} [DecidableEq Y] : List Y → List Y
  | [] => []
  | y::ys => let rest := distinct ys; if y ∈ rest then rest else y::rest

theorem distinct_mem {Y : Type} [DecidableEq Y] (y : Y) (ys : List Y) :
    y ∈ distinct ys ↔ y ∈ ys := by
  induction ys with
  | nil => simp [distinct]
  | cons a l ih =>
    simp only [distinct,List.mem_cons]
    by_cases ha : a ∈ distinct l
    · simp only [if_pos ha]
      constructor
      · exact fun h => Or.inr (ih.mp h)
      · rintro (rfl | h)
        · exact ha
        · exact ih.mpr h
    · simp [ha,ih]

theorem distinct_nodup {Y : Type} [DecidableEq Y] (ys : List Y) : (distinct ys).Nodup := by
  induction ys with
  | nil => simp [distinct]
  | cons a l ih => by_cases ha : a ∈ distinct l <;> simp [distinct,ha,ih]

/-- Exact allocation criterion over four integer counts. Hall's inequalities
may be tested by a single maximum matching for each allocation. The output
alphabet is computed from the actual finite data; no guessed witness keys. -/
theorem four_plan_hall {H : Type} [DecidableEq H] {b : Bad H}
    (sym : ∀ q a x y, b q a x y = b q a y x)
    (irr : ∀ q a x, b q a x x = false) (hc : ∀ t, closed b t)
    (rows : List H) (hr : rows.Nodup) (k : Plan → Nat) :
    Legal b rows k ↔ ∀ xs : List H, xs.Nodup → xs ⊆ rows →
      xs.length ≤ (palette.map (fun t => k t * M5.Hall.returnCount
        (signature rows b) (fun u => (distinct (rows.map (signature rows b u)))) xs t)).sum := by
  rw [legal_iff_exact sym irr hc]
  apply M5.Hall.multiplicity_criterion
  · exact hr
  · decide
  · intro _ _
    exact distinct_nodup _
  · intro u _ x hx
    apply (distinct_mem _ _).mpr
    exact List.mem_map.mpr ⟨x,hx,rfl⟩

def Arbitrary {H : Type} (b : Bad H) (rows : List H) (K : Nat) : Prop :=
  ∃ (menu : Fin K → Plan) (enc : {x // x ∈ rows} → Fin K),
    ∀ x y, enc x = enc y → ∀ q, b q (action (menu (enc x)) q) x.val y.val = false

private theorem mem_copies (k : Plan → Nat) (p : Plan) (i : Nat) :
    (p,i) ∈ M5.Hall.copies palette k ↔ i < k p := by
  cases p <;> simp [M5.Hall.copies,M5.Hall.slotsFor,palette]

private def unslot {k : Plan → Nat} (s : M5.Blocks.Slot k) : Plan × Nat := (s.1,s.2.val)

private theorem unslot_inj {k : Plan → Nat} (s t : M5.Blocks.Slot k) (h : unslot s = unslot t) :
    s = t := by
  obtain ⟨p,i⟩ := s
  obtain ⟨q,j⟩ := t
  obtain ⟨hp,hi⟩ := Prod.mk.inj h
  cases hp
  have e : i = j := Fin.ext hi
  cases e
  rfl

/-- The allocation search accounts for all possible free action tables and
all assignments to K labels, including unused labels. -/
theorem arbitrary_iff_allocated {H : Type} (b : Bad H) (rows : List H) (K : Nat) :
    Arbitrary b rows K ↔ ∃ k, M5.Blocks.total k = K ∧ Legal b rows k := by
  constructor
  · rintro ⟨menu,enc,safe⟩
    obtain ⟨k,total,embed,tag,inj⟩ := M5.Blocks.normalize menu
    refine ⟨k,total,fun x => unslot (embed (enc x)),fun x => (mem_copies _ _ _).2
      (embed (enc x)).2.isLt,?_⟩
    intro x y same q
    change b q (action (embed (enc x)).1 q) x.val y.val = false
    rw [tag]
    exact safe x y (inj _ _ (unslot_inj _ _ same)) q
  · rintro ⟨k,rfl,enc,inside,safe⟩
    let slot (x : {x // x ∈ rows}) : M5.Blocks.Slot k :=
      ⟨(enc x).1,⟨(enc x).2,(mem_copies _ _ _).1 (inside x)⟩⟩
    refine ⟨M5.Blocks.tupleAt k,fun x => M5.Blocks.slotIndex k (slot x),?_⟩
    intro x y same q
    rw [M5.Blocks.tuple_index]
    exact safe x y (congrArg unslot (M5.Blocks.slotIndex_injective _ _ _ same)) q

/-- Actual scalar gap converted to a symmetric irreflexive conflict input. -/
def scalarBad {H : Type} [DecidableEq H] (table : M5.OneBit.Table H) (g : Nat) : Bad H :=
  fun q a x y => decide (x ≠ y ∧ ¬(table q a x + g ≤ table q a y ∨ table q a y + g ≤ table q a x))

theorem scalar_sym {H : Type} [DecidableEq H] (table : M5.OneBit.Table H) (g : Nat) :
    ∀ q a x y, scalarBad table g q a x y = scalarBad table g q a y x := by
  intro q a x y
  simp only [scalarBad, M5.OneBit.Apart]
  simp only [ne_comm, or_comm]

theorem scalar_irr {H : Type} [DecidableEq H] (table : M5.OneBit.Table H) (g : Nat) :
    ∀ q a x, scalarBad table g q a x x = false := by simp [scalarBad]

/-- All-budget polynomial subclass, expressed from original integer offsets.
Each capacity-feasibility query is a bipartite saturation test. -/
theorem scalar_budget_iff {H : Type} [DecidableEq H] (table : M5.OneBit.Table H) (g : Nat)
    (rows : List H) (hr : rows.Nodup) (K : Nat) (hc : ∀ t, closed (scalarBad table g) t) :
    Arbitrary (scalarBad table g) rows K ↔ ∃ k, M5.Blocks.total k = K ∧
      ∀ xs : List H, xs.Nodup → xs ⊆ rows →
        xs.length ≤ (palette.map (fun t => k t * M5.Hall.returnCount
          (signature rows (scalarBad table g))
          (fun u => distinct (rows.map (signature rows (scalarBad table g) u))) xs t)).sum := by
  rw [arbitrary_iff_allocated]
  constructor
  · rintro ⟨k,card,h⟩
    exact ⟨k,card,(four_plan_hall (scalar_sym table g) (scalar_irr table g) hc rows hr k).1 h⟩
  · rintro ⟨k,card,h⟩
    exact ⟨k,card,(four_plan_hall (scalar_sym table g) (scalar_irr table g) hc rows hr k).2 h⟩

/-- Four separated zones, one per plan, with n histories in each. A query's
correct action reads the within-zone index; its other action only identifies
the zone. The resulting joint conflict graph is a clique on every mistargeted
zone and edgeless on the targeted one. -/
def zoneClash {n : Nat} (p : Plan) (x y : Plan × Fin n) : Prop :=
  x.1 = y.1 ∧ x.2 ≠ y.2 ∧ p ≠ x.1

private def number : Plan → Fin 4
  | .aa => 0 | .ab => 1 | .ba => 2 | .bb => 3

private def name (i : Nat) : Plan :=
  if i = 0 then .aa else if i = 1 then .ab else if i = 2 then .ba else .bb

private theorem name_number (p : Plan) : name (number p).val = p := by cases p <;> decide

private theorem number_name : ∀ i : Fin 4, number (name i.val) = i := by decide

private theorem finite_bound {n k : Nat} (f : Fin n → Fin k) (inj : ∀ i j, f i = f j → i = j) :
    n ≤ k := by
  let l := List.range n
  let r := List.range k
  let idx (x : {z // z ∈ l}) : Fin n := ⟨x.val,List.mem_range.mp x.property⟩
  have m : M5.Hall.Matching (fun _ _ => true) l r := ⟨fun x => (f (idx x)).val,
    fun x => ⟨List.mem_range.mpr (f (idx x)).isLt,rfl⟩,
    fun x y h => Subtype.ext (congrArg Fin.val (inj _ _ (Fin.ext h)))⟩
  have cap := (M5.Hall.finiteHall _ _ _ List.nodup_range List.nodup_range).1 m l
    List.nodup_range (fun _ h => h)
  have sub : (M5.Hall.neighbors (fun (_ _ : Nat) => true) l r).length ≤ r.length :=
    List.length_filter_le _ _
  simpa [l,r] using Nat.le_trans cap sub

/-- Number of usable labels is min(n,4), allowing unrestricted menus. An
absent plan forces n distinct labels on its zone. If all plans occur, at
least four distinct labels were used. Both alternatives are attained. -/
theorem zones_exact {n K : Nat} :
    M5.Blocks.Feasible (zoneClash (n:=n)) K ↔ min n 4 ≤ K := by
  constructor
  · rintro ⟨menu,enc,safe⟩
    by_cases covers : ∀ p, ∃ m, menu m = p
    · let embed (i : Fin 4) := (covers (name i.val)).choose
      have tag (i : Fin 4) : menu (embed i) = name i.val := (covers _).choose_spec
      have bound := finite_bound embed (by
        intro i j eq
        have h := (tag i).symm.trans ((congrArg menu eq).trans (tag j))
        exact (number_name i).symm.trans ((congrArg number h).trans (number_name j)))
      omega
    · obtain ⟨p,missing⟩ := Classical.not_forall.mp covers
      have bound := finite_bound (fun i : Fin n => enc (p,i)) (by
        intro i j same
        apply Classical.byContradiction
        intro ne
        exact safe (p,i) (p,j) same ⟨rfl,ne,fun h => missing ⟨_,h⟩⟩)
      omega
  · intro h
    by_cases hsmall : n ≤ K
    · refine ⟨fun _ => .aa,fun x => x.2.castLE hsmall,?_⟩
      intro x y eq clash
      exact clash.2.1 (Fin.ext (congrArg (Fin.val (n:=K)) eq))
    · have enough : 4 ≤ K := by omega
      refine ⟨fun i => name i.val,fun x => (number x.1).castLE enough,?_⟩
      intro x y _ clash
      exact clash.2.2 (name_number x.1)

theorem zones_fixed {n K : Nat} (p : Plan) :
    (∃ enc : Plan × Fin n → Fin K, M5.Blocks.Fixed zoneClash (fun _ => p) enc) ↔ n ≤ K := by
  constructor
  · rintro ⟨enc,safe⟩
    let other : Plan := if p = .aa then .bb else .aa
    have ne : p ≠ other := by cases p <;> decide
    apply finite_bound (fun i => enc (other,i))
    intro i j same
    apply Classical.byContradiction
    exact fun hij => safe (other,i) (other,j) same ⟨rfl,hij,ne⟩
  · intro hn
    refine ⟨fun x => x.2.castLE hn,?_⟩
    intro x y same clash
    exact clash.2.1 (Fin.ext (congrArg (Fin.val (n:=K)) same))

private def zoneLocal {n : Nat} (q a : Bool) (x : Plan × Fin n) :=
  if a = action x.1 q then x.2.val else 0

/-- Nonnegative integer offsets. Inter-zone supports are guarded, each
correct action resolves all local indices, and the wrong action collapses
them. Both exact and guard-two tests are defined on the same physical table. -/
def zoneTable {n : Nat} : M5.OneBit.Table (Plan × Fin n) :=
  fun q a x => 2 * ((number x.1).val*n + zoneLocal q a x)

private theorem local_small {n : Nat} (q a : Bool) (x : Plan × Fin n) : zoneLocal q a x < n := by
  have := x.2.isLt
  unfold zoneLocal
  split <;> omega

private theorem pack_eq {i j u v n : Nat} (hu : u < n) (hv : v < n)
    (h : i*n+u = j*n+v) : i = j ∧ u = v := by
  have bound (a b r t : Nat) (hr : r < n) (hab : a < b) : a*n+r < b*n+t := by
    have m := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hab)
    rw [Nat.succ_mul] at m
    omega
  have ij : i = j := by
    rcases Nat.lt_trichotomy i j with l | eq | l
    · have := bound i j u v hu l; omega
    · exact eq
    · have := bound j i v u hv l; omega
  exact ⟨ij, Nat.add_left_cancel (ij ▸ h)⟩

private theorem local_equal {n : Nat} (q a : Bool) {x y : Plan × Fin n}
    (h : ¬M5.OneBit.Apart 2 (zoneTable q a x) (zoneTable q a y)) :
    x.1 = y.1 ∧ zoneLocal q a x = zoneLocal q a y := by
  unfold M5.OneBit.Apart zoneTable at h
  have ⟨key,localEq⟩ := pack_eq (local_small q a x) (local_small q a y) (by omega :
    (number x.1).val*n + zoneLocal q a x = (number y.1).val*n + zoneLocal q a y)
  exact ⟨(name_number x.1).symm.trans ((congrArg name key).trans (name_number y.1)),localEq⟩

private theorem differs_on_query (p r : Plan) (h : p ≠ r) : ∃ q, action p q ≠ action r q := by
  cases p <;> cases r <;> first | contradiction | exact ⟨false, by decide⟩ | exact ⟨true, by decide⟩

/-- Direct realization of the four-zone conflict model by scalar offsets. -/
theorem zone_scalar_conflict {n : Nat} (p : Plan) (x y : Plan × Fin n) :
    M5.OneBit.conflict zoneTable 2 p x y ↔ zoneClash p x y := by
  constructor
  · rintro ⟨ne,q,h⟩
    obtain ⟨zone,localEq⟩ := local_equal q (action p q) h
    have diff : x.2 ≠ y.2 := fun h => ne (Prod.ext zone h)
    refine ⟨zone,diff,?_⟩
    intro same
    rw [same] at localEq
    exact diff (Fin.ext (by simpa [zoneLocal,←zone] using localEq))
  · rintro ⟨zone,diff,pdiff⟩
    obtain ⟨q,bad⟩ := differs_on_query p x.1 pdiff
    refine ⟨fun h => diff (congrArg Prod.snd h),q,?_⟩
    simp [M5.OneBit.Apart,zoneTable,zoneLocal,←zone,bad]

/-- All offsets in the example are even, so the overlap relation agrees at
gaps one and two. -/
theorem zone_gaps {n : Nat} (p : Plan) (x y : Plan × Fin n) :
    M5.OneBit.conflict zoneTable 1 p x y ↔ M5.OneBit.conflict zoneTable 2 p x y := by
  constructor <;> rintro ⟨ne,q,h⟩ <;> refine ⟨ne,q,?_⟩ <;>
    unfold M5.OneBit.Apart zoneTable at * <;> omega

private theorem joined_zone {n : Nat} (p : Plan) (x y : Plan × Fin n) :
    joined (scalarBad zoneTable 2) p x y = true ↔ x = y ∨ zoneClash p x y := by
  rw [←zone_scalar_conflict]
  simp only [joined,Bool.or_eq_true,decide_eq_true_eq,scalarBad,M5.OneBit.conflict,M5.OneBit.Apart]
  constructor
  · rintro ((h | ⟨ne,q⟩) | ⟨ne,q⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ne,false,q⟩
    · exact Or.inr ⟨ne,true,q⟩
  · rintro (h | ⟨ne,q,bad⟩)
    · exact Or.inl (Or.inl h)
    · cases q
      · exact Or.inl (Or.inr ⟨ne,bad⟩)
      · exact Or.inr ⟨ne,bad⟩

theorem zone_closed {n : Nat} (p : Plan) : closed (scalarBad (zoneTable (n:=n)) 2) p := by
  intro x y z hx hy
  rcases (joined_zone p x y).1 hx with rfl | ⟨xy,_,wrong⟩
  · exact hy
  rcases (joined_zone p y z).1 hy with rfl | ⟨yz,_,_⟩
  · exact hx
  apply (joined_zone p x z).2
  by_cases same : x.2 = z.2
  · exact Or.inl (Prod.ext (xy.trans yz) same)
  · exact Or.inr ⟨xy.trans yz,same,wrong⟩

#print axioms joined_refl
#print axioms joined_symm
#print axioms map_at
#print axioms same_signature_iff
#print axioms key_forces_closed
#print axioms no_open_path_iff
#print axioms legal_iff_exact
#print axioms distinct_mem
#print axioms distinct_nodup
#print axioms four_plan_hall
#print axioms mem_copies
#print axioms unslot_inj
#print axioms arbitrary_iff_allocated
#print axioms scalar_sym
#print axioms scalar_irr
#print axioms scalar_budget_iff
#print axioms name_number
#print axioms number_name
#print axioms finite_bound
#print axioms zones_exact
#print axioms zones_fixed
#print axioms local_small
#print axioms pack_eq
#print axioms local_equal
#print axioms differs_on_query
#print axioms zone_scalar_conflict
#print axioms zone_gaps
#print axioms joined_zone
#print axioms zone_closed
end M5.Structure
