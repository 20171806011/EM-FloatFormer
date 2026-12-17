import Std

/- A retained message, a later binary word, and adaptive reads of old bits.
   General odd translate tests; formal claims and instantiation are separated
   in the README. The basis is enumerated only to prove cardinality. -/
namespace Lineage

set_option maxHeartbeats 1200000

variable {I : Type}
abbrev Word (I : Type) := I → Bool
abbrev Test (I : Type) := Word I → Bool

def plus (x y : Word I) : Word I := fun i => x i ^^ y i

theorem plus_comm (x y : Word I) : plus x y = plus y x := by
  funext i
  exact Bool.xor_comm _ _

theorem plus_cancel (x y : Word I) : plus x (plus x y) = y := by
  funext i
  simp [plus]

theorem shifted_swap (x y a b : Word I) :
    plus x a = plus y b ↔ plus x b = plus y a := by
  have h : ∀ u v : Word I, plus x u = plus y v → plus x v = plus y u := by
    intro u v hu
    funext i
    have he := congrFun hu i
    simp only [plus] at he ⊢
    have h0 : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ d) = (c ^^ b) := by decide
    exact h0 _ _ _ _ he
  exact ⟨h a b, h b a⟩

theorem cancel_right (x y a : Word I) : plus x a = plus y a ↔ x = y := by
  constructor
  · intro h
    rw [plus_comm x a,plus_comm y a] at h
    simpa only [plus_cancel] using congrArg (plus a) h
  · intro h; rw [h]

def px {α : Type} (s : List α) (f : α → Bool) : Bool :=
  (s.map f).foldr (fun a b => a ^^ b) false

theorem px_nil {α : Type} (f : α → Bool) : px [] f = false := rfl

theorem px_cons {α : Type} (a : α) (s : List α) (f : α → Bool) :
    px (a :: s) f = (f a ^^ px s f) := rfl

theorem px_congr {α : Type} {s : List α} {f g : α → Bool}
    (h : ∀ a ∈ s, f a = g a) : px s f = px s g := by
  unfold px
  rw [List.map_inj_left.mpr h]

theorem px_xor {α : Type} (s : List α) (f g : α → Bool) :
    px s (fun i => f i ^^ g i) = (px s f ^^ px s g) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [px_cons, ih]
    simp [Bool.xor_left_comm]

theorem px_false {α : Type} (s : List α) : px s (fun _ => false) = false := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [px_cons, ih]

theorem px_symm {α : Type} (s : List α) (f : α → α → Bool)
    (h : ∀ a b, f a b = f b a) :
    px s (fun a => px s (f a)) = px s (fun a => f a a) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have h' : (fun i => f i a) = f a := funext (fun i => h i a)
    simp only [px_cons, px_xor, ih, h', ← Bool.xor_assoc]
    rw [Bool.xor_assoc (f a a), Bool.xor_self, Bool.xor_false]

theorem px_odd {α : Type} (s : List α) :
    px s (fun _ => true) = decide (s.length % 2 = 1) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [px_cons, ih, List.length_cons]
    by_cases hs : s.length % 2 = 1
    · simp [hs, show (s.length+1)%2 ≠ 1 by omega]
    · simp [hs, show (s.length+1)%2 = 1 by omega]

open Classical in
noncomputable def answer (s : List (Word I)) (y x : Word I) : Bool :=
  px s (fun a => decide (plus x a = y))

theorem delta {s : List (Word I)} (odd : s.length % 2 = 1) (x z : Word I) :
    px s (fun b => answer s (plus z b) x) = @decide (x = z) (Classical.propDecidable _) := by
  classical
  unfold answer
  let f := fun b a => decide (plus x a = plus z b)
  have h : ∀ b a, f b a = f a b := by
    intro b a
    exact decide_eq_decide.mpr (shifted_swap x z a b)
  change px s (fun b => px s (f b)) = _
  rw [px_symm s f h]
  simp only [f,cancel_right]
  by_cases hz : x = z
  · simp [hz,px_odd,odd]
  · simp [hz,px_false]

theorem px_lookup {α : Type} (s : List α) (h : s.Nodup)
    (w : α) (f : α → Bool) :
    px s (fun a => @decide (w = a) (Classical.propDecidable _) && f a) =
      (@decide (w ∈ s) (Classical.propDecidable _) && f w) := by
  classical
  induction s with
  | nil => simp [px_nil]
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp h
    rw [px_cons,ih hs]
    by_cases e : w = a
    · subst w; simp [ha]
    · simp [e]; congr 2 <;> apply Subsingleton.elim

theorem answer_mem {s : List (Word I)} (h : s.Nodup) (x y : Word I) :
    answer s y x = true ↔ plus x y ∈ s := by
  classical
  have hh : ∀ a : Word I, plus x a = y ↔ plus x y = a := by
    intro a
    constructor
    · intro e; rw [←e,plus_cancel]
    · intro e; rw [←e,plus_cancel]
  have hl := px_lookup s h (plus x y) (fun _ => true)
  simp only [Bool.and_true] at hl
  unfold answer
  simp only [hh]
  simpa using congrArg (fun b => b = true) hl


/- All multilinear tests of degree at most q. Enumeration may overcount
   if the list of allowed coordinates repeats an index. -/
def vol : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | n+1, q+1 => vol n (q+1) + vol n q

def mix (i : I) (a b : Test I) : Test I := fun x => a x ^^ (x i && b x)
def fixed (b : Bool) : Test I := fun _ => b
def polys : List I → Nat → List (Test I)
  | [], _ => [fixed false, fixed true]
  | _::_, 0 => [fixed false, fixed true]
  | i::is, q+1 =>
    (polys is (q+1)).flatMap (fun a => (polys is q).map (mix i a))

theorem flat_len {α β : Type} (s : List α) (f : α → List β)
    (k : Nat) (hk : ∀ a, (f a).length = k) :
    (s.flatMap f).length = s.length * k := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp [ih,hk,Nat.add_mul,Nat.add_comm]

theorem poly_len (is : List I) (q : Nat) :
    (polys is q).length = 2 ^ vol is.length q := by
  induction is generalizing q with
  | nil => simp [vol,polys]
  | cons i is ih =>
    cases q with
    | zero => simp [vol,polys]
    | succ q =>
      rw [polys, flat_len _ _ (2^vol is.length q) (by intro a; rw [List.length_map,ih]),
        ih, List.length_cons, vol, Nat.pow_add]

theorem poly_mixed {is : List I} {i : I} {q : Nat} {p : Test I} :
    p ∈ polys (i::is) (q+1) ↔
      ∃ a ∈ polys is (q+1), ∃ b ∈ polys is q, mix i a b = p := by
  simp only [polys,List.mem_flatMap,List.mem_map]

theorem constant_mem (is : List I) (q : Nat) (b : Bool) :
    fixed b ∈ polys is q := by
  induction is generalizing q b with
  | nil => cases b <;> simp [polys]
  | cons i is ih =>
    cases q with
    | zero => cases b <;> simp [polys]
    | succ q =>
      exact poly_mixed.mpr ⟨fixed b,ih _ _,fixed false,ih _ _,by
        funext x; simp [mix,fixed]⟩

theorem constant_iff {p : Test I} :
    p ∈ [fixed false, fixed true] ↔ ∃ b, p = fixed b := by
  constructor
  · intro hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨b,rfl⟩
    cases b <;> simp

def add (a b : Test I) : Test I := fun x => a x ^^ b x

theorem add_const {a b : Test I}
    (ha : a ∈ [fixed false, fixed true]) (hb : b ∈ [fixed false, fixed true]) :
    add a b ∈ [fixed false, fixed true] := by
  obtain ⟨r,rfl⟩ := constant_iff.mp ha
  obtain ⟨s,rfl⟩ := constant_iff.mp hb
  exact constant_iff.mpr ⟨r ^^ s,rfl⟩

theorem add_mem {is : List I} {q : Nat} {p r : Test I}
    (hp : p ∈ polys is q) (hr : r ∈ polys is q) :
    add p r ∈ polys is q := by
  induction is generalizing q p r with
  | nil => simp only [polys] at *; exact add_const hp hr
  | cons i is ih =>
    cases q with
    | zero => simp only [polys] at hp hr ⊢; exact add_const hp hr
    | succ q =>
      obtain ⟨a,ha,b,hb,rfl⟩ := poly_mixed.mp hp
      obtain ⟨c,hc,d,hd,rfl⟩ := poly_mixed.mp hr
      apply poly_mixed.mpr
      refine ⟨add a c,ih ha hc,add b d,ih hb hd,?_⟩
      funext x
      have h0 : ∀ a b c d t : Bool,
        ((a ^^ c) ^^ (t && (b ^^ d))) = ((a ^^ (t && b)) ^^ (c ^^ (t && d))) := by decide
      exact h0 _ _ _ _ _

theorem promote {is : List I} {q : Nat} {p : Test I}
    (hp : p ∈ polys is q) : p ∈ polys is (q+1) := by
  induction is generalizing q p with
  | nil => simp only [polys] at hp ⊢; exact hp
  | cons i is ih =>
    cases q with
    | zero =>
      rw [polys] at hp
      obtain ⟨b,rfl⟩ := constant_iff.mp hp
      exact constant_mem _ _ b
    | succ q =>
      obtain ⟨a,ha,b,hb,rfl⟩ := poly_mixed.mp hp
      exact poly_mixed.mpr ⟨a,ih ha,b,ih hb,rfl⟩


def times (i : I) (p : Test I) : Test I := fun x => x i && p x

theorem times_constant {is : List I} {i : I} (hi : i ∈ is) (b : Bool) :
    times i (fixed b) ∈ polys is 1 := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    apply poly_mixed.mpr
    rcases List.mem_cons.mp hi with h|h
    · subst j
      exact ⟨fixed false,constant_mem _ _ _,fixed b,constant_mem _ _ _,by
        funext x; simp [mix,times,fixed]⟩
    · exact ⟨times i (fixed b),ih h,fixed false,constant_mem _ _ _,by
        funext x; simp [mix,fixed]⟩

theorem times_mem {is : List I} {i : I} {q : Nat} {p : Test I}
    (hi : i ∈ is) (hp : p ∈ polys is q) : times i p ∈ polys is (q+1) := by
  induction is generalizing q p with
  | nil => simp at hi
  | cons j is ih =>
    cases q with
    | zero =>
      rw [polys] at hp
      obtain ⟨b,rfl⟩ := constant_iff.mp hp
      exact times_constant hi b
    | succ q =>
      obtain ⟨a,ha,b,hb,rfl⟩ := poly_mixed.mp hp
      apply poly_mixed.mpr
      rcases List.mem_cons.mp hi with h|h
      · subst j
        refine ⟨fixed false,constant_mem _ _ _, add a b, add_mem ha (promote hb), ?_⟩
        funext x
        cases hv : x i <;> simp [mix,fixed,add,times,hv]
      · refine ⟨times i a,ih h ha,times i b,ih h hb,?_⟩
        funext x
        cases hv : x i <;> simp [mix,times,hv]

/- Strategies can repeat indices, stop early, and use different subtrees. -/
inductive Reads (is : List I) : Nat → Test I → Prop where
  | leaf (q : Nat) (b : Bool) : Reads is q (fixed b)
  | branch {q : Nat} {a b : Test I} (i : I) (hi : i ∈ is)
      (ha : Reads is q a) (hb : Reads is q b) :
      Reads is (q+1) (fun x => if x i then b x else a x)

theorem reads_poly {is : List I} {q : Nat} {p : Test I}
    (h : Reads is q p) : p ∈ polys is q := by
  induction h with
  | leaf q b => exact constant_mem _ _ _
  | @branch q a b i hi _ _ iha ihb =>
    have e : (fun x => if x i then b x else a x) = add a (times i (add a b)) := by
      funext x
      cases hv : x i <;> simp [times,add,hv]
    rw [e]
    exact add_mem (promote iha) (times_mem hi (add_mem iha ihb))

def Fits (is : List I) (q : Nat) (d : List (Word I)) (f : Test I) : Prop :=
  ∃ p ∈ polys is q, ∀ x ∈ d, p x = f x

theorem fits_const (is : List I) (q : Nat) (d : List (Word I)) (b : Bool) :
    Fits is q d (fixed b) := ⟨_,constant_mem _ _ _,by intros; rfl⟩

theorem fits_px {α : Type} {is : List I} {q : Nat} {d : List (Word I)}
    (s : List α) (f : α → Test I) (h : ∀ a ∈ s, Fits is q d (f a)) :
    Fits is q d (fun x => px s (fun a => f a x)) := by
  induction s with
  | nil => exact fits_const is q d false
  | cons a s ih =>
    obtain ⟨p,hp,ep⟩ := h a (by simp)
    obtain ⟨r,hr,er⟩ := ih (by intro b hb; exact h b (List.mem_cons_of_mem a hb))
    refine ⟨add p r, add_mem hp hr, ?_⟩
    intro x hx
    simp only [px_cons,add,ep x hx,er x hx]

theorem all_fit {is : List I} {q : Nat} {d s : List (Word I)}
    (nd : d.Nodup) (odd : s.length % 2 = 1)
    (h : ∀ y, Fits is q d (answer s y)) (f : Test I) : Fits is q d f := by
  classical
  have delta_fit (z : Word I) : Fits is q d (fun x => decide (x = z)) := by
    obtain ⟨p,hp,ep⟩ := fits_px s (fun b => answer s (plus z b)) (by
      intro b _; exact h _)
    exact ⟨p,hp,fun x hx => (ep x hx).trans (delta odd x z)⟩
  have part_fit (z : Word I) : Fits is q d (fun x => decide (x = z) && f z) := by
    cases hv : f z with
    | true => simp only [Bool.and_true]; exact delta_fit z
    | false => simp only [Bool.and_false]; exact fits_const is q d false
  obtain ⟨p,hp,ep⟩ := fits_px d (fun z x => decide (x = z) && f z) (by
    intro z _; exact part_fit _)
  refine ⟨p,hp,?_⟩
  intro x hx
  simp only [ep x hx]
  exact (px_lookup d nd x f).trans (by simp [hx])


theorem len_le {α : Type} {a b : List α} (nd : a.Nodup)
    (h : ∀ x ∈ a, x ∈ b) : a.length ≤ b.length := by
  classical
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    obtain ⟨hx,na⟩ := List.nodup_cons.mp nd
    have hb := h x (by simp)
    have hm : ∀ y ∈ a, y ∈ b.erase x := by
      intro y hy
      have hyx : y ≠ x := by intro he; subst y; contradiction
      exact (List.mem_erase_of_ne hyx).mpr (h y (List.mem_cons_of_mem x hy))
    have hv := ih na hm
    rw [List.length_erase_of_mem hb] at hv
    cases b with
    | nil => simp at hb
    | cons b bs => simp only [List.length_cons] at hv ⊢; omega

def patterns : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (patterns n).map (false :: ·) ++ (patterns n).map (true :: ·)

theorem pat_length (n : Nat) : (patterns n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [patterns,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ]
    omega

theorem pat_nd (n : Nat) : (patterns n).Nodup := by
  induction n with
  | zero => simp [patterns]
  | succ n ih =>
    rw [patterns,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · exact List.pairwise_map.mpr (List.Pairwise.imp
        (by intro a b hab; simpa using hab) ih)
    · exact List.pairwise_map.mpr (List.Pairwise.imp
        (by intro a b hab; simpa using hab) ih)
    · intro a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      simp

theorem patreal {α : Type} {d : List α} (nd : d.Nodup)
    {w : List Bool} (hw : w ∈ patterns d.length) : ∃ f : α → Bool, d.map f = w := by
  classical
  induction d generalizing w with
  | nil =>
    simp only [List.length_nil, patterns, List.mem_singleton] at hw
    exact ⟨fun _ => false, by simp [hw]⟩
  | cons a d ih =>
    obtain ⟨ha,nd'⟩ := List.nodup_cons.mp nd
    simp only [List.length_cons,patterns,List.mem_append,List.mem_map] at hw
    have hx : ∃ b : Bool, ∃ v ∈ patterns d.length, w = b :: v := by
      rcases hw with (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)
      · exact ⟨false,v,hv,rfl⟩
      · exact ⟨true,v,hv,rfl⟩
    obtain ⟨b,v,hv,rfl⟩ := hx
    obtain ⟨f,hf⟩ := ih nd' hv
    refine ⟨fun x => if x = a then b else f x, ?_⟩
    simp only [List.map_cons, ↓reduceIte, List.cons.injEq, true_and]
    rw [← hf]
    apply List.map_inj_left.mpr
    intro x hx
    have e : x ≠ a := by intro he; subst x; contradiction
    simp [e]

theorem fit_volume {is : List I} {q : Nat} {d : List (Word I)}
    (nd : d.Nodup) (h : ∀ f, Fits is q d f) :
    d.length ≤ vol is.length q := by
  have incl : ∀ w ∈ patterns d.length, w ∈ (polys is q).map (fun p => d.map p) := by
    intro w hw
    obtain ⟨f,hf⟩ := patreal nd hw
    obtain ⟨p,hp,ep⟩ := h f
    exact List.mem_map.mpr ⟨p,hp,(List.map_inj_left.mpr ep).trans hf⟩
  have he := len_le (pat_nd _) incl
  rw [pat_length,List.length_map,poly_len] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

theorem cell_bound {is : List I} {q : Nat} {d s : List (Word I)}
    (nd : d.Nodup) (odd : s.length % 2 = 1)
    (sol : ∀ y, ∃ p, Reads is q p ∧ ∀ x ∈ d, p x = answer s y x) :
    d.length ≤ vol is.length q := by
  refine fit_volume nd (all_fit nd odd ?_)
  intro y
  obtain ⟨p,hp,ep⟩ := sol y
  exact ⟨p,reads_poly hp,ep⟩

/- Aggregate a bound on every cell, without assuming a balanced partition. -/
theorem sum_filter {α : Type} (c : α → Nat) (xs : List α) (k : Nat) :
    (xs.filter (fun x => decide (c x < k+1))).length =
    (xs.filter (fun x => decide (c x < k))).length +
    (xs.filter (fun x => decide (c x = k))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases Nat.lt_trichotomy (c x) k with h|h|h
    · simp [h,Nat.ne_of_lt h,Nat.lt_succ_of_lt h,ih]; omega
    · simp [h,ih,Nat.add_assoc]
    · simp [Nat.not_lt.mpr (Nat.le_of_lt h),Ne.symm (Nat.ne_of_lt h),
        Nat.not_lt.mpr (Nat.succ_le_of_lt h),ih]

theorem aggregate {α : Type} (c : α → Nat) (xs : List α) (k v : Nat)
    (h : ∀ i < k, (xs.filter (fun x => decide (c x = i))).length ≤ v) :
    (xs.filter (fun x => decide (c x < k))).length ≤ k * v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_filter,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i e => h i (Nat.lt_succ_of_lt e))) (h k (Nat.lt_succ_self _))

def Solves (is : List I) (s : List (Word I)) (q : Nat) (tag : Word I → Nat) : Prop :=
  ∀ i y, ∃ p, Reads is q p ∧ ∀ x, tag x = i → p x = answer s y x

theorem audit_lower {is : List I} {q b : Nat} {s d : List (Word I)}
    (nd : d.Nodup) (odd : s.length % 2 = 1)
    (tag : Word I → Nat) (bounded : ∀ x, tag x < 2 ^ b)
    (sol : Solves is s q tag) : d.length ≤ 2 ^ b * vol is.length q := by
  have hb : ∀ i < 2 ^ b,
      (d.filter (fun x => decide (tag x = i))).length ≤ vol is.length q := by
    intro i _
    refine cell_bound (nd.sublist List.filter_sublist) odd ?_
    intro y
    obtain ⟨p,hp,ep⟩ := sol i y
    refine ⟨p,hp,?_⟩
    intro x hx
    exact ep x (of_decide_eq_true (List.mem_filter.mp hx).2)
  have hf : d.filter (fun x => decide (tag x < 2 ^ b)) = d :=
    List.filter_eq_self.mpr (fun x _ => decide_eq_true (bounded x))
  have h := aggregate tag d (2^b) _ hb
  rw [hf] at h
  exact h

theorem audit_bits {is : List I} {q b r : Nat} {s d : List (Word I)}
    (nd : d.Nodup) (full : d.length = 2 ^ is.length)
    (odd : s.length % 2 = 1) (tag : Word I → Nat)
    (bounded : ∀ x, tag x < 2 ^ b) (sol : Solves is s q tag)
    (hvol : vol is.length q < 2 ^ (r+1)) : is.length ≤ b+r := by
  have h := audit_lower nd odd tag bounded sol
  rw [full] at h
  have h2 := Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left hvol (by
    exact Nat.pow_pos (by decide : 0 < 2)))
  rw [←Nat.pow_add] at h2
  have h3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
  omega


/- Exact nonadaptive decision certificate: at most one possible match in a
   cell, and a private coordinate pattern witnessing each candidate. -/
def matchesAt (ks : List I) (z : Word I) : Test I :=
  fun x => ks.all (fun i => decide (x i = z i))

theorem match_spec (ks : List I) (x z : Word I) :
    matchesAt ks z x = true ↔ ∀ i ∈ ks, x i = z i := by
  simp [matchesAt,List.all_eq_true]

theorem match_reads {is ks : List I} {q : Nat} (z : Word I)
    (hk : ks.length ≤ q) (hi : ∀ i ∈ ks, i ∈ is) :
    Reads is q (matchesAt ks z) := by
  induction ks generalizing q with
  | nil => exact Reads.leaf q true
  | cons i ks ih =>
    cases q with
    | zero => simp at hk
    | succ q =>
      have htail := ih (by simpa using hk : ks.length ≤ q)
        (fun j hj => hi j (List.mem_cons_of_mem _ hj))
      have hhead := hi i (by simp)
      cases hz : z i with
      | true =>
        have he : matchesAt (i::ks) z =
            (fun x => if x i then matchesAt ks z x else fixed false x) := by
          funext x
          cases hx : x i <;> simp [matchesAt,hz,hx,fixed]
        rw [he]
        exact Reads.branch i hhead (Reads.leaf q false) htail
      | false =>
        have he : matchesAt (i::ks) z =
            (fun x => if x i then fixed false x else matchesAt ks z x) := by
          funext x
          cases hx : x i <;> simp [matchesAt,hz,hx,fixed]
        rw [he]
        exact Reads.branch i hhead htail (Reads.leaf q false)

def PrivateMarkers {J : Type} (is : List I) (q : Nat) (leader : J → Word I) : Prop :=
  ∀ j, ∃ ks : List I, ks.length ≤ q ∧ (∀ i ∈ ks, i ∈ is) ∧
    ∀ k, (∀ i ∈ ks, leader k i = leader j i) → k = j

def Separated {J : Type} (s : List (Word I)) (leader : J → Word I) : Prop :=
  ∀ j k, ∀ a ∈ s, ∀ b ∈ s, plus (leader j) a = plus (leader k) b → j = k

def OffsetCode {J : Type} (tag : Word I → Nat) (synd : Word I → J)
    (leader : J → Word I) : Prop :=
  ∀ x z, tag x = tag z → plus x (leader (synd x)) = plus z (leader (synd z))

theorem same_offset_unique {J : Type} {tag : Word I → Nat} {synd : Word I → J}
    {leader : J → Word I} (hc : OffsetCode tag synd leader)
    {x z : Word I} (ht : tag x = tag z) (he : synd x = synd z) : x = z := by
  have e := hc x z ht
  rw [he] at e
  exact (cancel_right _ _ _).mp e

theorem offset_later (y x a : Word I) :
    plus a (plus x y) = plus (plus x a) y := by
  funext i
  simp only [plus,Bool.xor_assoc]
  exact Bool.xor_left_comm _ _ _

theorem unique_match {J : Type} {s : List (Word I)} {tag : Word I → Nat}
    {synd : Word I → J} {leader : J → Word I}
    (nd : s.Nodup) (hc : OffsetCode tag synd leader) (hs : Separated s leader)
    {x z y : Word I} (ht : tag x = tag z)
    (hx : answer s y x = true) (hz : answer s y z = true) : x = z := by
  apply same_offset_unique hc ht
  apply hs _ _ _ ((answer_mem nd x y).mp hx) _ ((answer_mem nd z y).mp hz)
  rw [offset_later,offset_later,hc x z ht]

theorem private_marker_read {J : Type} {is : List I} {q : Nat}
    {tag : Word I → Nat} {synd : Word I → J} {leader : J → Word I}
    (hc : OffsetCode tag synd leader) (hm : PrivateMarkers is q leader)
    (z : Word I) :
    ∃ p, Reads is q p ∧ ∀ x, tag x = tag z → (p x = true ↔ x = z) := by
  obtain ⟨ks,hk,hi,priv⟩ := hm (synd z)
  refine ⟨matchesAt ks z,match_reads z hk hi,?_⟩
  intro x ht
  rw [match_spec]
  constructor
  · intro he
    apply same_offset_unique hc ht
    apply priv
    intro i hki
    have ha := congrFun (hc x z ht) i
    simp only [plus,he i hki] at ha
    have hbool : ∀ u a b : Bool, (u ^^ a) = (u ^^ b) → a = b := by decide
    exact hbool _ _ _ ha
  · intro he; subst x; intros; rfl

theorem audit_upper {J : Type} {is : List I} {s : List (Word I)} {q : Nat}
    {tag : Word I → Nat} {synd : Word I → J} {leader : J → Word I}
    (nd : s.Nodup) (hc : OffsetCode tag synd leader) (hs : Separated s leader)
    (hm : PrivateMarkers is q leader) : Solves is s q tag := by
  classical
  intro i y
  by_cases h : ∃ z, tag z = i ∧ answer s y z = true
  · obtain ⟨z,ht,hz⟩ := h
    obtain ⟨p,hp,hp'⟩ := private_marker_read hc hm z
    refine ⟨p,hp,?_⟩
    intro x hi
    have htag := hi.trans ht.symm
    apply Bool.eq_iff_iff.mpr
    rw [hp' x htag]
    exact ⟨by intro he; subst x; exact hz,fun hx => unique_match nd hc hs htag hx hz⟩
  · refine ⟨fixed false,Reads.leaf q false,?_⟩
    intro x ht
    cases hx : answer s y x with
    | false => rfl
    | true => exact False.elim (h ⟨x,ht,hx⟩)


/- A large affine fibre obstructs the nonlinear savings. Affine syntax
   allows constants, projections and arbitrary finite XORs. -/
inductive Affine (is : List I) : Test I → Prop where
  | k (b : Bool) : Affine is (fixed b)
  | bit (i : I) (hi : i ∈ is) : Affine is (fun x => x i)
  | sum {a b : Test I} (ha : Affine is a) (hb : Affine is b) : Affine is (add a b)

theorem multiply_affine {is : List I} {q : Nat} {p a : Test I}
    (hp : p ∈ polys is q) (ha : Affine is a) :
    (fun x => a x && p x) ∈ polys is (q+1) := by
  induction ha with
  | k b =>
    cases b with
    | false => simp only [fixed,Bool.false_and]; exact constant_mem _ _ false
    | true => simp only [fixed,Bool.true_and]; exact promote hp
  | bit i hi => exact times_mem hi hp
  | @sum f g _ _ ihf ihg =>
    have he : (fun x => add f g x && p x) =
        add (fun x => f x && p x) (fun x => g x && p x) := by
      funext x
      cases h : p x <;> simp [h,add]
    rw [he]
    exact add_mem ihf ihg

theorem pull_tree {J : Type} {is : List I} {js : List J} {q : Nat}
    {p : Test I} (hp : Reads is q p) {enc : Word J → Word I}
    (aff : ∀ i ∈ is, Affine js (fun x => enc x i)) :
    (fun x => p (enc x)) ∈ polys js q := by
  induction hp with
  | leaf q b => exact constant_mem _ _ b
  | @branch q a b i hi _ _ iha ihb =>
    let f := fun x => a (enc x)
    let g := fun x => b (enc x)
    have he : (fun x => if enc x i then b (enc x) else a (enc x)) =
        add f (fun x => enc x i && add f g x) := by
      funext x
      cases h : enc x i <;> simp [f,g,h,add]
    change (fun x => if enc x i then b (enc x) else a (enc x)) ∈ _
    rw [he]
    exact add_mem (promote iha) (multiply_affine (add_mem iha ihb) (aff i hi))

theorem vol_le (n q : Nat) : vol n q ≤ 2 ^ n := by
  induction n generalizing q with
  | zero => simp [vol]
  | succ n ih =>
    cases q with
    | zero =>
      rw [vol]
      exact Nat.pow_pos (by decide)
    | succ q =>
      rw [vol,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add (ih _) (ih _)

theorem vol_lt {n q : Nat} (hq : q < n) : vol n q < 2 ^ n := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    cases q with
    | zero =>
      rw [vol,Nat.pow_succ]
      have hp := Nat.pow_pos (n:=n) (by decide : 0 < 2)
      omega
    | succ q =>
      rw [vol,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_lt_add_of_le_of_lt (vol_le _ _) (ih (by omega))

theorem affine_fibre {J : Type} {is : List I} {js : List J} {q : Nat}
    {s : List (Word I)} {d : List (Word J)} {tag : Word I → Nat}
    (nd : d.Nodup) (full : d.length = 2 ^ js.length)
    (odd : s.length % 2 = 1) (sol : Solves is s q tag)
    (enc : Word J → Word I) (inj : ∀ x z, enc x = enc z → x = z)
    (aff : ∀ i ∈ is, Affine js (fun x => enc x i))
    (label : Nat) (fibre : ∀ x, tag (enc x) = label) :
    js.length ≤ q := by
  classical
  have ans (y : Word I) : Fits js q d (fun x => answer s y (enc x)) := by
    obtain ⟨p,hp,ep⟩ := sol label y
    exact ⟨_,pull_tree hp aff,fun x _ => ep (enc x) (fibre _)⟩
  have sing (z : Word J) : Fits js q d (fun x => decide (x = z)) := by
    obtain ⟨p,hp,ep⟩ := fits_px s (fun b x => answer s (plus (enc z) b) (enc x)) (by
      intro b _; exact ans _)
    refine ⟨p,hp,?_⟩
    intro x hx
    have e : enc x = enc z ↔ x = z := ⟨inj x z,congrArg enc⟩
    exact (ep x hx).trans ((delta odd (enc x) (enc z)).trans (decide_eq_decide.mpr e))
  have all (f : Test J) : Fits js q d f := by
    have part (z : Word J) : Fits js q d (fun x => decide (x = z) && f z) := by
      cases hv : f z with
      | true => simp only [Bool.and_true]; exact sing z
      | false => simp only [Bool.and_false]; exact fits_const js q d false
    obtain ⟨p,hp,ep⟩ := fits_px d (fun z x => decide (x = z) && f z) (by
      intro z _; exact part _)
    refine ⟨p,hp,?_⟩
    intro x hx
    exact (ep x hx).trans ((px_lookup d nd x f).trans (by simp [hx]))
  have hm := fit_volume nd all
  rw [full] at hm
  exact Nat.le_of_not_gt (fun hn => (Nat.not_le.mpr (vol_lt hn)) hm)

theorem transcript_injective {α : Type} {s : List (Word I)}
    (odd : s.length % 2 = 1) (summary : Word I → α)
    (decode : α → Word I → Bool) (ok : ∀ x y, decode (summary x) y = answer s y x)
    {x z : Word I} (he : summary x = summary z) : x = z := by
  classical
  have hp : ∀ y, answer s y x = answer s y z := by
    intro y; rw [← ok,← ok,he]
  have h := delta odd x z
  simp only [hp,delta odd] at h
  exact of_decide_eq_true (by simpa using h.symm : decide (x = z) = true)


/- A record-side corruption extension. A reply may lie about the requested
   bit but may not change the tag or the later word. -/
inductive Plan (I : Type) where
  | stop (u : Bool)
  | ask (i : I) (left right : Plan I)

inductive Depth (is : List I) : Nat → Plan I → Prop where
  | stop (q : Nat) (u : Bool) : Depth is q (.stop u)
  | ask {q : Nat} {l r : Plan I} (i : I) (hi : i ∈ is)
      (hl : Depth is q l) (hr : Depth is q r) : Depth is (q+1) (.ask i l r)

inductive Possible (x : Word I) : Nat → Plan I → Bool → Prop where
  | stop (k : Nat) (u : Bool) : Possible x k (.stop u) u
  | left {k : Nat} {l r : Plan I} {u : Bool} (i : I) (hx : x i = false)
      (h : Possible x k l u) : Possible x k (.ask i l r) u
  | right {k : Nat} {l r : Plan I} {u : Bool} (i : I) (hx : x i = true)
      (h : Possible x k r u) : Possible x k (.ask i l r) u
  | spendLeft {k : Nat} {l r : Plan I} {u : Bool} (i : I)
      (h : Possible x k l u) : Possible x (k+1) (.ask i l r) u
  | spendRight {k : Nat} {l r : Plan I} {u : Bool} (i : I)
      (h : Possible x k r u) : Possible x (k+1) (.ask i l r) u

theorem couple {is : List I} {q a b : Nat} {p : Plan I}
    (hp : Depth is q p) (hq : q ≤ a+b) (x z : Word I) :
    ∃ u, Possible x a p u ∧ Possible z b p u := by
  induction hp generalizing a b with
  | stop q u => exact ⟨u,.stop _ _,.stop _ _⟩
  | @ask q l r i _ _ _ ihl ihr =>
    cases a with
    | succ a =>
      cases hz : z i with
      | false =>
        obtain ⟨u,hx,hz'⟩ := ihl (a:=a) (b:=b) (by omega)
        exact ⟨u,.spendLeft i hx,.left i hz hz'⟩
      | true =>
        obtain ⟨u,hx,hz'⟩ := ihr (a:=a) (b:=b) (by omega)
        exact ⟨u,.spendRight i hx,.right i hz hz'⟩
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        cases hx : x i with
        | false =>
          obtain ⟨u,hx',hz⟩ := ihl (a:=0) (b:=b) (by omega)
          exact ⟨u,.left i hx hx',.spendLeft i hz⟩
        | true =>
          obtain ⟨u,hx',hz⟩ := ihr (a:=0) (b:=b) (by omega)
          exact ⟨u,.right i hx hx',.spendRight i hz⟩

theorem robust_to_clean {is : List I} {q k : Nat} {p : Plan I}
    (hp : Depth is q p) (d : Word I → Prop) (f : Test I)
    (ok : ∀ x, d x → ∀ u, Possible x k p u → u = f x) :
    ∃ g, Reads is (q-2*k) g ∧ ∀ x, d x → g x = f x := by
  classical
  induction hp generalizing d with
  | stop q u =>
    exact ⟨fixed u,.leaf _ _,fun x hx => ok x hx u (.stop _ _)⟩
  | @ask q l r i hi hl hr ihl ihr =>
    by_cases hq : q+1 ≤ 2*k
    · by_cases hd : ∃ z, d z
      · obtain ⟨z,hz⟩ := hd
        refine ⟨fixed (f z),.leaf _ _,?_⟩
        intro x hx
        obtain ⟨u,hzu,hxu⟩ := couple (Depth.ask i hi hl hr) (a:=k) (b:=k) (by omega) z x
        exact (ok z hz u hzu).symm.trans (ok x hx u hxu)
      · exact ⟨fixed false,.leaf _ _,fun x hx => False.elim (hd ⟨x,hx⟩)⟩
    · obtain ⟨a,ha,ea⟩ := ihl (fun x => d x ∧ x i = false)
        (by intro x hx u hu; exact ok x hx.1 u (.left i hx.2 hu))
      obtain ⟨b,hb,eb⟩ := ihr (fun x => d x ∧ x i = true)
        (by intro x hx u hu; exact ok x hx.1 u (.right i hx.2 hu))
      rw [show q+1-2*k = q-2*k+1 by omega]
      refine ⟨_,Reads.branch i hi ha hb,?_⟩
      intro x hx
      cases hv : x i with
      | false => simpa [hv] using ea x ⟨hx,hv⟩
      | true => simpa [hv] using eb x ⟨hx,hv⟩

theorem corrupt_lower {is : List I} {q k b : Nat} {s d : List (Word I)}
    (nd : d.Nodup) (odd : s.length % 2 = 1)
    (tag : Word I → Nat) (bounded : ∀ x, tag x < 2 ^ b)
    (ok : ∀ i y, ∃ p, Depth is q p ∧
      ∀ x, tag x = i → ∀ u, Possible x k p u → u = answer s y x) :
    d.length ≤ 2 ^ b * vol is.length (q-2*k) := by
  apply audit_lower nd odd tag bounded
  intro i y
  obtain ⟨p,hp,ha⟩ := ok i y
  exact robust_to_clean hp (fun x => tag x = i) (answer s y) ha

theorem vol_zero (n : Nat) : vol n 0 = 1 := by
  cases n <;> rfl

theorem vol_one (n : Nat) : vol n 1 = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vol,ih,vol_zero]

theorem vol_two (n : Nat) : 2 * vol n 2 = n*n+n+2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vol,Nat.mul_add,ih,vol_one]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem vol_three (n : Nat) : 6 * vol n 3 = n*n*n+5*n+6 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vol,Nat.mul_add,ih]
    have e := vol_two n
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega


def Window (n q r : Nat) : Prop := 2^r ≤ vol n q ∧ vol n q < 2^(r+1)

theorem small_windows : Window 124 1 6 ∧ Window 124 2 12 ∧
    Window 922 1 9 ∧ Window 922 2 18 ∧ Window 922 3 26 := by
  have e1 := vol_two 124
  have e2 := vol_two 922
  have e3 := vol_three 922
  unfold Window
  rw [vol_one,vol_one]
  omega

theorem scaled_windows (m : Nat) (hm : 10 ≤ m) :
    Window (29*2^m) 1 (m+4) ∧ Window (29*2^m) 2 (2*m+8) ∧
    Window (29*2^m) 3 (3*m+11) := by
  let p := 2^m
  have hp : 1024 ≤ p := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr hm
  have hp2 : 1024*p ≤ p*p := Nat.mul_le_mul_right p hp
  have hp3 : 1024*(p*p) ≤ p*p*p := by
    rw [Nat.mul_assoc p]
    exact Nat.mul_le_mul_right _ hp
  have v2 := vol_two (29*p)
  have v3 := vol_three (29*p)
  rw [show 29*p*(29*p) = 841*(p*p) by
    rw [Nat.mul_mul_mul_comm]] at v2
  rw [show 29*p*(29*p)*(29*p) = 24389*(p*p*p) by
    rw [Nat.mul_mul_mul_comm 29 p 29 p,Nat.mul_mul_mul_comm (29*29) (p*p) 29 p]] at v3
  unfold Window
  rw [vol_one]
  have cube : (2^m)^3 = p*p*p := by rw [Nat.pow_succ,Nat.pow_two]
  simp only [Nat.pow_add, Nat.mul_comm 2 m, Nat.mul_comm 3 m, Nat.pow_mul,
    Nat.pow_two,cube]
  change (p * 16 ≤ 29*p+1 ∧ 29*p+1 < p*16*2) ∧
    (p*p*256 ≤ vol (29*p) 2 ∧ vol (29*p) 2 < p*p*256*2) ∧
    p*p*p*2048 ≤ vol (29*p) 3 ∧ vol (29*p) 3 < p*p*p*2048*2
  clear cube hm
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · clear hp2 hp3 v2 v3; omega
  · clear hp2 hp3 v2 v3; omega
  · clear hp3 v3; omega
  · clear hp3 v3; omega
  · clear v2; omega
  · clear v2; omega

theorem exact_witness {J : Type} {is : List I} {s d : List (Word I)}
    {r q b : Nat} {tag : Word I → Nat} {synd : Word I → J} {leader : J → Word I}
    (nd : s.Nodup) (odd : s.length % 2 = 1) (nd' : d.Nodup)
    (full : d.length = 2 ^ is.length) (bits : b + r = is.length)
    (hv : Window is.length q r) (range : ∀ x, tag x < 2 ^ b)
    (hc : OffsetCode tag synd leader) (hs : Separated s leader)
    (hm : PrivateMarkers is q leader) :
    ((∀ x, tag x < 2 ^ b) ∧ Solves is s q tag) ∧
    ∀ b' : Nat, ∀ tag' : Word I → Nat, (∀ x, tag' x < 2 ^ b') →
      Solves is s q tag' → b ≤ b' := by
  refine ⟨⟨range,audit_upper nd hc hs hm⟩,?_⟩
  intro b' tag' range' sol
  have h := audit_bits nd' full odd tag' range' sol hv.2
  omega


theorem vol_double (n t : Nat) : vol (n*2) t % 2 = vol n (t/2) % 2 := by
  induction n generalizing t with
  | zero => simp [vol]
  | succ n ih =>
    rw [Nat.succ_mul]
    cases t with
    | zero => simp [vol_zero]
    | succ t =>
      cases t with
      | zero => rw [vol_one]; simp [vol_zero]; omega
      | succ t =>
        have hv : ∀ k, vol (n*2+1) (k+1) = vol (n*2) (k+1) + vol (n*2) k := by
          intro k; rw [vol]
        rw [vol,hv,hv,show (t+1+1)/2 = (t/2)+1 by omega]
        rw [show vol (n+1) (t/2+1) = vol n (t/2+1) + vol n (t/2) by rw [vol]]
        have h₀ := ih t
        have h₂ := ih (t+1+1)
        rw [show (t+1+1)/2 = (t/2)+1 by omega] at h₂
        omega

theorem vol_odd_dyadic (a m t : Nat) (ht : t < 2^m) : vol (a*2^m) t % 2 = 1 := by
  induction m generalizing t with
  | zero =>
    have h : t = 0 := by simpa using ht
    rw [h,vol_zero]
  | succ m ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,vol_double]
    apply ih
    rw [Nat.pow_succ] at ht
    omega

theorem vol_full {n t : Nat} (h : n ≤ t) : vol n t = 2^n := by
  induction n generalizing t with
  | zero => simp [vol]
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t => rw [vol,ih (by omega),ih (by omega),Nat.pow_succ,Nat.mul_two]

def putBit {n : Nat} (b : Bool) (x : Word (Fin n)) : Word (Fin (n+1)) :=
  Fin.cases (motive:=fun _ => Bool) b x

def dropBit {n : Nat} (x : Word (Fin (n+1))) : Word (Fin n) := fun i => x i.succ

theorem head_put {n : Nat} (b : Bool) (x : Word (Fin n)) :
    putBit b x 0 = b := by simp [putBit]

theorem drop_put {n : Nat} (b : Bool) (x : Word (Fin n)) :
    dropBit (putBit b x) = x := by
  funext i; simp [dropBit,putBit]

theorem restore {n : Nat} (x : Word (Fin (n+1))) :
    putBit (x 0) (dropBit x) = x := by
  funext i
  cases i using Fin.cases <;> simp [putBit,dropBit]

theorem put_inj {n : Nat} {b : Bool} {x z : Word (Fin n)}
    (h : putBit b x = putBit b z) : x = z := by
  simpa only [drop_put] using congrArg dropBit h

def weight : {n : Nat} → Word (Fin n) → Nat
  | 0,_ => 0
  | _+1,x => (if x 0 then 1 else 0) + weight (dropBit x)

def ball : (n : Nat) → Nat → List (Word (Fin n))
  | 0,_ => [fun _ => false]
  | n+1,0 => (ball n 0).map (putBit false)
  | n+1,t+1 => (ball n (t+1)).map (putBit false) ++ (ball n t).map (putBit true)

theorem ball_length (n t : Nat) : (ball n t).length = vol n t := by
  induction n generalizing t with
  | zero => simp [ball,vol]
  | succ n ih =>
    cases t with
    | zero => rw [ball,List.length_map,ih,vol_zero,vol_zero]
    | succ t => rw [ball,List.length_append,List.length_map,List.length_map,ih,ih,vol]

theorem put_nd {n : Nat} {s : List (Word (Fin n))} (nd : s.Nodup) (b : Bool) :
    (s.map (putBit b)).Nodup := by
  exact List.pairwise_map.mpr (List.Pairwise.imp (fun h he => h (put_inj he)) nd)

theorem ball_nd (n t : Nat) : (ball n t).Nodup := by
  induction n generalizing t with
  | zero => simp [ball]
  | succ n ih =>
    cases t with
    | zero => rw [ball]; exact put_nd (ih 0) false
    | succ t =>
      rw [ball,List.nodup_append]
      refine ⟨put_nd (ih _) _, put_nd (ih _) _, ?_⟩
      intro x hx z hz
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
      intro h
      have e := congrFun h 0
      simp [head_put] at e

theorem put_mem {n : Nat} {s : List (Word (Fin n))} {b : Bool}
    {x : Word (Fin (n+1))} : x ∈ s.map (putBit b) ↔ x 0 = b ∧ dropBit x ∈ s := by
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    simpa [head_put,drop_put] using ha
  · rintro ⟨h,ht⟩
    exact List.mem_map.mpr ⟨dropBit x,ht,by rw [←h,restore]⟩

theorem ball_spec (n t : Nat) (x : Word (Fin n)) : x ∈ ball n t ↔ weight x ≤ t := by
  induction n generalizing t with
  | zero =>
    have ex : x = (fun _ => false) := funext (fun i => Fin.elim0 i)
    simp [ball,weight,ex]
  | succ n ih =>
    cases t with
    | zero =>
      rw [ball,put_mem,ih,weight]
      cases he : x 0 <;> simp
    | succ t =>
      rw [ball,List.mem_append,put_mem,put_mem,ih,ih,weight]
      cases he : x 0 <;> simp <;> omega

theorem hamming_spec (n t : Nat) (x y : Word (Fin n)) :
    answer (ball n t) y x = true ↔ weight (plus x y) ≤ t := by
  rw [answer_mem (ball_nd n t),ball_spec]


theorem weight_triangle {n : Nat} (x y : Word (Fin n)) :
    weight (plus x y) ≤ weight x + weight y := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have h := ih (dropBit x) (dropBit y)
    have hdrop : dropBit (plus x y) = plus (dropBit x) (dropBit y) := rfl
    simp only [weight,hdrop]
    have hhead : plus x y 0 = (x 0 ^^ y 0) := rfl
    rw [hhead]
    cases hx : x 0 <;> cases hy : y 0 <;> simp <;> omega

theorem weight_separated {J : Type} {n t : Nat} {leader : J → Word (Fin n)}
    (h : ∀ j k, j ≠ k → 2*t < weight (plus (leader j) (leader k))) :
    Separated (ball n t) leader := by
  intro j k a ha b hb he
  have hxa := (ball_spec n t _).mp ha
  have hxb := (ball_spec n t _).mp hb
  have e : plus (leader j) (leader k) = plus a b := by
    funext i
    have hi := congrFun he i
    simp only [plus] at hi ⊢
    have h₀ : ∀ u v a b : Bool, (u ^^ a) = (v ^^ b) → (u ^^ v) = (a ^^ b) := by decide
    exact h₀ _ _ _ _ hi
  apply Classical.byContradiction
  intro hn
  have ht := h j k hn
  rw [e] at ht
  have htri := weight_triangle a b
  omega

theorem hamming_lower {n t q b r : Nat} (odd : vol n t % 2 = 1)
    (hv : Window n q r) (tag : Word (Fin n) → Nat)
    (bounded : ∀ x, tag x < 2^b)
    (ok : Solves (List.finRange n) (ball n t) q tag) : n ≤ b + r := by
  have h := audit_bits (is:=List.finRange n) (q:=q) (r:=r) (ball_nd n n)
    (by rw [ball_length,List.length_finRange,vol_full (Nat.le_refl n)])
    (by rw [ball_length]; exact odd) tag bounded ok
    (by rw [List.length_finRange]; exact hv.2)
  rwa [List.length_finRange] at h

theorem hamming_optimal {J : Type} {n t q b r : Nat}
    {tag : Word (Fin n) → Nat} {synd : Word (Fin n) → J} {leader : J → Word (Fin n)}
    (odd : vol n t % 2 = 1) (hv : Window n q r) (bits : b+r = n)
    (bounded : ∀ x, tag x < 2^b)
    (hc : OffsetCode tag synd leader)
    (hdist : ∀ j k, j ≠ k → 2*t < weight (plus (leader j) (leader k)))
    (hm : PrivateMarkers (List.finRange n) q leader) :
    ((∀ x, tag x < 2^b) ∧ Solves (List.finRange n) (ball n t) q tag) ∧
    ∀ b' : Nat, ∀ tag' : Word (Fin n) → Nat, (∀ x, tag' x < 2^b') →
      Solves (List.finRange n) (ball n t) q tag' → b ≤ b' := by
  exact exact_witness (r:=r) (ball_nd n t) (by rw [ball_length]; exact odd)
    (ball_nd n n) (by rw [ball_length,List.length_finRange,vol_full (Nat.le_refl n)])
    (by rw [List.length_finRange]; exact bits)
    (by rw [List.length_finRange]; exact hv)
    bounded hc (weight_separated hdist) hm

theorem dyadic_converse {m t q b : Nat} (hm : 10 ≤ m) (ht : t < 2^m)
    (tag : Word (Fin (29*2^m)) → Nat) (bounded : ∀ x, tag x < 2^b)
    (ok : Solves (List.finRange (29*2^m)) (ball (29*2^m) t) q tag) :
    (q = 1 → 29*2^m ≤ b + (m+4)) ∧
    (q = 2 → 29*2^m ≤ b + (2*m+8)) ∧
    (q = 3 → 29*2^m ≤ b + (3*m+11)) := by
  have ho := vol_odd_dyadic 29 m t ht
  obtain ⟨ha,hb,hc⟩ := scaled_windows m hm
  refine ⟨?_,?_,?_⟩
  · intro h; subst q; exact hamming_lower ho ha tag bounded ok
  · intro h; subst q; exact hamming_lower ho hb tag bounded ok
  · intro h; subst q; exact hamming_lower ho hc tag bounded ok

end Lineage
