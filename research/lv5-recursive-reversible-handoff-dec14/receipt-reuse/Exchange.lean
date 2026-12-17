import Std

/-! Delayed-vertex receipts: a strategy-free exchange rule for all finite horizons.
    Public context contains the request prefix, not the outputs or old readings.
    The first game is an outer relaxation; the second gives an executable
    information pattern via binary refinements and pair decoding. -/
namespace Receipt
set_option maxHeartbeats 2000000

abbrev Word (n : Nat) := Fin n → Bool

def consBit {n : Nat} (b : Bool) (x : Word n) : Word (n+1) :=
  fun i => Fin.cases b x i

def words : (n : Nat) → List (Word n)
  | 0 => [fun _ => false]
  | n+1 => (words n).map (consBit false) ++ (words n).map (consBit true)

theorem cons_inj {n : Nat} (b : Bool) : Function.Injective (@consBit n b) := by
  intro x y h
  funext i
  simpa only [consBit, Fin.cases_succ] using congrFun h i.succ

theorem map_inj_list {U V : Type} {l : List U} (hn : l.Nodup)
    (f : U → V) (hin : Function.Injective f) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hn.2⟩
    intro h
    obtain ⟨y,hy,hf⟩ := List.mem_map.mp h
    exact hn.1 ((hin hf) ▸ hy)

theorem words_distinct (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨map_inj_list ih _ (cons_inj false), map_inj_list ih _ (cons_inj true), ?_⟩
    intro x hx y hy heq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    have h := congrFun heq 0
    simp [consBit] at h

theorem words_complete {n : Nat} (x : Word n) : x ∈ words n := by
  induction n with
  | zero =>
    simp only [words, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    have hx : consBit (x 0) (fun i => x i.succ) = x := by
      funext j
      cases j using Fin.cases <;> simp [consBit]
    rw [words, List.mem_append]
    cases h : x 0 with
    | false => exact Or.inl (List.mem_map.mpr ⟨_,ih (fun i => x i.succ),h ▸ hx⟩)
    | true => exact Or.inr (List.mem_map.mpr ⟨_,ih (fun i => x i.succ),h ▸ hx⟩)

theorem words_size (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => simp [words]
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

def pairs {U V : Type} (us : List U) (vs : List V) : List (U × V) :=
  us.flatMap (fun u => vs.map (Prod.mk u))

theorem pairs_size {U V : Type} (us : List U) (vs : List V) :
    (pairs us vs).length = us.length * vs.length := by
  induction us with
  | nil => simp [pairs]
  | cons u us ih =>
    change ((vs.map (Prod.mk u)) ++ pairs us vs).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem pairs_mem {U V : Type} {a : U} {b : V} {us : List U} {vs : List V}
    (ha : a ∈ us) (hb : b ∈ vs) : (a,b) ∈ pairs us vs :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem inject_size {n m a : Nat} (g : Word n → Word m × Word a)
    (hin : Function.Injective g) : 2^n ≤ 2^m * 2^a := by
  have hsub : (words n).map g ⊆ pairs (words m) (words a) := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact pairs_mem (words_complete (g y).1) (words_complete (g y).2)
  have h := (map_inj_list (words_distinct n) g hin).length_le_of_subset hsub
  simpa only [List.length_map, pairs_size, words_size] using h

theorem inject_full {n m a : Nat} (heq : n=m+a) (g : Word n → Word m × Word a)
    (hin : Function.Injective g) (p : Word m × Word a) : ∃ x, g x = p := by
  apply Classical.byContradiction
  intro hex
  have hn : (p :: (words n).map g).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_,map_inj_list (words_distinct n) g hin⟩
    intro h
    obtain ⟨x,_,hx⟩ := List.mem_map.mp h
    exact hex ⟨x,hx⟩
  have hsub : p :: (words n).map g ⊆ pairs (words m) (words a) := by
    intro x _
    exact pairs_mem (words_complete x.1) (words_complete x.2)
  have h := hn.length_le_of_subset hsub
  simp only [List.length_cons,List.length_map,pairs_size,words_size,heq,Nat.pow_add] at h
  omega

structure Graph (n : Nat) where
  e : Fin n → Fin n → Prop
  symm : ∀ i j, e i j → e j i
  irr : ∀ i, ¬ e i i

variable {n m a : Nat}
abbrev Nodes (n : Nat) := List (Fin n)

def Indep (G : Graph n) (I : Nodes n) : Prop :=
  I.Nodup ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.e i j

def Upper (G : Graph n) (a : Nat) : Prop :=
  ∀ I, Indep G I → I.length ≤ a

def MaxSet (G : Graph n) (a : Nat) (I : Nodes n) : Prop :=
  Indep G I ∧ I.length = a

theorem bounded_best {U : Type} (P : U → Prop) (w : U → Nat)
    (b : Nat) (cap : ∀ x, P x → w x ≤ b) (feas : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → w y ≤ w x := by
  induction b with
  | zero =>
    obtain ⟨x,hx⟩ := feas
    refine ⟨x,hx,?_⟩
    intro y hy
    have := cap y hy
    omega
  | succ b ih =>
    by_cases he : ∃ x, P x ∧ w x = b+1
    · obtain ⟨x,hx,hw⟩ := he
      exact ⟨x,hx,fun y hy => hw.symm ▸ cap y hy⟩
    · apply ih
      intro x hx
      have := cap x hx
      have hn : w x ≠ b+1 := fun h => he ⟨x,hx,h⟩
      omega

theorem alpha_exists (G : Graph n) : ∃ a I, MaxSet G a I ∧ Upper G a ∧ a ≤ n := by
  have hcap : ∀ I, Indep G I → I.length ≤ n := by
    intro I hi
    have hsub : I ⊆ List.finRange n := fun {_} _ => List.mem_finRange _
    simpa using hi.1.length_le_of_subset hsub
  obtain ⟨I,hi,h⟩ := bounded_best (Indep G) List.length n hcap
    ⟨[],by simp [Indep]⟩
  exact ⟨I.length,I,⟨hi,rfl⟩,h,hcap I hi⟩

def Vary (f : Word n → Word m) (s : Word m) (i : Fin n) : Prop :=
  ∃ x y, f x = s ∧ f y = s ∧ x i ≠ y i

def Refines {L : Type} (f : Word n → Word m) (g : Word n → L) : Prop :=
  ∃ r : Word n → Bool, ∀ x y, f x = f y → r x = r y → g x = g y

def Readable (G : Graph n) (f : Word n → Word m) : Prop :=
  ∀ i j, G.e i j → Refines f (fun x => (x i, x j))

def FixedAt {L : Type} (f : Word n → Word m) (g : Word n → L) (i : Fin n) : Prop :=
  ∀ s, Vary f s i → ∀ x y, f x=s → f y=s → x i = y i → g x = g y

theorem one_bit_collapse {L : Type} {f : Word n → Word m} {g : Word n → L}
    {i : Fin n} (h : Refines f g) (hi : ∀ x y, g x=g y → x i = y i) :
    FixedAt f g i := by
  obtain ⟨r,hr⟩ := h
  intro s hv x y hx hy hxy
  obtain ⟨u,v,hu,hv,hne⟩ := hv
  have ex : ∃ z, f z=s ∧ z i ≠ x i := by
    by_cases hs : u i = x i
    · exact ⟨v,hv,fun h => hne (hs.trans h.symm)⟩
    · exact ⟨u,hu,hs⟩
  obtain ⟨z,hz,hd⟩ := ex
  have hn : r z ≠ r x := fun he => hd (hi z x (hr z x (hz.trans hx.symm) he))
  have hp : r z ≠ r y := fun he =>
    hd ((hi z y (hr z y (hz.trans hy.symm) he)).trans hxy.symm)
  apply hr x y (hx.trans hy.symm)
  cases he : r z <;> cases hx' : r x <;> cases hy' : r y <;> simp_all

def Seed (G : Graph n) (f : Word n → Word m) (s : Word m) (I : Nodes n) : Prop :=
  Indep G I ∧ ∀ i ∈ I, Vary f s i

def Rep (G : Graph n) (f : Word n → Word m) (s : Word m) (I : Nodes n) : Prop :=
  Seed G f s I ∧ ∀ i, Vary f s i → i ∈ I ∨ ∃ j ∈ I, G.e j i

theorem rep_extend {G : Graph n} {f : Word n → Word m} {s : Word m}
    (ha : Upper G a) {J : Nodes n} (hj : Seed G f s J) :
    ∃ I, J ⊆ I ∧ Rep G f s I := by
  let P : Nodes n → Prop := fun L => J ⊆ L ∧ Seed G f s L
  obtain ⟨I,⟨hsub,hi⟩,hb⟩ := bounded_best P List.length a
    (fun L h => ha L h.2.1) ⟨J,fun {_} h => h,hj⟩
  refine ⟨I,hsub,hi,?_⟩
  intro i hv
  apply Classical.byContradiction
  intro h
  have hn : i ∉ I := fun hx => h (Or.inl hx)
  have hne : ∀ j ∈ I, ¬ G.e j i := fun j hj he => h (Or.inr ⟨j,hj,he⟩)
  have ind : Indep G (i::I) := by
    refine ⟨List.nodup_cons.mpr ⟨hn,hi.1.1⟩,?_⟩
    intro u hu v hv
    rcases List.mem_cons.mp hu with rfl|h1 <;> rcases List.mem_cons.mp hv with rfl|h2
    · exact G.irr _
    · exact fun h0 => hne _ h2 (G.symm _ _ h0)
    · exact hne _ h1
    · exact hi.1.2 _ h1 _ h2
  have p : P (i::I) := by
    refine ⟨fun {_} hu => List.mem_cons.mpr (Or.inr (hsub hu)),ind,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|h1
    · exact hv
    · exact hi.2 _ h1
  have := hb (i::I) p
  simp at this
  omega

theorem rep_any {G : Graph n} (ha : Upper G a) (f : Word n → Word m)
    (s : Word m) : ∃ I, Rep G f s I := by
  have h : Seed G f s [] := by simp [Seed,Indep]
  obtain ⟨I,_,hr⟩ := rep_extend ha h
  exact ⟨I,hr⟩

theorem rep_separates {G : Graph n} {f : Word n → Word m}
    (hr : Readable G f) {I : Nodes n} {s : Word m} (hp : Rep G f s I)
    {x y : Word n} (hx : f x=s) (hy : f y=s) (hag : ∀ i ∈ I, x i = y i) : x=y := by
  funext i
  apply Classical.byContradiction
  intro h
  have hv : Vary f s i := ⟨x,y,hx,hy,h⟩
  rcases hp.2 i hv with hm|⟨j,hj,he⟩
  · exact h (hag i hm)
  · have hf : FixedAt f (fun z => (z j,z i)) j :=
      one_bit_collapse (hr j i he) (fun _ _ e => congrArg Prod.fst e)
    exact h (congrArg Prod.snd (hf s (hp.1.2 _ hj) x y hx hy (hag j hj)))

def pack (I : Nodes n) (k : Nat) (x : Word n) : Word k :=
  fun i => if h : i.val < I.length then x I[i.val] else false

theorem pack_exact {I : Nodes n} {k : Nat} (hi : I.length ≤ k) {x y : Word n} :
    pack I k x = pack I k y ↔ ∀ i ∈ I, x i = y i := by
  constructor
  · intro he i him
    obtain ⟨j,hj,hval⟩ := List.getElem_of_mem him
    have hn := congrFun he ⟨j,Nat.lt_of_lt_of_le hj hi⟩
    simpa only [pack, dite_eq_left hj,hval] using hn
  · intro h
    funext j
    simp only [pack]
    split
    next hu => exact h _ (List.getElem_mem hu)
    next => rfl

def together (f : Word n → Word m) (R : Word m → Nodes n) (k : Nat)
    (x : Word n) : Word m × Word k := (f x, pack (R (f x)) k x)

theorem compress_inj {G : Graph n} {f : Word n → Word m}
    (hr : Readable G f) (ha : Upper G a) {R : Word m → Nodes n}
    (hp : ∀ s, Rep G f s (R s)) : Function.Injective (together f R a) := by
  intro x y he
  have h1 : f x=f y := congrArg Prod.fst he
  have h2 : pack (R (f x)) a x = pack (R (f y)) a y := congrArg Prod.snd he
  rw [h1] at h2
  exact rep_separates hr (hp (f y)) h1 rfl ((pack_exact (ha _ (hp _).1.1)).mp h2)

theorem first_cut {G : Graph n} {f : Word n → Word m}
    (hr : Readable G f) (ha : Upper G a) : n ≤ m + a := by
  let R := fun s => Classical.choose (rep_any ha f s)
  have hp : ∀ s, Rep G f s (R s) := fun s => Classical.choose_spec (rep_any ha f s)
  have h := inject_size _ (compress_inj hr ha hp)
  rw [← Nat.pow_add] at h
  exact Nat.le_of_not_lt (fun hn => Nat.not_le_of_lt (Nat.pow_lt_pow_right
    (show 1 < (2:Nat) by decide) hn) h)

def Full (f : Word n → Word m) (s : Word m) (I : Nodes n) : Prop :=
  ∀ w : Word n, ∃ x, f x=s ∧ ∀ i ∈ I, x i=w i

theorem tight_fiber {G : Graph n} {f : Word n → Word m}
    (hr : Readable G f) (ha : Upper G a) (heq : n=m+a)
    {s : Word m} {I : Nodes n} (hI : Rep G f s I) :
    MaxSet G a I ∧ Full f s I := by
  classical
  let R := fun u => if u=s then I else Classical.choose (rep_any ha f u)
  have hp : ∀ u, Rep G f u (R u) := by
    intro u
    unfold R
    split
    next h => exact h.symm ▸ hI
    next => exact Classical.choose_spec (rep_any ha f u)
  have hcover : ∀ w : Word a, ∃ x, f x=s ∧ pack I a x = w := by
    intro w
    obtain ⟨x,hx⟩ := inject_full heq _ (compress_inj hr ha hp) (s,w)
    have h1 : f x=s := congrArg Prod.fst hx
    have h2 : pack (R (f x)) a x = w := congrArg Prod.snd hx
    exact ⟨x,h1,by simpa [R,h1] using h2⟩
  have hle := ha _ hI.1.1
  refine ⟨⟨hI.1.1,?_⟩,?_⟩
  · apply Nat.le_antisymm hle
    apply Nat.le_of_not_lt
    intro hlt
    obtain ⟨x,_,hx⟩ := hcover (fun _ => true)
    have h := congrFun hx ⟨I.length,hlt⟩
    simp [pack] at h
  · intro w
    obtain ⟨x,hx,hu⟩ := hcover (pack I a w)
    exact ⟨x,hx,(pack_exact hle).mp hu⟩

def Pins (g : Word n → Word m) (i j : Fin n) : Prop :=
  ∀ x y, g x=g y → x i=y i ∧ x j=y j

/-- The last two-bit pair can be decoded at the terminal cut when m ≥ 2.
    All other cuts have m bits. Every binary measurement may be nonlinear. -/
def Can (G : Graph n) : Nat → (Word n → Word m) → Prop
  | 0, f => Readable G f
  | t+1, f => Readable G f ∧ ∀ i j, G.e i j →
      ∃ g, Pins g i j ∧ Refines f g ∧ Can G t g

/-- Relax transitions where neither endpoint varies: no refinement test then.
    A saturated adversarial transcript also induces this outer game. -/
def Outer (G : Graph n) : Nat → (Word n → Word m) → Prop
  | 0, f => Readable G f
  | t+1, f => Readable G f ∧ ∀ i j, G.e i j →
      ∃ g, Pins g i j ∧ FixedAt f g i ∧ Outer G t g

theorem outer_of_can {G : Graph n} {f : Word n → Word m} {t : Nat} :
    Can G t f → Outer G t f := by
  induction t generalizing f with
  | zero => exact fun h => h
  | succ t ih =>
    intro h
    refine ⟨h.1,?_⟩
    intro i j he
    obtain ⟨g,hp,hr,hc⟩ := h.2 i j he
    exact ⟨g,hp,one_bit_collapse hr (fun x y h => (hp x y h).1),ih hc⟩

theorem outer_readable {G : Graph n} {f : Word n → Word m} {t : Nat}
    (ho : Outer G t f) : Readable G f := by
  cases t with
  | zero => exact ho
  | succ t => exact ho.1

theorem outer_trunc {G : Graph n} {f : Word n → Word m} {t : Nat}
    (ho : Outer G (t+1) f) : Outer G t f := by
  induction t generalizing f with
  | zero => exact ho.1
  | succ t ih =>
    refine ⟨ho.1,?_⟩
    intro i j he
    obtain ⟨g,hp,hf,h⟩ := ho.2 i j he
    exact ⟨g,hp,hf,ih h⟩

def Swap (I J : Nodes n) (i j : Fin n) : Prop :=
  i ∉ J ∧ j ∉ J ∧ ∀ u ∈ I, u ≠ i → u ∈ J

/-- Index t denotes t required transitions, then the final query. -/
def Live (G : Graph n) (a : Nat) : Nat → Nodes n → Prop
  | 0, I => MaxSet G a I
  | t+1, I => Live G a t I ∧ ∀ i ∈ I, ∀ j, G.e i j →
      ∃ J, Swap I J i j ∧ Live G a t J

theorem live_max {G : Graph n} {I : Nodes n} {t : Nat} (h : Live G a t I) :
    MaxSet G a I := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih h.1

theorem swap_seed {G : Graph n} {f g : Word n → Word m}
    {I : Nodes n} {s : Word m} (hi : Indep G I) (hf : Full f s I)
    {i : Fin n} (hit : i ∈ I) (hfix : FixedAt f g i) :
    ∃ u : Word m, Seed G g u (I.filter (fun t => decide (t ≠ i))) := by
  obtain ⟨x,hx,he⟩ := hf (fun _ => false)
  obtain ⟨z,hz,hz1⟩ := hf (fun _ => true)
  have hv : Vary f s i := ⟨x,z,hx,hz,by simp [he i hit,hz1 i hit]⟩
  refine ⟨g x,⟨hi.1.sublist List.filter_sublist,?_⟩,?_⟩
  · intro u hu v hv
    exact hi.2 _ (List.mem_filter.mp hu).1 _ (List.mem_filter.mp hv).1
  · intro u hu
    obtain ⟨hm,hd⟩ := List.mem_filter.mp hu
    have hne : u ≠ i := of_decide_eq_true hd
    obtain ⟨y,hy,hy1⟩ := hf (fun t => decide (t ≠ i))
    have eq : g y=g x := hfix s hv y x hy hx (by simp [he i hit,hy1 i hit])
    exact ⟨x,y,rfl,eq,by simp [he u hm,hy1 u hm,hne]⟩

theorem live_of_full {G : Graph n} {f : Word n → Word m} (ha : Upper G a)
    (heq : n=m+a) {t : Nat} (ho : Outer G t f) {s : Word m} {I : Nodes n}
    (hI : MaxSet G a I) (hf : Full f s I) : Live G a t I := by
  induction t generalizing f s I with
  | zero => exact hI
  | succ t ih =>
    refine ⟨ih (outer_trunc ho) hI hf,?_⟩
    intro i hit j hed
    obtain ⟨g,hp,hfix,hgo⟩ := ho.2 i j hed
    obtain ⟨u,hs⟩ := swap_seed hI.1 hf hit hfix
    obtain ⟨J,hsub,hr⟩ := rep_extend ha hs
    obtain ⟨hmj,hfj⟩ := tight_fiber (outer_readable hgo) ha heq hr
    have hno : i ∉ J := by
      intro h
      obtain ⟨x,y,hx,hy,hne⟩ := hr.1.2 i h
      exact hne (hp x y (hx.trans hy.symm)).1
    have hn2 : j ∉ J := by
      intro h
      obtain ⟨x,y,hx,hy,hne⟩ := hr.1.2 j h
      exact hne (hp x y (hx.trans hy.symm)).2
    refine ⟨J,⟨hno,hn2,?_⟩,ih hgo hmj hfj⟩
    intro k hk hne
    exact hsub (List.mem_filter.mpr ⟨hk,decide_eq_true hne⟩)

theorem necessity {G : Graph n} (ha : Upper G a) (heq : n=m+a) {t : Nat}
    (ho : ∃ f : Word n → Word m, Outer G t f) : ∃ I, Live G a t I := by
  obtain ⟨f,hf⟩ := ho
  obtain ⟨I,hr⟩ := rep_any ha f (fun _ => false)
  obtain ⟨hm,hfull⟩ := tight_fiber (outer_readable hf) ha heq hr
  exact ⟨I,live_of_full ha heq hf hm hfull⟩

def other (I : Nodes n) : Nodes n :=
  (List.finRange n).filter (fun i => decide (i ∉ I))

theorem count_split {T : Type} (p : T → Prop) [DecidablePred p] (l : List T) :
    (l.filter (fun i => decide (p i))).length +
    (l.filter (fun i => decide (¬p i))).length = l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h : p i <;> simp [h] at * <;> omega

theorem other_size {I : Nodes n} (hn : I.Nodup) : (other I).length + I.length ≤ n := by
  have h : I ⊆ (List.finRange n).filter (fun i => decide (i ∈ I)) :=
    fun {i} hi => List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hi⟩
  have h1 := hn.length_le_of_subset h
  have h2 := count_split (fun i => i ∈ I) (List.finRange n)
  rw [List.length_finRange] at h2
  unfold other
  omega

def mask (I : Nodes n) (m : Nat) := pack (other I) m

theorem mask_eq {I : Nodes n} (hn : I.Nodup) (hb : n ≤ m+I.length) (x y : Word n) :
    mask I m x = mask I m y ↔ ∀ k, k ∉ I → x k=y k := by
  have hl := other_size hn
  unfold mask
  rw [pack_exact (by omega : (other I).length ≤ m)]
  constructor
  · intro h k hk
    exact h k (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hk⟩)
  · intro h k hk
    exact h k (of_decide_eq_true (List.mem_filter.mp hk).2)

theorem mask_reads {G : Graph n} {I : Nodes n} (hi : Indep G I)
    (hb : n ≤ m+I.length) : Readable G (mask I m) := by
  intro i j he
  by_cases hit : i ∈ I
  · have hn : j ∉ I := fun hj => hi.2 i hit j hj he
    exact ⟨fun x => x i,fun x y h hr =>
      Prod.ext hr ((mask_eq hi.1 hb x y).mp h j hn)⟩
  · exact ⟨fun x => x j,fun x y h hr =>
      Prod.ext ((mask_eq hi.1 hb x y).mp h i hit) hr⟩

def Move (I J : Nodes n) (i j : Fin n) : Prop :=
  i ∉ J ∧ j ∉ J ∧ ∀ k ∈ I, k ≠ i → k ≠ j → k ∈ J

theorem mask_step {G : Graph n} {I J : Nodes n} {i j : Fin n} (he : G.e i j)
    (hi : Indep G I) (hb : n ≤ m+I.length) (hj : Indep G J)
    (hc : n ≤ m+J.length) (hm : Move I J i j) :
    Pins (mask J m) i j ∧ Refines (mask I m) (mask J m) := by
  constructor
  · intro x y h
    exact ⟨(mask_eq hj.1 hc x y).mp h i hm.1,(mask_eq hj.1 hc x y).mp h j hm.2.1⟩
  · obtain ⟨r,hr⟩ := mask_reads hi hb i j he
    refine ⟨r,?_⟩
    intro x y h hrxy
    have hp := hr x y h hrxy
    apply (mask_eq hj.1 hc x y).mpr
    intro k hk
    by_cases hki : k=i
    · exact hki.symm ▸ (show x i=y i from congrArg Prod.fst hp)
    by_cases hkj : k=j
    · exact hkj.symm ▸ (show x j=y j from congrArg Prod.snd hp)
    exact (mask_eq hi.1 hb x y).mp h k (fun h0 => hk (hm.2.2 _ h0 hki hkj))

theorem live_move {G : Graph n} {I : Nodes n} {t : Nat}
    (h : Live G a (t+1) I) {i j : Fin n} (he : G.e i j) :
    ∃ J, Move I J i j ∧ Live G a t J := by
  by_cases hi : i ∈ I
  · obtain ⟨J,⟨hu,hv,hw⟩,hJ⟩ := h.2 i hi j he
    exact ⟨J,⟨hu,hv,fun k hk hki _ => hw k hk hki⟩,hJ⟩
  by_cases hj : j ∈ I
  · obtain ⟨J,⟨hu,hv,hw⟩,hJ⟩ := h.2 j hj i (G.symm _ _ he)
    exact ⟨J,⟨hv,hu,fun k hk _ hkj => hw k hk hkj⟩,hJ⟩
  exact ⟨I,⟨hi,hj,fun _ hk _ _ => hk⟩,h.1⟩

theorem from_live {G : Graph n} (hb : n ≤ m+a)
    {t : Nat} {I : Nodes n} (h : Live G a t I) : Can G t (mask I m) := by
  induction t generalizing I with
  | zero =>
    have hi := live_max h
    exact mask_reads hi.1 (by rw [hi.2]; exact hb)
  | succ t ih =>
    have hi := live_max h
    have hbi : n ≤ m + I.length := by rw [hi.2]; exact hb
    refine ⟨mask_reads hi.1 hbi,?_⟩
    intro i j he
    obtain ⟨J,hm,hj⟩ := live_move h he
    have hs := live_max hj
    obtain ⟨hp,hr⟩ := mask_step he hi.1 hbi hs.1 (by rw [hs.2]; exact hb) hm
    exact ⟨mask J m,hp,hr,ih hj⟩

theorem tight_exchange {G : Graph n} (ha : Upper G a) (heq : n=m+a) (t : Nat) :
    (∃ f : Word n → Word m, Can G t f) ↔ ∃ I, Live G a t I := by
  constructor
  · rintro ⟨f,hf⟩
    exact necessity ha heq ⟨f,outer_of_can hf⟩
  · rintro ⟨I,h⟩
    exact ⟨mask I m,from_live (Nat.le_of_eq heq) h⟩

theorem spare_move {G : Graph n} {I : Nodes n} (hi : Indep G I)
    {i j : Fin n} (he : G.e i j) :
    ∃ K : Nodes n, K ⊆ I ∧ Indep G K ∧ I.length ≤ K.length+1 ∧ Move I K i j := by
  by_cases hit : i ∈ I
  · have hn : j ∉ I := fun hj => hi.2 i hit j hj he
    refine ⟨I.erase i,List.erase_subset,⟨hi.1.erase i,?_⟩,?_,hi.1.not_mem_erase,
            fun hk => hn (List.erase_subset hk),?_⟩
    · intro u hu v hv
      exact hi.2 u (List.erase_subset hu) v (List.erase_subset hv)
    · rw [List.length_erase]; split <;> omega
    · intro k hk hki _
      exact (List.mem_erase_of_ne hki).mpr hk
  · refine ⟨I.erase j,List.erase_subset,⟨hi.1.erase j,?_⟩,?_,
            fun hk => hit (List.erase_subset hk),hi.1.not_mem_erase,?_⟩
    · intro u hu v hv
      exact hi.2 u (List.erase_subset hu) v (List.erase_subset hv)
    · rw [List.length_erase]; split <;> omega
    · intro k hk _ hkj
      exact (List.mem_erase_of_ne hkj).mpr hk

theorem one_spare {G : Graph n} {I : Nodes n} (hi : Indep G I)
    (hb : n ≤ m + I.length) (t : Nat) : Can G t (mask I (m+1)) := by
  suffices ∀ J : Nodes n, J ⊆ I → Indep G J → n ≤ m+1+J.length →
      Can G t (mask J (m+1)) from this I (fun {_} h => h) hi (by omega)
  induction t with
  | zero =>
    intro J _ hj hbj
    exact mask_reads hj hbj
  | succ t ih =>
    intro J hsub hj hbj
    refine ⟨mask_reads hj hbj,?_⟩
    intro i j he
    obtain ⟨K,hki,hk,hl,hmove⟩ := spare_move hi he
    have hbk : n ≤ m+1+K.length := by omega
    have hm : Move J K i j :=
      ⟨hmove.1,hmove.2.1,fun k hk h1 h2 => hmove.2.2 k (hsub hk) h1 h2⟩
    obtain ⟨hp,hr⟩ := mask_step he hj hbj hk hbk hm
    exact ⟨mask K (m+1),hp,hr,ih K hki hk hbk⟩

theorem frontier {G : Graph n} (ha : Upper G a) {I : Nodes n}
    (hi : MaxSet G a I) (m t : Nat) :
    (∃ f : Word n → Word m, Can G t f) ↔
    n < m+a ∨ (n=m+a ∧ ∃ J, Live G a t J) := by
  constructor
  · rintro ⟨f,hf⟩
    have hn := first_cut (outer_readable (outer_of_can hf)) ha
    rcases Nat.lt_or_eq_of_le hn with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h,(tight_exchange ha h t).mp ⟨f,hf⟩⟩
  · rintro (h|⟨he,h⟩)
    · have hn := hi.2
      have hu : a ≤ n := by
        have hsub : I ⊆ List.finRange n := fun {_} _ => List.mem_finRange _
        have hh := hi.1.1.length_le_of_subset hsub
        rw [List.length_finRange] at hh
        omega
      cases m with
      | zero => omega
      | succ r => exact ⟨_,one_spare hi.1 (by omega : n ≤ r+I.length) t⟩
    · exact (tight_exchange ha he t).mpr h

end Receipt
