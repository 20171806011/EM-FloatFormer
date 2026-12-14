import Init

/-!
Late choice of a binary sensing plane. The encoder sees (x,y).
It first locks an old label; a nonzero mode r and parity masks u,v
are disclosed only afterwards. A probe asks a linear form of view r x y.
No assumption of linearity is made on the old encoding unless noted.
-/
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
namespace Plane

structure V where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq

instance decV (P : V → Prop) [DecidablePred P] : Decidable (∀ v, P v) :=
  decidable_of_iff (∀ a b c : Bool, P ⟨a,b,c⟩)
    ⟨fun h v => by cases v; apply h, fun h a b c => h ⟨a,b,c⟩⟩

def O : V := ⟨false,false,false⟩
def I : V := ⟨true,false,false⟩
def J : V := ⟨false,true,false⟩
def K : V := ⟨false,false,true⟩
def add (x y : V) : V := ⟨x.a ^^ y.a, x.b ^^ y.b, x.c ^^ y.c⟩
infixl:65 " ⊹ " => add
def dot (x y : V) : Bool := (x.a && y.a) ^^ (x.b && y.b) ^^ (x.c && y.c)
def target (u v x y : V) : Bool := dot u x ^^ dot v y

def view (r x y : V) : V :=
  if r.c then ⟨x.a ^^ (r.a && x.c), x.b ^^ (r.b && x.c), dot r y⟩
  else if r.b then ⟨x.a ^^ (r.a && x.b), x.c, dot r y⟩
  else ⟨x.b, x.c, dot r y⟩

def quad (x : V) : V :=
  ⟨(x.b && x.c) ^^ x.a ^^ x.b ^^ x.c,
   (x.a && x.c) ^^ x.b ^^ x.c, (x.a && x.b) ^^ x.c⟩

def cache (x y : V) : V := y ⊹ quad x

theorem addO : ∀ x : V, x ⊹ O = x := by decide +kernel
theorem addcancel : ∀ x y : V, (x ⊹ y) ⊹ y = x := by decide +kernel
theorem addcomm : ∀ x y : V, x ⊹ y = y ⊹ x := by decide +kernel
theorem addassoc : ∀ x y z : V, (x ⊹ y) ⊹ z = x ⊹ (y ⊹ z) := by decide +kernel
theorem addzero : ∀ x y : V, x ⊹ y = O ↔ x = y := by decide +kernel
theorem dotadd : ∀ x y z : V, dot x (y ⊹ z) = (dot x y ^^ dot x z) := by decide +kernel
theorem dotcomm : ∀ x y : V, dot x y = dot y x := by decide +kernel
theorem dotO : ∀ x : V, dot x O = false := by decide +kernel
theorem dotK : ∀ x : V, dot K x = x.c := by decide +kernel
theorem dotinj (x y : V) (h : ∀ r, dot r x = dot r y) : x = y := by
  have ha := h I
  have hb := h J
  have hc := h K
  cases x; cases y; simp [dot,I,J,K] at ha hb hc; simp [ha,hb,hc]

theorem dotleft (x y z : V) : dot (x ⊹ y) z = (dot x z ^^ dot y z) := by
  rw [dotcomm,dotadd,dotcomm z x,dotcomm z y]

theorem view_add (r x y s t : V) :
    view r (x ⊹ s) (y ⊹ t) = view r x y ⊹ view r s t := by
  have aux (a b c d e : Bool) :
      ((a ^^ b) ^^ (c && (d ^^ e))) = ((a ^^ (c && d)) ^^ (b ^^ (c && e))) := by
    decide +revert
  unfold view
  split
  · rw [dotadd]; simp only [add,aux]
  · split
    · rw [dotadd]; simp only [add,aux]
    · rw [dotadd]; rfl

theorem view_ker : ∀ r x y, r ≠ O →
    (view r x y = O ↔ (x = O ∨ x = r) ∧ dot r y = false) := by decide +kernel

theorem same_view (r x y s t : V) (nz : r ≠ O) :
    view r x y = view r s t ↔
    (x = s ∨ x ⊹ s = r) ∧ dot r (y ⊹ t) = false := by
  rw [← addzero,← view_add,view_ker _ _ _ nz,addzero]

def orth (d : V) : V := if !d.a then I else if !d.b then J else I ⊹ J
theorem orth_ok : ∀ d, orth d ≠ O ∧ dot (orth d) d = false := by decide +kernel

def Safe {A : Type} (E : V → V → A) : Prop :=
  ∀ r x y s t, r ≠ O → E x y = E s t → view r x y = view r s t → x = s ∧ y = t

def Spread {A : Type} (E : V → V → A) : Prop :=
  ∀ x y s t, E x y = E s t → (x = s ∧ y = t) ∨ dot (x ⊹ s) (y ⊹ t) = true

theorem safety_iff {A : Type} (E : V → V → A) : Safe E ↔ Spread E := by
  constructor
  · intro h x y s t he
    by_cases hx : x = s
    · have ho := orth_ok (y ⊹ t)
      exact .inl (h _ _ _ _ _ ho.1 he ((same_view _ _ _ _ _ ho.1).mpr ⟨.inl hx,ho.2⟩))
    · have hn : x ⊹ s ≠ O := fun hh => hx ((addzero x s).mp hh)
      right
      cases hd : dot (x ⊹ s) (y ⊹ t) with
      | true => rfl
      | false => exact False.elim (hx (h _ _ _ _ _ hn he
          ((same_view _ _ _ _ _ hn).mpr ⟨.inr rfl,hd⟩)).1)
  · intro h r x y s t nz he hv
    rcases h _ _ _ _ he with hh | hh
    · exact hh
    · rcases (same_view _ _ _ _ _ nz).mp hv with ⟨hxs|hxs,hd⟩
      · rw [(addzero _ _).mpr hxs,dotcomm,dotO] at hh; contradiction
      · rw [hxs,hd] at hh; contradiction

theorem quad_sep : ∀ x s, x ≠ s → dot (x ⊹ s) (quad x ⊹ quad s) = true := by
  decide +kernel

theorem cache_safe : Safe cache := by
  apply (safety_iff cache).mpr
  intro x y s t he
  have h : (y ⊹ t) = quad x ⊹ quad s := by
    unfold cache at he
    rw [← addcancel y (quad x),he,addcomm t (quad s),addassoc (quad s) t (quad x),
        addassoc (quad s),addcomm t (quad x), addcancel,addcomm]
  by_cases ht : x = s
  · left
    exact ⟨ht,(addzero _ _).mp (h.trans ((addzero _ _).mpr (by rw [ht])))⟩
  · right; rw [h]; exact quad_sep _ _ ht

def points : List V :=
  [O,K,J,J ⊹ K,I,I ⊹ K,I ⊹ J,I ⊹ J ⊹ K]
theorem points_all : ∀ x, x ∈ points := by decide +kernel
theorem points_unique : points.Nodup := by decide +kernel

theorem fixed_inj {A : Type} {E : V → V → A} (h : Safe E) (x : V) :
    Function.Injective (E x) := by
  intro y t ht
  rcases (safety_iff E).mp h x y x t ht with same|bad
  · exact same.2
  · rw [(addzero x x).mpr rfl,dotcomm,dotO] at bad; contradiction

theorem memory_lower {n : Nat} {E : V → V → Fin n} (h : Safe E) : 8 ≤ n := by
  have nd : (points.map (E O)).Nodup :=
    List.pairwise_map.mpr (points_unique.imp (fun ne => (fixed_inj h O).ne ne))
  have sub : points.map (E O) ⊆ List.finRange n := fun _ _ => List.mem_finRange _
  simpa [points] using nd.length_le_of_subset sub

theorem full_surj {g : V → V} (h : Function.Injective g) : Function.Surjective g := by
  intro y
  apply Classical.byContradiction
  intro miss
  have nd : (points.map g).Nodup :=
    List.pairwise_map.mpr (points_unique.imp fun ne => h.ne ne)
  have sub : points.map g ⊆ points.erase y := by
    intro v hv
    obtain ⟨x,_,eq⟩ := List.mem_map.mp hv
    have ne : v ≠ y := fun e => miss ⟨x,eq.trans e⟩
    exact (List.mem_erase_of_ne ne).mpr (points_all v)
  have hn := nd.length_le_of_subset sub
  rw [List.length_map,List.length_erase_of_mem (points_all y)] at hn
  simp [points] at hn


def Packet (f : V → V) : Prop :=
  f O = O ∧ ∀ x y, x ≠ y → dot (x ⊹ y) (f x ⊹ f y) = true

theorem full_graph {E : V → V → V} (s : Safe E) :
    ∃ f : V → V, Packet f ∧ ∀ x, E x (f x) = E O O := by
  let f (x : V) := Classical.choose (full_surj (fixed_inj s x) (E O O))
  have hf (x : V) : E x (f x) = E O O :=
    Classical.choose_spec (full_surj (fixed_inj s x) (E O O))
  refine ⟨f,⟨(fixed_inj s O) (hf O),?_⟩,hf⟩
  intro x y ne
  rcases (safety_iff E).mp s x (f x) y (f y) ((hf x).trans (hf y).symm) with eq|ok
  · exact False.elim (ne eq.1)
  · exact ok

def twist (f : V → V) (x : V) := f x ⊹ quad x

theorem twist_isotropic {f : V → V} (h : Packet f) (x y : V) :
    dot (x ⊹ y) (twist f x ⊹ twist f y) = false := by
  by_cases hx : x = y
  · rw [hx,(addzero _ _).mpr rfl,dotcomm,dotO]
  · have perm : ∀ a b c d : V, (a ⊹ b) ⊹ (c ⊹ d) = (a ⊹ c) ⊹ (b ⊹ d) := by
      intro a b c d
      rw [addassoc,← addassoc b c,addcomm b c,addassoc,addassoc]
    unfold twist
    rw [perm,dotadd,h.2 x y hx,quad_sep _ _ hx]; rfl

theorem twist_alt {f : V → V} (h : Packet f) (x : V) :
    dot x (twist f x) = false := by
  have u := twist_isotropic h x O
  have hz : twist f O = O := by unfold twist; rw [h.1]; rfl
  rwa [hz,addO,addO] at u

theorem twist_sym {f : V → V} (h : Packet f) (x y : V) :
    dot x (twist f y) = dot y (twist f x) := by
  have u := twist_isotropic h x y
  rw [dotleft,dotadd,dotadd,twist_alt h,twist_alt h] at u
  revert u
  cases dot x (twist f y) <;> cases dot y (twist f x) <;> decide

theorem twist_linear {f : V → V} (h : Packet f) (x y : V) :
    twist f (x ⊹ y) = twist f x ⊹ twist f y := by
  apply dotinj
  intro r
  rw [twist_sym h, dotleft, dotadd, twist_sym h x, twist_sym h y]

theorem no_linear_packet {f : V → V} (h : Packet f) :
    ¬ (∀ x y, f (x ⊹ y) = f x ⊹ f y) := by
  intro l
  have b := twist_linear h I J
  unfold twist at b
  rw [l] at b
  have bad : ∀ u v : V, (u ⊹ v) ⊹ quad (I ⊹ J) ≠
      (u ⊹ quad I) ⊹ (v ⊹ quad J) := by decide +kernel
  exact bad _ _ b

theorem no_linear_cache {E : V → V → V} (h : Safe E)
    (linear : ∀ x y s t, E (x ⊹ s) (y ⊹ t) = E x y ⊹ E s t) : False := by
  obtain ⟨f,hf,e⟩ := full_graph h
  apply no_linear_packet hf
  intro x y
  apply fixed_inj h (x ⊹ y)
  rw [e,linear,e,e,← linear O O O O,addO]

def hard (z : V) := z.c ^^ (z.a && z.b)
def input (z : V) : V := ⟨z.a,z.b,hard z⟩
def warp (w z : V) : V := ⟨z.a,z.b,z.c ^^ (w.a && z.a) ^^ (w.b && z.b)⟩
def pull (w r : V) : V := ⟨r.a ^^ (w.a && r.c),r.b ^^ (w.b && r.c),r.c⟩

theorem warp_linear : ∀ w r z, dot r (warp w z) = dot (pull w r) z := by
  decide +kernel

theorem hard_view {f : V → V} (h : Packet f) (z : V) :
    view K (input z) (f (input z)) = warp (twist f K) z := by
  have w := twist_sym h K (input z)
  have c := twist_alt h K
  rw [dotK] at c
  rw [dotK] at w
  have aux : ∀ v y z : V, v.c = false →
      (y ⊹ quad (input z)).c = dot (input z) v →
      view K (input z) y = warp v z := by decide +kernel
  exact aux (twist f K) (f (input z)) z c w

theorem hard_witness {E : V → V → V} (h : Safe E) :
    ∃ y : V → V, ∃ w : V, ∀ z, E (input z) (y z) = E O O ∧
      target K O (input z) (y z) = hard z ∧ view K (input z) (y z) = warp w z := by
  obtain ⟨f,hf,e⟩ := full_graph h
  refine ⟨fun z => f (input z), twist f K, fun z => ⟨e _,?_,hard_view hf z⟩⟩
  unfold target
  rw [dotK,dotcomm O,dotO,Bool.xor_false]; rfl


/- A complete second-stage controller. The label selects a truth table.
   On each mode the three possible independent probe coordinates of
   that table are indexed by V. -/
def liftRoot (r z : V) : V :=
  if r.c then ⟨z.a,z.b,false⟩ else if r.b then ⟨z.a,false,z.b⟩
  else ⟨false,z.a,z.b⟩

def liftX (r m z : V) : V :=
  let u := liftRoot r z
  if dot r (m ⊹ quad u) = z.c then u else u ⊹ r

def lifted (r m u v z : V) : Bool :=
  let x := liftX r m z
  target u v x (m ⊹ quad x)

theorem lift_ok : ∀ r x y, r ≠ O → liftX r (cache x y) (view r x y) = x := by
  decide +kernel

theorem lifted_ok (r u v x y : V) (h : r ≠ O) :
    lifted r (cache x y) u v (view r x y) = target u v x y := by
  unfold lifted
  simp only [lift_ok _ _ _ h]
  unfold cache
  rw [addcancel]

def change (p : V → Bool) (a b : Bool) : Bool :=
  p ⟨a,b,false⟩ ^^ p ⟨a,b,true⟩

def even (p : V → Bool) : Prop := (change p false false ^^ change p true false) =
    (change p false true ^^ change p true true)

theorem pair_change (r m u v : V) (a b : Bool) :
    change (lifted r m u v) a b =
      target u v r (quad (liftRoot r ⟨a,b,false⟩) ⊹
                    quad (liftRoot r ⟨a,b,false⟩ ⊹ r)) := by
  let x := liftRoot r ⟨a,b,false⟩
  have eq : liftRoot r ⟨a,b,true⟩ = x := by
    unfold x liftRoot; split; rfl; split <;> rfl
  have xorSwap (i j k l : Bool) :
      ((i ^^ j) ^^ (k ^^ l)) = ((i ^^ k) ^^ (j ^^ l)) := by decide +revert
  have both :
      (target u v x (m ⊹ quad x) ^^ target u v (x ⊹ r) (m ⊹ quad (x ⊹ r))) =
        target u v r (quad x ⊹ quad (x ⊹ r)) := by
    unfold target
    rw [xorSwap,← dotadd,← dotadd, addcomm x r, ← addassoc, addcomm x r,addcancel]
    have e : ∀ a b c : V, (a ⊹ b) ⊹ (a ⊹ c) = b ⊹ c := by decide +kernel
    rw [e,addcomm r x]
  unfold change lifted liftX
  rw [eq]
  change ((let t := if dot r (m ⊹ quad x) = false then x else x ⊹ r
          target u v t (m ⊹ quad t)) ^^
         (let t := if dot r (m ⊹ quad x) = true then x else x ⊹ r
          target u v t (m ⊹ quad t))) = _
  cases dot r (m ⊹ quad x)
  · exact both
  · exact (Bool.xor_comm _ _).trans both

theorem lifted_even (r m u v : V) : even (lifted r m u v) := by
  unfold even
  simp only [pair_change]
  decide +revert

structure Coeff where
  k : Bool
  a : Bool
  b : Bool
  c : Bool
  ab : Bool
  ac : Bool
  bc : Bool

def quadEval (q : Coeff) (z : V) : Bool :=
  q.k ^^ (q.a && z.a) ^^ (q.b && z.b) ^^ (q.c && z.c) ^^
  (q.ab && z.a && z.b) ^^ (q.ac && z.a && z.c) ^^ (q.bc && z.b && z.c)

def interp (p : V → Bool) : Coeff :=
  ⟨p O, p O ^^ p I, p O ^^ p J, p O ^^ p K,
    p O ^^ p I ^^ p J ^^ p (I ⊹ J), p O ^^ p I ^^ p K ^^ p (I ⊹ K),
    p O ^^ p J ^^ p K ^^ p (J ⊹ K)⟩

theorem interpolation (p : V → Bool) (h : even p) (z : V) :
    quadEval (interp p) z = p z := by
  have aux : ∀ a b c d e f g j : Bool, ((a ^^ b) ^^ (e ^^ f)) = ((c ^^ d) ^^ (g ^^ j)) →
    ∀ z : V, quadEval ⟨a, a ^^ e, a ^^ c, a ^^ b,
      a ^^ e ^^ c ^^ g, a ^^ e ^^ b ^^ f, a ^^ c ^^ b ^^ d⟩ z =
      (if z.a then if z.b then if z.c then j else g else if z.c then f else e
       else if z.b then if z.c then d else c else if z.c then b else a) := by
    decide +kernel
  have res := aux (p O) (p K) (p J) (p (J ⊹ K)) (p I) (p (I ⊹ K)) (p (I ⊹ J))
      (p (I ⊹ J ⊹ K)) h z
  cases z with | mk a b c =>
    cases a <;> cases b <;> cases c <;> exact res

structure Plan where
  first : V
  next : Bool → V
  flip : Bool → Bool

def plan (q : Coeff) : Plan :=
  if q.ab then
    ⟨⟨true,false,q.bc⟩,
      fun t => ⟨q.a,q.b ^^ t,q.c ^^ (q.ac && (t ^^ q.bc))⟩, fun _ => q.k⟩
  else
    ⟨K, fun t => ⟨q.a ^^ (q.ac && t),q.b ^^ (q.bc && t),q.c⟩, fun _ => q.k⟩

def clean (π : Plan) (z : V) :=
  let t := dot π.first z
  dot (π.next t) z ^^ π.flip t

theorem plan_correct (q : Coeff) (z : V) : clean (plan q) z = quadEval q z := by
  cases q
  decide +revert

def compilePlan (m r u v : V) : Plan := plan (interp (lifted r m u v))

theorem two_adaptive (r x y u v : V) (h : r ≠ O) :
    clean (compilePlan (cache x y) r u v) (view r x y) = target u v x y := by
  unfold compilePlan
  rw [plan_correct,interpolation _ (lifted_even ..),lifted_ok _ _ _ _ _ h]


/- Four linear old bits suffice with a single target-dependent probe. -/
def lin (x : V) : V := ⟨x.a ^^ x.b,x.b,false⟩
def linCache (x y : V) : Bool × V := (x.c,y ⊹ lin x)
def twoDim (a b : Bool) : V := ⟨a,b,false⟩
def base (c : Bool) : V := ⟨false,false,c⟩
def linBit (r w u : V) : Bool := dot w (view r u (lin u))

theorem lin_add : ∀ x y : V, lin (x ⊹ y) = lin x ⊹ lin y := by decide +kernel

theorem mode_span (r : V) (nz : r ≠ O) (a b : Bool) :
    ∃ w : V, linBit r w I = a ∧ linBit r w J = b := by
  have h : ∀ r : V, r ≠ O → ∀ a b : Bool,
      points.any (fun w => (linBit r w I == a) && (linBit r w J == b)) = true := by
    decide +kernel
  obtain ⟨w,_,hw⟩ := List.any_eq_true.mp (h r nz a b)
  exact ⟨w,by simpa only [Bool.and_eq_true, beq_iff_eq] using hw⟩

theorem agrees_basis (r u v w : V) (i : linBit r w I = target u v I (lin I))
    (j : linBit r w J = target u v J (lin J)) (a b : Bool) :
    linBit r w (twoDim a b) = target u v (twoDim a b) (lin (twoDim a b)) := by
  cases a <;> cases b
  · simp [linBit,twoDim,view,lin,dot,target]
  · exact j
  · exact i
  · change linBit r w (I ⊹ J) = target u v (I ⊹ J) (lin (I ⊹ J))
    unfold linBit at *
    rw [lin_add,view_add,dotadd,i,j]
    unfold target
    rw [dotadd,dotadd]
    have aux : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) :=
      by decide
    apply aux

def correction (r u v w : V) (m : Bool × V) :=
  target u v (base m.1) m.2 ^^ dot w (view r (base m.1) m.2)

theorem linear_one (r u v : V) (nz : r ≠ O) :
    ∃ w, ∀ x y, (dot w (view r x y) ^^ correction r u v w (linCache x y)) =
      target u v x y := by
  obtain ⟨w,hi,hj⟩ := mode_span r nz (target u v I (lin I)) (target u v J (lin J))
  refine ⟨w,fun x y => ?_⟩
  have basis := agrees_basis _ _ _ _ hi hj x.a x.b
  have xx : ∀ t : V, twoDim t.a t.b = t ⊹ base t.c := by decide +kernel
  have ll : ∀ t : V, lin (twoDim t.a t.b) = lin t := by decide +kernel
  have yy : ∀ t w : V, w = t ⊹ (t ⊹ w) := by decide +kernel
  unfold linBit target at basis
  rw [ll,xx,yy y (lin x)] at basis
  rw [view_add,dotadd,dotadd,dotadd] at basis
  have aux : ∀ a b c d e f : Bool, (a ^^ b) = ((c ^^ d) ^^ (e ^^ f)) →
      (a ^^ ((d ^^ f) ^^ b)) = (c ^^ e) := by decide
  exact aux _ _ _ _ _ _ basis


/- Lower certificate for all depth-two adaptive/parallel parity strategies.
   One mode, one query and one fiber are sufficient to force the bound. -/
def sum8 (f : V → Nat) : Nat :=
  f O + f K + f J + f (J ⊹ K) + f I + f (I ⊹ K) + f (I ⊹ J) + f (I ⊹ J ⊹ K)

theorem sum8_add (f g : V → Nat) :
    sum8 (fun z => f z + g z) = sum8 f + sum8 g := by simp only [sum8]; omega

theorem sum8_ext {f g : V → Nat} (h : ∀ z, f z = g z) : sum8 f = sum8 g := by
  rw [funext h]

def miss (a b : Bool) : Nat := if a = b then 0 else 1

structure Tree where
  first : V
  next : Bool → V
  out : Bool → Bool → Bool

def act (π : Tree) (z : V) (i j : Bool) : Bool :=
  let t := dot π.first z ^^ i
  π.out t (dot (π.next t) z ^^ j)

def err (π : Tree) (z : V) (i j : Bool) : Nat :=
  miss (act π z i j) (hard z)

def errs (π : Tree) (i j : Bool) : Nat :=
  sum8 (fun z => err π z i j)

def flatErr (d : Bool → Bool → Bool) (v : Bool) :=
  (miss (d false false) v + miss (d false true) v) +
  (miss (d true false) v + miss (d true true) v)

theorem local_total (π : Tree) (z : V) :
    (err π z false false + err π z false true) +
    (err π z true false + err π z true true) = flatErr π.out (hard z) := by
  unfold err act flatErr
  cases dot π.first z <;> simp <;> cases dot (π.next false) z <;>
    cases dot (π.next true) z <;> simp only [Bool.not_true,Bool.not_false] <;> omega

theorem total_errs (π : Tree) :
    (errs π false false + errs π false true) +
    (errs π true false + errs π true true) = 16 := by
  unfold errs
  rw [← sum8_add,← sum8_add,← sum8_add]
  rw [sum8_ext (g := fun z => flatErr π.out (hard z)) (local_total π)]
  have h (v : Bool) : miss v false + miss v true = 1 := by decide +revert
  have a := h (π.out false false)
  have b := h (π.out false true)
  have c := h (π.out true false)
  have d := h (π.out true true)
  simp [sum8,flatErr,hard,I,J,K,O,add]
  omega

def shadow (a b : V) (t : Bool) (d : Bool → Bool) (z : V) :=
  if dot a z = t then d (dot b z) else !d (!(dot b z))

def dist (a b : V) (t : Bool) (d : Bool → Bool) :=
  sum8 (fun z => miss (shadow a b t d z) (hard z))

theorem shadow_bound (a b : V) (t : Bool) (d : Bool → Bool) :
    2 ≤ dist a b t d := by
  have e : d = fun j => if j then d true else d false := by
    funext j; cases j <;> rfl
  have check : ∀ a b : V, ∀ t d₀ d₁ : Bool,
      2 ≤ dist a b t (fun j => if j then d₁ else d₀) := by decide +kernel
  rw [e]
  apply check

def gh (π : Tree) (t : Bool) (z : V) :=
  miss (shadow π.first (π.next t) t (π.out t) z) (hard z)

theorem shadow_err (π : Tree) (z : V) : 1 + err π z false false =
    err π z true true + (gh π false z + gh π true z) := by
  have aux (x y : Bool) : miss x y + miss (!x) y = 1 := by decide +revert
  unfold gh shadow err act
  cases dot π.first z
  · have h := aux (π.out true (!(dot (π.next true) z))) (hard z)
    simp; omega
  · have h := aux (π.out false (!(dot (π.next false) z))) (hard z)
    simp; omega

theorem diagonal (π : Tree) : errs π true true ≤ errs π false false + 4 := by
  have h := sum8_ext (shadow_err π)
  rw [sum8_add,sum8_add,sum8_add] at h
  change 8 + errs π false false = errs π true true +
    (dist π.first (π.next false) false (π.out false) +
     dist π.first (π.next true) true (π.out true)) at h
  have h₀ := shadow_bound π.first (π.next false) false (π.out false)
  have h₁ := shadow_bound π.first (π.next true) true (π.out true)
  omega

theorem parallel_bound (π : Tree) (par : π.next true = π.next false) :
    2 ≤ errs π false false := by
  let f := π.out
  have e : π.out = fun i j => if i then (if j then f true true else f true false)
                         else (if j then f false true else f false false) := by
    funext i j; cases i <;> cases j <;> rfl
  have m : π.next = fun _ => π.next false := by
    funext i; cases i; rfl; exact par
  have check : ∀ a b : V, ∀ w x y z : Bool, 2 ≤ errs ⟨a,fun _ => b,
      fun i j => if i then (if j then z else y) else (if j then x else w)⟩ false false :=
    by decide +kernel
  have ident : π = ⟨π.first,fun _ => π.next false,fun i j =>
        if i then (if j then f true true else f true false)
        else (if j then f false true else f false false)⟩ := by
    conv => lhs; change Tree.mk π.first π.next π.out; rw [e,m]
  rw [ident]
  apply check


/- Exact integer weights n for a flip and n+w for a correct receipt.
   This covers every rational crossover in [0,1/2] with 2*n+w > 0. -/
def cost (n w a b c d : Nat) :=
  (n+w)*(n+w)*a + n*(n+w)*(b+c) + n*n*d

theorem lower_rule (n w a b c d r : Nat) (t : (a+b)+(c+d) = 16)
    (h : d ≤ a + 4) (g : r ≤ a) :
    16*n*n + 12*n*w + w*w*r ≤ cost n w a b c d := by
  have ident : cost n w a b c d + n*w*d =
      n*n*((a+b)+(c+d)) + n*w*((a+b)+(c+d)) + n*w*a + w*w*a := by
    unfold cost; grind
  rw [t] at ident
  have step := Nat.mul_le_mul_left (n*w) h
  rw [Nat.mul_add] at step
  have more := Nat.mul_le_mul_left (w*w) g
  have c1 : n*n*16 = 16*n*n := by grind
  have c2 : n*w*16 = 12*n*w + n*w*4 := by grind
  rw [c1,c2] at ident
  omega

def treeCost (π : Tree) (n w : Nat) :=
  cost n w (errs π false false) (errs π false true) (errs π true false) (errs π true true)

theorem adaptive_lower (π : Tree) (n w : Nat) :
    16*n*n + 12*n*w ≤ treeCost π n w := by
  simpa [treeCost] using lower_rule n w _ _ _ _ 0 (total_errs π) (diagonal π) (Nat.zero_le _)

theorem parallel_lower (π : Tree) (par : π.next true = π.next false) (n w : Nat) :
    16*n*n + 12*n*w + w*w*2 ≤ treeCost π n w :=
  lower_rule n w _ _ _ _ _ (total_errs π) (diagonal π) (parallel_bound π par)

def warpTree (w : V) (π : Tree) : Tree :=
  ⟨pull w π.first,fun t => pull w (π.next t),π.out⟩

theorem warp_act (s : V) (π : Tree) (z : V) (i j : Bool) :
    act π (warp s z) i j = act (warpTree s π) z i j := by
  unfold act warpTree
  simp only [warp_linear]

def localCost (n w : Nat) (π : Tree) (z : V) (v : Bool) :=
  cost n w (miss (act π z false false) v) (miss (act π z false true) v)
           (miss (act π z true false) v) (miss (act π z true true) v)

theorem sum8_mul (t : Nat) (f : V → Nat) :
    sum8 (fun z => t*f z) = t * sum8 f := by simp only [sum8,Nat.mul_add]

theorem sum_cost (π : Tree) (n w : Nat) :
    sum8 (fun z => localCost n w π z (hard z)) = treeCost π n w := by
  unfold localCost cost treeCost cost errs err
  rw [sum8_add,sum8_add,sum8_mul,sum8_mul,sum8_add,sum8_mul]

def fiberCost (E : V → V → V) (y : V → V) (P : V → V → V → V → Tree) (n w : Nat) :=
  sum8 (fun z => localCost n w (P (E (input z) (y z)) K K O) (view K (input z) (y z))
                                     (target K O (input z) (y z)))

theorem all_safe_lower {E : V → V → V} (h : Safe E) :
    ∃ y : V → V, ∀ P : V → V → V → V → Tree, ∀ n w : Nat,
      16*n*n + 12*n*w ≤ fiberCost E y P n w ∧
      ((∀ m r u v, (P m r u v).next true = (P m r u v).next false) →
        16*n*n + 12*n*w + w*w*2 ≤ fiberCost E y P n w) := by
  obtain ⟨y,s,hs⟩ := hard_witness h
  refine ⟨y,fun P n w => ?_⟩
  let π := P (E O O) K K O
  have e : fiberCost E y P n w = treeCost (warpTree s π) n w := by
    rw [← sum_cost]
    apply sum8_ext
    intro z
    obtain ⟨a,b,c⟩ := hs z
    unfold localCost
    rw [a,b,c]
    simp only [warp_act, π]
  rw [e]
  exact ⟨adaptive_lower _ _ _,fun hp =>
    parallel_lower _ (congrArg (pull s) (hp (E O O) K K O)) _ _⟩


/- Attainment of the two bounds, with fresh decoder coins after locking.
   A private fair coin rho tilts the second mask by the first. -/
def tilt (π : Plan) (ρ t : Bool) : V :=
  if ρ then π.next t ⊹ π.first else π.next t

def repair (π : Plan) (ρ t j : Bool) := (j ^^ π.flip t) ^^ (ρ && t)

def noisyPlan (π : Plan) (ρ : Bool) : Tree :=
  ⟨π.first,tilt π ρ,repair π ρ⟩

def guessPlan (π : Plan) (ρ t : Bool) : Tree :=
  ⟨O,fun _ => tilt π ρ t,fun _ => repair π ρ t⟩

theorem guess_ignores_first (π : Plan) (ρ t : Bool) (z : V) (i j : Bool) :
    act (guessPlan π ρ t) z i j = repair π ρ t (dot (tilt π ρ t) z ^^ j) := rfl

def coinCount (π : Plan) (z : V) (v i j : Bool) :=
  miss (act (noisyPlan π false) z i j) v + miss (act (noisyPlan π true) z i j) v

theorem coin_identity (π : Plan) (z : V) (v i j : Bool) (e : clean π z = v) :
    coinCount π z v i j = if i then 1 else if j then 2 else 0 := by
  subst v
  unfold coinCount act noisyPlan tilt repair clean
  simp only [dotleft, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true,
    Bool.xor_false]
  cases i <;> cases j <;> simp
  all_goals
    generalize dot π.first z = a
    cases a <;> simp
  all_goals
    cases dot (π.next false) z <;> cases dot (π.next true) z <;>
      cases π.flip false <;> cases π.flip true <;> decide

theorem noisy_tight (π : Plan) (z : V) (v : Bool) (e : clean π z = v) (n w : Nat) :
    4*(localCost n w (noisyPlan π false) z v + localCost n w (noisyPlan π true) z v)
    = 16*n*n + 12*n*w := by
  have f : localCost n w (noisyPlan π false) z v + localCost n w (noisyPlan π true) z v =
    cost n w (coinCount π z v false false) (coinCount π z v false true)
             (coinCount π z v true false) (coinCount π z v true true) := by
    unfold localCost coinCount cost; grind
  rw [f]
  simp only [fun i j => coin_identity π z v i j e, Bool.false_eq_true,ite_false,ite_true,
             cost]
  grind

def guesses (π : Plan) (z : V) (v i j : Bool) :=
  (miss (act (guessPlan π false false) z i j) v + miss (act (guessPlan π true false) z i j) v)
  + (miss (act (guessPlan π false true) z i j) v + miss (act (guessPlan π true true) z i j) v)

theorem guess_identity (π : Plan) (z : V) (v i j : Bool) (e : clean π z = v) :
    guesses π z v i j = if j then 3 else 1 := by
  have equal : guesses π z v i j = coinCount π z v false j + coinCount π z v true j := by
    unfold guesses coinCount act guessPlan noisyPlan
    simp only [Bool.xor_false,Bool.xor_true]
    cases dot π.first z <;> simp only [Bool.not_true,Bool.not_false] <;> omega
  rw [equal,coin_identity _ _ _ _ _ e,coin_identity _ _ _ _ _ e]
  cases j <;> rfl

def guessCost (π : Plan) (z : V) (v : Bool) (n w : Nat) :=
  localCost n w (guessPlan π false false) z v + localCost n w (guessPlan π true false) z v +
  localCost n w (guessPlan π false true) z v + localCost n w (guessPlan π true true) z v

theorem guess_tight (π : Plan) (z : V) (v : Bool) (e : clean π z = v) (n w : Nat) :
    2*guessCost π z v n w = 16*n*n + 12*n*w + w*w*2 := by
  have f : guessCost π z v n w =
    cost n w (guesses π z v false false) (guesses π z v false true)
             (guesses π z v true false) (guesses π z v true true) := by
    unfold guessCost guesses localCost cost; grind
  rw [f]
  simp only [fun i j => guess_identity π z v i j e, Bool.false_eq_true,ite_false,ite_true,cost]
  grind

theorem both_tight (r x y u v : V) (h : r ≠ O) (n w : Nat) :
    let π := compilePlan (cache x y) r u v
    let z := view r x y
    let goal := target u v x y
    (4*(localCost n w (noisyPlan π false) z goal + localCost n w (noisyPlan π true) z goal)
    = 16*n*n + 12*n*w) ∧
    2*guessCost π z goal n w = 16*n*n + 12*n*w + w*w*2 := by
  exact ⟨noisy_tight _ _ _ (two_adaptive _ _ _ _ _ h) _ _,
         guess_tight _ _ _ (two_adaptive _ _ _ _ _ h) _ _⟩


/- Two-history lower certificate. Any non-injective encoder leaves two
   opposite answers at a common label. With two BSC probes even perfect
   clean distinguishability cannot reduce their average error below p. -/
theorem opposite (x y s t : V) (h : ¬ (x = s ∧ y = t)) :
    ∃ u v, target u v x y ≠ target u v s t := by
  apply Classical.byContradiction
  intro no
  have e (u v : V) : target u v x y = target u v s t :=
    Classical.byContradiction fun ne => no ⟨u,v,ne⟩
  apply h
  constructor
  · apply dotinj
    intro r
    have a := e r O
    unfold target at a
    rwa [dotcomm O,dotcomm O,dotO,dotO,Bool.xor_false,Bool.xor_false] at a
  · apply dotinj
    intro r
    have a := e O r
    unfold target at a
    rwa [dotcomm O,dotcomm O,dotO,dotO,Bool.false_xor,Bool.false_xor] at a

def m (π : Tree) (z : V) (g i j : Bool) := miss (act π z i j) g

theorem flat_total (π : Tree) (z : V) (g : Bool) :
    (m π z g false false + m π z g false true) +
    (m π z g true false + m π z g true true) = flatErr π.out g := by
  unfold m act flatErr
  cases dot π.first z <;> simp <;> cases dot (π.next false) z <;>
    cases dot (π.next true) z <;> simp only [Bool.not_true,Bool.not_false] <;> omega

theorem miss_opp (a b c : Bool) (ne : b ≠ c) : miss a b + miss a c = 1 := by
  revert ne; decide +revert

theorem flat_opp (π : Tree) (a b : Bool) (ne : a ≠ b) :
    flatErr π.out a + flatErr π.out b = 4 := by
  unfold flatErr
  have x := miss_opp (π.out false false) _ _ ne
  have y := miss_opp (π.out false true) _ _ ne
  have z := miss_opp (π.out true false) _ _ ne
  have t := miss_opp (π.out true true) _ _ ne
  omega

theorem pair_cost (π : Tree) (z t : V) (a b : Bool) (ne : a ≠ b) (n w : Nat) :
    2*n*(2*n+w) ≤ localCost n w π z a + localCost n w π t b := by
  let e := fun i j => m π z a i j + m π t b i j
  have sum : (e false false + e false true) + (e true false + e true true) = 4 := by
    have f := flat_opp π _ _ ne
    rw [← flat_total π z a,← flat_total π t b] at f
    unfold e; omega
  have h : e true true ≤ 2 := by
    have one (x y : Bool) : miss x y ≤ 1 := by decide +revert
    have z1 := one (act π z true true) a
    have z2 := one (act π t true true) b
    unfold e m; omega
  have ident :
      localCost n w π z a + localCost n w π t b + n*w*e true true =
      n*(n+w)*((e false false + e false true) + (e true false + e true true)) +
      (n+w)*w*e false false := by
    unfold localCost cost e m; grind
  rw [sum] at ident
  have hh := Nat.mul_le_mul_left (n*w) h
  have aux : n*(n+w)*4 = 2*n*(2*n+w) + n*w*2 := by grind
  rw [aux] at ident
  omega

theorem alias_cost (π : Tree) (z : V) (a b : Bool) (ne : a ≠ b) (n w : Nat) :
    localCost n w π z a + localCost n w π z b = (2*n+w)*(2*n+w) := by
  have h (i j : Bool) := miss_opp (act π z i j) a b ne
  have h₀ := h false false
  have h₁ := h false true
  have h₂ := h true false
  have h₃ := h true true
  unfold localCost cost; grind

theorem unsafe_lower {A : Type} {E : V → V → A} (h : ¬ Safe E) :
    ∃ r u v x y s t, r ≠ O ∧
    ∀ P : A → V → V → V → Tree, ∀ n w,
      localCost n w (P (E x y) r u v) (view r x y) (target u v x y) +
      localCost n w (P (E s t) r u v) (view r s t) (target u v s t) = (2*n+w)*(2*n+w) := by
  apply Classical.byContradiction
  intro no
  apply h
  intro r x y s t nz he hv
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,v,opp⟩ := opposite _ _ _ _ ne
  apply no
  refine ⟨r,u,v,x,y,s,t,nz,fun P n w => ?_⟩
  rw [he,hv]
  exact alias_cost _ _ _ _ opp _ _



/- Any proper subfamily of the seven modes admits a three-bit linear
   cache and one probe. The omitted mode picks the matrix before lock. -/
def diagonalOf (d : V) : V := ⟨d.b || d.c,d.a || d.c,d.a || d.b⟩
def punctured (d x : V) : V :=
  let g := diagonalOf d
  ⟨(g.a && x.a) ^^ (d.c && x.b) ^^ (d.b && x.c),
   (g.b && x.b) ^^ (d.a && x.c),g.c && x.c⟩

def adj (d v : V) : V :=
  let g := diagonalOf d
  ⟨g.a && v.a, (d.c && v.a) ^^ (g.b && v.b),
    (d.b && v.a) ^^ (d.a && v.b) ^^ (g.c && v.c)⟩

theorem punctured_add : ∀ d x y : V, punctured d (x ⊹ y) =
    punctured d x ⊹ punctured d y := by decide +kernel

theorem adj_correct : ∀ d v x, dot (adj d v) x = dot v (punctured d x) :=
  by decide +kernel

theorem omitted_only : ∀ d r : V, d ≠ O → r ≠ O →
    (dot r (punctured d r) = true ↔ r ≠ d) := by decide +kernel

def stencil (r q : V) (t : Bool) : V :=
  if r.c then ⟨q.a,q.b,t⟩ else if r.b then ⟨q.a,q.c,t⟩ else ⟨q.b,q.c,t⟩

theorem stencil_valid (r q x y : V) (t : Bool) (nz : r ≠ O)
    (h : dot q r = false) :
    dot (stencil r q t) (view r x y) = (dot q x ^^ (t && dot r y)) := by
  have aux : ∀ r q x : V, r ≠ O → dot q r = false →
      dot (stencil r q false) (view r x O) = dot q x := by decide +kernel
  rw [← aux r q x nz h]
  unfold stencil view
  split <;> try split
  all_goals simp [dot,O]

def punctureCache (d x y : V) := y ⊹ punctured d x

def pBit (d r u v : V) := dot (u ⊹ adj d v) r

def pMask (d r u v : V) :=
  let b := pBit d r u v
  stencil r ((u ⊹ adj d v) ⊹ (if b then adj d r else O)) b

def pFlip (d r u v m : V) :=
  dot v m ^^ (pBit d r u v && dot r m)

theorem puncture_solve (d r u v x y : V) (dd : d ≠ O) (nz : r ≠ O) (ne : r ≠ d) :
    (dot (pMask d r u v) (view r x y) ^^ pFlip d r u v (punctureCache d x y)) =
      target u v x y := by
  have h : dot ((u ⊹ adj d v) ⊹ (if pBit d r u v then adj d r else O)) r = false := by
    rw [dotleft]
    unfold pBit
    cases dot (u ⊹ adj d v) r <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,adj_correct,
        (omitted_only d r dd nz).mpr ne]
    · rw [dotcomm O,dotO]; rfl
    · rfl
  unfold pMask pFlip punctureCache target
  rw [stencil_valid _ _ _ _ _ nz h,dotleft,dotleft,adj_correct,dotadd,dotadd]
  cases pBit d r u v <;> simp only [Bool.false_eq_true,ite_false,ite_true,
    Bool.false_and,Bool.true_and,adj_correct,dotcomm O x,dotO]
  all_goals
    cases dot u x <;> cases dot v (punctured d x) <;>
      cases dot r (punctured d x) <;> cases dot v y <;> cases dot r y <;> rfl


/- For every three-bit encoder, the eight equally weighted witnesses
   below are chosen BEFORE the policy, the coins and the crossover.
   Repetitions are allowed for a colliding encoder. -/
def familyCost (E : V → V → V) (X Y : V → V) (r u v : V)
   (P : V → V → V → V → Tree) (n w : Nat) :=
  sum8 (fun z => localCost n w (P (E (X z) (Y z)) r u v)
     (view r (X z) (Y z)) (target u v (X z) (Y z)))

theorem common_witness (E : V → V → V) :
    ∃ X Y : V → V, ∃ r u v : V, r ≠ O ∧ ∀ P : V → V → V → V → Tree, ∀ n w,
    16*n*n + 12*n*w ≤ familyCost E X Y r u v P n w ∧
    ((∀ m g a b, (P m g a b).next true = (P m g a b).next false) →
      16*n*n + 12*n*w + w*w*2 ≤ familyCost E X Y r u v P n w) := by
  by_cases h : Safe E
  · obtain ⟨y,hy⟩ := all_safe_lower h
    exact ⟨input,y,K,K,O,by decide,hy⟩
  · obtain ⟨r,u,v,x,y,s,t,nz,hp⟩ := unsafe_lower h
    refine ⟨fun z => if z.c then s else x,fun z => if z.c then t else y,
            r,u,v,nz,fun P n w => ?_⟩
    have he := hp P n w
    have up : 16*n*n + 12*n*w + w*w*2 ≤ 4*((2*n+w)*(2*n+w)) := by
      have f : 4*((2*n+w)*(2*n+w)) =
          16*n*n + 12*n*w + w*w*2 + (4*n*w + 2*w*w) := by grind
      rw [f]; omega
    have four (f : Bool → Nat) : sum8 (fun z => f z.c) = 4*(f false + f true) := by
      simp only [sum8,O,K,J,I,add,Bool.false_xor,Bool.true_xor,Bool.not_false]
      omega
    let f (i : Bool) :=
      let a := if i then s else x
      let b := if i then t else y
      localCost n w (P (E a b) r u v) (view r a b) (target u v a b)
    change (16*n*n + 12*n*w ≤ sum8 (fun z => f z.c)) ∧
      (_ → 16*n*n + 12*n*w + w*w*2 ≤ sum8 (fun z => f z.c))
    change f false + f true = _ at he
    rw [four f,he]
    constructor; omega; exact fun _ => up

end Plane
