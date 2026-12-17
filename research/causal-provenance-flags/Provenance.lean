import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

noncomputable section
namespace Provenance
open scoped Classical

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Mat (n m : ℕ) := Fin n → Word m

def nilB {n : ℕ} : Word n := fun _ => false
def addB {n : ℕ} (x y : Word n) : Word n := fun i => x i ^^ y i

@[simp] theorem left_nil {n : ℕ} (x : Word n) : addB nilB x=x := by
  funext i; simp [addB,nilB]

@[simp] theorem right_nil {n : ℕ} (x : Word n) : addB x nilB=x := by
  funext i; simp [addB,nilB]

theorem cancel {n : ℕ} {x y z : Word n} (h : addB x y=addB x z) : y=z := by
  funext i
  exact Bool.xor_right_inj.mp (congrFun h i)

def basis {n : ℕ} (i : Fin n) : Word n := fun t => decide (t=i)
def spike {n m : ℕ} (i : Fin n) (v : Word m) : Mat n m :=
  fun j => if j=i then v else nilB

def mult {m : ℕ} : {n : ℕ} → Mat n m → Word n → Word m
  | 0, _, _ => nilB
  | n+1, M, x => addB (if x 0 then M 0 else nilB)
      (mult (n:=n) (fun i => M i.succ) (fun i => x i.succ))

theorem zero_input {n m : ℕ} (M : Mat n m) : mult M nilB=nilB := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mult]
    change addB nilB (mult (n:=n) _ nilB)=nilB
    rw [left_nil,ih]

theorem zero_map {n m : ℕ} (x : Word n) : mult (m:=m) (fun _ => nilB) x=nilB := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mult]
    simp only [ite_self,left_nil]
    exact ih _

theorem column {n m : ℕ} (M : Mat n m) (i : Fin n) : mult M (basis i)=M i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have e : (fun i:Fin n => basis (0:Fin (n+1)) i.succ)=nilB := by
        funext i; simp [basis,nilB]
      rw [mult,e,zero_input,right_nil]
      simp [basis]
    have e : (fun i:Fin n => basis j.succ i.succ)=basis j := by
      funext i; simp [basis]
    rw [mult,e,ih]
    simp [basis,Ne.symm (Fin.succ_ne_zero j)]

theorem one_column {n m : ℕ} (x : Word n) (i : Fin n) (v : Word m) :
    mult (spike i v) x = if x i then v else nilB := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have e : (fun u:Fin n => spike (0:Fin (n+1)) v u.succ)=(fun _ => nilB) := by
        funext i; simp [spike]
      rw [mult,e,zero_map,right_nil]
      simp [spike]
    have e : (fun i:Fin n => spike j.succ v i.succ)=spike j v := by
      funext i; simp [spike]
    rw [mult,e,ih]
    simp [spike,Ne.symm (Fin.succ_ne_zero j)]

theorem fill {n m : ℕ} {x : Word n} (h : x≠nilB) (v : Word m) :
    ∃ M : Mat n m, mult M x=v := by
  have a : ∃ i,x i=true := by
    by_contra no
    apply h
    funext i
    cases e : x i with
    | false => rfl
    | true => exact False.elim (no ⟨i,e⟩)
  obtain ⟨i,p⟩ := a
  exact ⟨spike i v,by rw [one_column,p]; simp⟩

abbrev NZ (q : ℕ) := {x : Word q // x≠nilB}
abbrev Mark (j q m : ℕ) := (Word j) ⊕ (NZ q × Word m)
abbrev Code (t u j q m : ℕ) := Mat t m × Word u × Mark j q m

variable {t u j q m : ℕ}

theorem card_word (n : ℕ) : Fintype.card (Word n) = 2^n := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

theorem card_nz (n : ℕ) : Fintype.card (NZ n) = 2^n-1 := by
  change Fintype.card {x : Word n // ¬x=nilB}=_
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,card_word]

def width (t u j q m : ℕ) := 2^(m*t+u) * (2^j+(2^q-1)*2^m)

theorem card_code (t u j q m : ℕ) :
    Fintype.card (Code t u j q m)=width t u j q m := by
  have d : Fintype.card (Mat t m) = 2^(m*t) := by
    rw [Fintype.card_fun,Fintype.card_fin,card_word,Nat.pow_mul]
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_sum,Fintype.card_prod,
    d,card_word,card_word,card_word,card_nz,←Nat.mul_assoc,←Nat.pow_add]
  rfl


structure Story (t u j q m : ℕ) where
  tail : Mat t m
  spare : Word u
  active : Word q
  hidden : Mat q m
  seen : Word j

def mark (place : Word j → Word m) (s : Story t u j q m) : Mark j q m :=
  if h : s.active=nilB then Sum.inl s.seen
  else Sum.inr (⟨s.active,h⟩,addB (place s.seen) (mult s.hidden s.active))

def compress (place : Word j → Word m) (s : Story t u j q m) : Code t u j q m :=
  (s.tail,s.spare,mark place s)

def raw (place : Word j → Word m) : Mark j q m → Word q × Word m
  | Sum.inl b => (nilB,place b)
  | Sum.inr (a,c) => (a.val,c)

abbrev Replies (t u q m : ℕ) := Word t → Word u × Word q × Word m

def answer (place : Word j → Word m) (c : Code t u j q m) : Replies t u q m :=
  let row := raw place c.2.2
  fun v => (c.2.1,row.1,addB row.2 (mult c.1 v))

def complete (place : Word j → Word m) (s : Story t u j q m) : Replies t u q m :=
  fun v => (s.spare,s.active,addB (addB (place s.seen) (mult s.hidden s.active))
    (mult s.tail v))

theorem exact_report (place : Word j → Word m) (s : Story t u j q m) :
    answer place (compress place s)=complete place s := by
  unfold answer complete compress
  dsimp only
  unfold mark
  by_cases h : s.active=nilB
  · rw [dite_eq_left h]
    simp only [raw,h,zero_input,right_nil]
  rw [dite_eq_right h]
  rfl
theorem all_codes {place : Word j → Word m} (empty : place nilB=nilB) :
    Function.Surjective (compress (t:=t) (u:=u) (q:=q) place) := by
  rintro ⟨M,v,d⟩
  cases d with
  | inl b =>
    exact ⟨⟨M,v,nilB,fun _ => nilB,b⟩,by simp [compress,mark]⟩
  | inr pair =>
    obtain ⟨x,a⟩ := pair
    obtain ⟨C,eq⟩ := fill x.property a
    exact ⟨⟨M,v,x.val,C,nilB⟩,by simp [compress,mark,x.property,empty,eq]⟩

theorem raw_inj {place : Word j → Word m} (inj : Function.Injective place) :
    Function.Injective (raw (q:=q) place) := by
  rintro (b|⟨v,d⟩) (b'|⟨v',d'⟩) eq
  · exact congrArg Sum.inl (inj (congrArg Prod.snd eq))
  · exact False.elim (v'.property (congrArg Prod.fst eq).symm)
  · exact False.elim (v.property (congrArg Prod.fst eq))
  have h1 : v.val=v'.val := congrArg Prod.fst eq
  have h2 : d=d' := congrArg Prod.snd eq
  exact congrArg Sum.inr (Prod.ext (Subtype.ext h1) h2)

theorem recover_columns {M M' : Mat t m} {b b' : Word m}
    (h : ∀v,addB b (mult M v) = addB b' (mult M' v)) :
    b=b' ∧ M=M' := by
  have e := h nilB
  simp only [zero_input,right_nil] at e
  refine ⟨e,?_⟩
  funext i
  have f := h (basis i)
  rw [e,column,column] at f
  exact cancel f

theorem answer_inj {place : Word j → Word m} (inj : Function.Injective place) :
    Function.Injective (answer (q:=q) (u:=u) (t:=t) place) := by
  rintro ⟨M,w,d⟩ ⟨M',w',d'⟩ eq
  have c := congrFun eq nilB
  have old : w=w' := congrArg Prod.fst c
  have now : (raw place d).1=(raw place d').1 := congrArg (fun p => p.2.1) c
  obtain ⟨base,cols⟩ := recover_columns (M:=M) (M':=M')
    (b:=(raw place d).2) (b':=(raw place d').2)
    (fun v => congrArg (fun p => p.2.2) (congrFun eq v))
  exact Prod.ext cols (Prod.ext old (raw_inj inj (Prod.ext now base)))

theorem same_code {place : Word j → Word m} (inj : Function.Injective place)
    (s s' : Story t u j q m) :
    compress place s=compress place s' ↔ complete place s=complete place s' := by
  rw [←exact_report place s,←exact_report place s']
  exact ⟨congrArg (answer place),fun e => answer_inj inj e⟩

def Works (t u q : ℕ) (place : Word j → Word m) (n : ℕ) :=
  ∃ (enc : Story t u j q m → Fin n) (read : Fin n → Replies t u q m),
    ∀s,read (enc s)=complete place s

theorem sufficient {place : Word j → Word m} {n : ℕ}
    (big : width t u j q m≤n) : Works t u q place n := by
  let e := Fintype.equivFin (Code t u j q m)
  have bound : Fintype.card (Code t u j q m)≤n := by rw [card_code];exact big
  let encode := fun s => Fin.castLE bound (e (compress place s))
  let read := fun i:Fin n =>
    if h : i.val<Fintype.card (Code t u j q m) then answer place (e.symm ⟨i.val,h⟩)
    else fun _ => (nilB,nilB,nilB)
  refine ⟨encode,read,?_⟩
  intro s
  have h : (encode s).val < Fintype.card (Code t u j q m) := (e (compress place s)).isLt
  unfold read
  rw [dite_eq_left h]
  change answer place (e.symm (e (compress place s)))=_
  rw [e.symm_apply_apply,exact_report]

theorem necessary {place : Word j → Word m} (inj : Function.Injective place)
    (empty : place nilB=nilB) {n : ℕ} (ok : Works t u q place n) :
    width t u j q m≤n := by
  obtain ⟨enc,read,good⟩ := ok
  have onto := all_codes (t:=t) (u:=u) (q:=q) empty
  let choose := Function.surjInv onto
  have right : ∀z, compress place (choose z)=z := Function.rightInverse_surjInv _
  have lower : Function.Injective (fun z => enc (choose z)) := by
    intro a b eq
    have h : complete place (choose a)=complete place (choose b) := by
      rw [←good,←good]; exact congrArg read eq
    have f := (same_code inj _ _).2 h
    rw [right,right] at f
    exact f
  have h := Fintype.card_le_of_injective _ lower
  rw [card_code,Fintype.card_fin] at h
  exact h

theorem exact_cut {place : Word j → Word m} (inj : Function.Injective place)
    (empty : place nilB=nilB) (n : ℕ) :
    Works t u q place n ↔ width t u j q m≤n :=
  ⟨necessary inj empty,sufficient⟩

theorem executable_step {A B Y S K K' R : Type}
    (readOld : A → Y → S → R) (readNew : B → S → R)
    (old : A→K) (new : B→K') (extend : A→Y→B)
    (correct : ∀h y, readNew (extend h y)=readOld h y)
    (a : ∀x z, old x=old z → readOld x=readOld z)
    (b : ∀x z, readNew x=readNew z → new x=new z) (start : A) :
    ∃ step : K→Y→K',∀x y,step (old x) y=new (extend x y) := by
  let hist := fun k => if h : ∃x,old x=k then Classical.choose h else start
  refine ⟨fun k y => new (extend (hist k) y),?_⟩
  intro x y
  have hx : ∃z,old z=old x := ⟨x,rfl⟩
  have f : old (hist (old x))=old x := by
    unfold hist; rw [dite_eq_left hx]; exact Classical.choose_spec hx
  apply b
  rw [correct,correct,a _ _ f]


theorem high_mark (q : ℕ) (jle : j≤m) :
    2^j+(2^(q+1)-1)*2^m≤2^(q+1+m) := by
  have p := Nat.two_pow_pos (q+1)
  have a := Nat.pow_le_pow_right (n:=2) (by decide) jle
  rw [Nat.pow_add 2 (q+1),Nat.sub_mul,Nat.one_mul]
  have b := Nat.le_mul_of_pos_left (2^m) p
  omega

theorem low_mark (q j m : ℕ) :
    2^(q+m)<2^j+(2^(q+1)-1)*2^m := by
  rw [Nat.pow_add]
  have pos := Nat.two_pow_pos q
  have a : 2^q≤2^(q+1)-1 := by rw [Nat.pow_succ];omega
  have b := Nat.mul_le_mul_right (2^m) a
  have c := Nat.two_pow_pos j
  omega

theorem ceil_nonzero (q t u B : ℕ) (jle : j≤m) :
    width t u j (q+1) m ≤ 2^B ↔ m*t+u+(q+1+m)≤B := by
  unfold width
  constructor
  · intro enough
    have low := Nat.mul_lt_mul_of_pos_left (low_mark q j m) (Nat.two_pow_pos (m*t+u))
    have cr := low.trans_le enough
    rw [←Nat.pow_add,Nat.pow_lt_pow_iff_right (show 1<2 by decide)] at cr
    omega
  intro b
  have upper := Nat.mul_le_mul_left (2^(m*t+u)) (high_mark q jle)
  rw [←Nat.pow_add] at upper
  exact upper.trans (Nat.pow_le_pow_right (by decide) b)

theorem ceil_zero (j t u B m : ℕ) :
    width t u j 0 m ≤ 2^B ↔ m*t+u+j≤B := by
  simp only [width,Nat.pow_zero,Nat.sub_self,Nat.zero_mul,Nat.add_zero,←Nat.pow_add]
  exact Nat.pow_le_pow_iff_right (by decide)

theorem ceil_width {r i : ℕ} (B : ℕ) (jle : j≤m) (qi : q≤i) (qr : q≤r) :
    width (r-q) (i-q) j q m ≤ 2^B ↔
    m*r+i+(if q=0 then j else 0) ≤ B+m*(q-1) := by
  cases q with
  | zero => simpa using ceil_zero j r i B m
  | succ q =>
    rw [ceil_nonzero q _ _ _ jle, ite_eq_right (Nat.succ_ne_zero q),Nat.succ_sub_one]
    have e : m*(r-(q+1)) + (m*q+m)=m*r := by
      rw [←Nat.mul_succ,←Nat.mul_add,Nat.sub_add_cancel qr]
    omega

theorem no_side_channel {r i : ℕ} (B : ℕ)
    (place : Word j→Word m) (inj : Function.Injective place) (empty : place nilB=nilB)
    (jle : j≤m) (qi : q≤i) (qr : q≤r) :
    Works (r-q) (i-q) q place (2^B) ↔
      m*r+i+(if q=0 then j else 0) ≤ B+m*(q-1) := by
  rw [exact_cut inj empty,ceil_width B jle qi qr]

structure Sweep (d r : ℕ) where
  drops : ℕ→ℕ
  hit : ℕ→ℕ
  final : drops d=r
  cap : ∀i,i≤d → drops i≤r ∧ drops i≤i
  indices : ∀k,1≤k → k≤r → 1≤hit k ∧ hit k≤d
  reach : ∀i,i≤d → ∀k,1≤k → k≤r → drops i<k → i<hit k
  previous : ∀k,1≤k → k≤r → drops (hit k-1)=k-1

def fits {d r : ℕ} (P : Sweep d r) (m B : ℕ) :=
  ∀ i,i≤d → width (r-P.drops i) (i-P.drops i) 0 (P.drops i) m ≤ 2^B

def caps {r : ℕ} (d m B : ℕ) (a : ℕ→ℕ) (_ : 0<r) :=
  d+m≤B ∧ ∀k, 2≤k → k≤r → m*r+(a k-1) ≤ B+m*(k-2)

variable {d r B : ℕ}

theorem fit_profile (P : Sweep d r) :
    fits P m B ↔ ∀i,i≤d → m*r+i ≤ B+m*(P.drops i-1) := by
  have a : ∀i,i≤d → (width (r-P.drops i) (i-P.drops i) 0 (P.drops i) m ≤ 2^B ↔
      m*r+i ≤ B+m*(P.drops i-1)) := by
    intro i hi
    rw [ceil_width B (Nat.zero_le _) (P.cap i hi).2 (P.cap i hi).1]
    simp
  exact ⟨fun h i hi => (a i hi).mp (h i hi),fun h i hi => (a i hi).mpr (h i hi)⟩

theorem hit_program (P : Sweep d r) (hr : 2≤r) :
    fits P m B ↔ caps d m B P.hit (r:=r) (by omega) := by
  rw [fit_profile]
  have e : m*r = m*(r-1)+m := by
    rw [←Nat.mul_succ,show (r-1).succ=r by omega]
  constructor
  · intro good
    constructor
    · have h := good d (by omega)
      rw [P.final] at h
      omega
    intro k top kr
    have a := (P.indices k (by omega) kr).2
    have h := good (P.hit k-1) (by omega)
    rw [P.previous k (by omega) kr] at h
    exact h
  rintro ⟨endpoints,steps⟩ i hi
  by_cases hd : P.drops i=r
  · rw [hd]; omega
  have z := (P.cap i hi).1
  let k := max 2 (P.drops i+1)
  have f : i<P.hit k := P.reach i hi k (by omega) (by omega) (by omega)
  have eq : P.drops i-1=k-2 := by omega
  rw [eq]
  exact (Nat.add_le_add_left (by omega : i≤P.hit k-1) _).trans (steps k (by omega) (by omega))

theorem seen_bits_do_not_help {i : ℕ} (jr : j≤m) (qi : q≤i) (qr : q≤r)
    (ok : width (r-q) (i-q) j q m ≤ 2^B) :
    width (r-q) (i-q) 0 q m ≤ 2^B := by
  rw [ceil_width B jr qi qr] at ok
  rw [ceil_width B (Nat.zero_le _) qi qr]
  simp only [ite_self,Nat.add_zero]
  omega

theorem order_via_flags {Orders Flags : Type}
    (P : Orders→Sweep d r) (S : Flags→ℕ→ℕ) (hr : 2≤r)
    (fromOrder : ∀o,∃f,∀k,2≤k → k≤r → S f k≤(P o).hit k)
    (fromFlag : ∀f,∃o,∀k,2≤k → k≤r → (P o).hit k≤S f k) :
    (∃o,fits (P o) m B) ↔ (∃f,caps d m B (S f) (r:=r) (by omega)) := by
  have mono : ∀(a b:ℕ→ℕ),(∀k,2≤k → k≤r → a k≤b k) →
     caps d m B b (r:=r) (by omega) → caps d m B a (r:=r) (by omega) := by
    intro a b le good
    refine ⟨good.1,?_⟩
    intro k hk kr
    have e := good.2 k hk kr
    have f := le k hk kr
    omega
  constructor
  · rintro ⟨o,ok⟩
    obtain ⟨f,hf⟩ := fromOrder o
    exact ⟨f,mono _ _ hf ((hit_program (P o) hr).mp ok)⟩
  rintro ⟨f,ok⟩
  obtain ⟨o,ho⟩ := fromFlag f
  exact ⟨o,(hit_program (P o) hr).mpr (mono _ _ ho ok)⟩


-- Raw suffix labels may be changed only by the same surjective test map
-- for equal *seen* answers. The ignored output coordinates are queryable
-- copies of the raw suffix, independent of the history.
def twisted {Y : Type} (proj : Word u → Word q → Y → Word t) (extra : Y → Word m)
    (a : Replies t u q m) : Y → Word u × Word q × Word m :=
  fun y =>
   let h := a nilB
   (h.1,h.2.1,addB (extra y) (a (proj h.1 h.2.1 y)).2.2)

theorem physical_test {Y : Type} (y₀ : Y)
    (proj : Word u → Word q → Y → Word t) (extra : Y → Word m)
    (onto : ∀v c,Function.Surjective (proj v c))
    {place : Word j → Word m} (inj : Function.Injective place)
    (x z : Story t u j q m) :
    twisted proj extra (complete place x)=twisted proj extra (complete place z) ↔
    compress place x=compress place z := by
  rw [same_code inj]
  refine ⟨fun h => ?_,congrArg (twisted proj extra)⟩
  have seen : x.spare=z.spare := congrArg Prod.fst (congrFun h y₀)
  have cross : x.active=z.active := congrArg (fun p => p.2.1) (congrFun h y₀)
  funext v
  obtain ⟨y,hy⟩ := onto x.spare x.active v
  have hnew : addB (extra y) ((complete place x) (proj x.spare x.active y)).2.2 =
      addB (extra y) ((complete place z) (proj z.spare z.active y)).2.2 :=
      congrArg (fun p => p.2.2) (congrFun h y)
  rw [←seen,←cross,hy] at hnew
  exact Prod.ext seen (Prod.ext cross (cancel hnew))

abbrev Slice (place : Word j → Word m) (c : Word q) :=
    {p : Mark j q m // (raw place p).1=c}

def zeroSlice (place : Word j → Word m) :
    Slice place (nilB:Word q) ≃ Word j where
  toFun a := match a.val with
    | Sum.inl b => b
    | Sum.inr _ => nilB
  invFun b := ⟨Sum.inl b,rfl⟩
  left_inv := by
    rintro ⟨(b|⟨v,w⟩),e⟩
    · rfl
    exact False.elim (v.property e)
  right_inv := fun _ => rfl

def activeSlice (place : Word j → Word m) {c : Word q} (ne : c≠nilB) :
    Slice place c ≃ Word m where
  toFun a := match a.val with
    | Sum.inl _ => nilB
    | Sum.inr p => p.2
  invFun b := ⟨Sum.inr (⟨c,ne⟩,b),rfl⟩
  left_inv := by
    rintro ⟨(b|⟨v,w⟩),e⟩
    · exact False.elim (ne e.symm)
    have eq : (⟨c,ne⟩:NZ q)=v := Subtype.ext e.symm
    apply Subtype.ext
    exact congrArg (fun y => Sum.inr (y,w)) eq
  right_inv := fun _ => rfl

theorem public_card (place : Word j → Word m) (c : Word q) (t : ℕ) :
    Fintype.card (Mat t m × Slice place c) =
      2^(m*t + (if c=nilB then j else m)) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,card_word,←Nat.pow_mul]
  by_cases e : c=nilB
  · subst c
    rw [Fintype.card_congr (zeroSlice place),card_word,←Nat.pow_add]
    simp
  rw [Fintype.card_congr (activeSlice place e),card_word,←Nat.pow_add,ite_eq_right e]

theorem public_peak (place : Word j → Word m) (t q : ℕ) (jle : j≤m) :
    (∀c:Word q,Fintype.card (Mat t m × Slice place c) ≤ 2^B) ↔
      m*t+(if q=0 then j else m)≤B := by
  simp only [public_card,Nat.pow_le_pow_iff_right (show 1<2 by decide)]
  constructor
  · intro h
    by_cases e : q=0
    · simpa [e] using h nilB
    let i : Fin q := ⟨0,by omega⟩
    have non : basis i≠nilB := by
      intro z
      have f := congrFun z i
      simp [basis,nilB] at f
    simpa [e,non] using h (basis i)
  intro h c
  by_cases e : q=0
  · have z : c=nilB := by
      funext i
      have f := i.isLt
      omega
    simpa [z,e] using h
  rw [ite_eq_right e] at h
  by_cases z : c=nilB
  · rw [ite_eq_left z];omega
  rw [ite_eq_right z]
  exact h

theorem charged_board (t u q B : ℕ) (jle : j≤m) :
    width t u j q m≤2^B ↔
    (u+q)+(m*t+(if q=0 then j else m))≤B := by
  cases q with
  | zero => rw [ceil_zero];simp;omega
  | succ q =>
    rw [ceil_nonzero q _ _ _ jle,ite_eq_right (Nat.succ_ne_zero q)]
    omega


-- Conditional on the geometric alternatives and one nested witness,
-- certify a single integer threshold, including the endpoint and every k>=5.
theorem lifted_gap {F : Type} {L g : ℕ}
    (S : F→ℕ→ℕ) (p : 0<L) (hr : 6≤r) (gl : 6*L≤g)
    (upper : ∀f k, 2≤k → k≤r → S f k≤15*L)
    (obstruction : ∀f, g≤S f 2 ∨ g+3*L≤S f 3)
    (nested : ∃f,S f 2≤g ∧ S f 3≤g+3*L ∧ S f 4≤12*L) :
    (∃f,caps (15*L) (3*L) B (S f) (r:=r) (by omega)) ↔
      3*L*r+g≤B+1 := by
  constructor
  · rintro ⟨f,_,h⟩
    rcases obstruction f with h₂|h₃
    · have t₂ := h 2 (by decide) (by omega)
      simp only [Nat.sub_self,Nat.mul_zero] at t₂
      omega
    have t₃ := h 3 (by decide) (by omega)
    rw [show 3-2=1 by decide,Nat.mul_one] at t₃
    omega
  intro b
  obtain ⟨f,t₂,t₃,t₄⟩ := nested
  refine ⟨f,?_,?_⟩
  · have high := Nat.mul_le_mul_left (3*L) hr
    omega
  intro k k₂ kr
  by_cases a : k=2
  · subst k; omega
  by_cases b' : k=3
  · subst k
    rw [show 3-2=1 by decide,Nat.mul_one]; omega
  by_cases c : k=4
  · subst k
    rw [show 4-2=2 by decide]; omega
  have h := upper f k k₂ kr
  have gain := Nat.mul_le_mul_left (3*L) (show 3≤k-2 by omega)
  omega


-- Syndrome posterior with integer likelihood units. All exact rational
-- probabilities are stated by cross multiplication.
def shear (f : Word d → Word m) (y : Word d × Word m) : Word d × Word m :=
  (y.1,addB y.2 (f y.1))

theorem shear_twice (f : Word d → Word m) (y : Word d × Word m) :
    shear f (shear f y) = y := by
  refine Prod.ext rfl ?_
  funext i
  change ((y.2 i ^^ f y.1 i) ^^ f y.1 i) = y.2 i
  simp

theorem shear_test (f : Word d → Word m) (x y : Word d × Word m) :
    shear f x=y ↔ x=shear f y := by
  constructor
  · intro e; rw [←e,shear_twice]
  intro e; rw [e,shear_twice]

variable {X : Type} [Fintype X]

def mass (h : X) (v : X→ℕ) :=
  ∑ x, (v x + (if x=h then Fintype.card X * v x else 0))

theorem likelihood (h : X) (v : X→ℕ) :
    mass h v = (∑ x, v x) + Fintype.card X * v h := by
  unfold mass
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq']

theorem mass_one (h : X) :
    mass h (fun _ => 1) = 2 * Fintype.card X := by
  rw [likelihood]
  simp [Nat.two_mul]

theorem balanced_bit (f : X→Bool) (e : X ≃ X) (swap : ∀x, f (e x)= !(f x)) :
    2 * (∑x, (f x).toNat) = Fintype.card X := by
  let v : X→ℕ := fun x => (f x).toNat
  change 2 * (∑x, v x) = _
  rw [Nat.two_mul]
  calc
    _ = (∑x, v x) + ∑x, v (e x) := by rw [e.sum_comp]
    _ = ∑_x:X, (1:ℕ) := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp only [v,swap]
      cases f x <;> rfl
    _ = _ := by simp

theorem posterior_bit (h : X) (f : X→Bool)
    (fair : 2 * (∑x, (f x).toNat) = Fintype.card X) :
    4 * mass h (fun x => (f x).toNat) =
      (1 + 2*(f h).toNat) * mass h (fun _ => 1) := by
  rw [mass_one,likelihood]
  cases b : f h <;> simp <;> omega

theorem independent_bit (h : X) (n : ℕ) (v : X→ℕ) (fair : ∀x, 2*v x=n) :
    2 * mass h v = n * mass h (fun _ => 1) := by
  rw [likelihood,mass_one,Nat.mul_add,Nat.two_mul,←Finset.sum_add_distrib]
  have a : (∑x, (v x + v x)) = ∑ _x:X, n := by
    apply Finset.sum_congr rfl
    intro x _
    rw [←Nat.two_mul,fair]
  rw [a,Finset.sum_const,Finset.card_univ,
    Nat.mul_left_comm 2 (Fintype.card X),fair]
  simp [Nat.mul_comm,Nat.mul_two,Nat.mul_add]

end Provenance
end
#print axioms Provenance.left_nil
#print axioms Provenance.right_nil
#print axioms Provenance.cancel
#print axioms Provenance.zero_input
#print axioms Provenance.zero_map
#print axioms Provenance.column
#print axioms Provenance.one_column
#print axioms Provenance.fill
#print axioms Provenance.card_word
#print axioms Provenance.card_nz
#print axioms Provenance.card_code
#print axioms Provenance.exact_report
#print axioms Provenance.all_codes
#print axioms Provenance.raw_inj
#print axioms Provenance.recover_columns
#print axioms Provenance.answer_inj
#print axioms Provenance.same_code
#print axioms Provenance.sufficient
#print axioms Provenance.necessary
#print axioms Provenance.exact_cut
#print axioms Provenance.executable_step
#print axioms Provenance.high_mark
#print axioms Provenance.low_mark
#print axioms Provenance.ceil_nonzero
#print axioms Provenance.ceil_zero
#print axioms Provenance.ceil_width
#print axioms Provenance.no_side_channel
#print axioms Provenance.fit_profile
#print axioms Provenance.hit_program
#print axioms Provenance.seen_bits_do_not_help
#print axioms Provenance.order_via_flags
#print axioms Provenance.physical_test
#print axioms Provenance.public_card
#print axioms Provenance.public_peak
#print axioms Provenance.charged_board
#print axioms Provenance.lifted_gap
#print axioms Provenance.shear_twice
#print axioms Provenance.shear_test
#print axioms Provenance.likelihood
#print axioms Provenance.mass_one
#print axioms Provenance.balanced_bit
#print axioms Provenance.posterior_bit
#print axioms Provenance.independent_bit
