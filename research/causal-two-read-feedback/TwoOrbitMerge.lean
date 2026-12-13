import TwoDyadics

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section SnapDigit

def snapNum (H : ℕ) (x c : ℝ) (j : ℕ) : ℤ := ⌊(2:ℝ)^H*2^j*x+c⌋

def snapVal (H : ℕ) (x c : ℝ) (j : ℕ) := (snapNum H x c j:ℝ)*pix (j+H)

variable {A : Type} {H i p j k : ℕ} {x b : ℝ} {C : A → ℝ}

theorem snap_error (H : ℕ) (x c : ℝ) (j : ℕ) :
    -1<(snapNum H x c j:ℝ)-(2^H*2^j*x+c) ∧
    (snapNum H x c j:ℝ)-(2^H*2^j*x+c)≤0 := by
  unfold snapNum
  constructor
  · linarith only [Int.lt_floor_add_one ((2:ℝ)^H*2^j*x+c)]
  exact sub_nonpos.mpr (Int.floor_le _)

theorem snap_discrepancy (H : ℕ) (x c : ℝ) (j k : ℕ) :
    let u := snapNum H x c (j+1)-snapNum H x c (k+1)-
      2*(snapNum H x c j-snapNum H x c k);
    -3<u ∧ u<3 := by
  have hx := snap_error H x c j
  have hy := snap_error H x c k
  have hf := snap_error H x c (j+1)
  have hg := snap_error H x c (k+1)
  rw [pow_succ] at hf hg
  dsimp
  suffices hh : (-3:ℝ) < (snapNum H x c (j+1):ℝ)-snapNum H x c (k+1)-
       2*(snapNum H x c j-snapNum H x c k:ℝ) ∧
      (snapNum H x c (j+1):ℝ)-snapNum H x c (k+1)-
       2*(snapNum H x c j-snapNum H x c k:ℝ) < 3 by exact_mod_cast hh
  constructor <;> linarith only [hx,hy,hf,hg]

theorem snap_divides (h : biasSymbol H C x b j=biasSymbol H C x b k) (a : A) :
    (2:ℤ)^H ∣ snapNum H x (C a+b) j-snapNum H x (C a+b) k := by
  have he := mod_digit.mp (congrFun h a)
  simpa only [snapNum,add_assoc] using he

end SnapDigit

section SnapShift

variable {A : Type} {H i p j k : ℕ} {x b : ℝ} {C : A → ℝ}

theorem snap_linear (hH : 2≤H)
    (h : biasSymbol H C x b j=biasSymbol H C x b k)
    (h' : biasSymbol H C x b (j+1)=biasSymbol H C x b (k+1)) (a : A) :
    snapNum H x (C a+b) (j+1)-snapNum H x (C a+b) (k+1)=
      2*(snapNum H x (C a+b) j-snapNum H x (C a+b) k) := by
  have hu := snap_discrepancy H x (C a+b) j k
  dsimp only at hu
  have hv := (pow_dvd_pow (2:ℤ) hH).trans
    (dvd_sub (snap_divides h' a) (dvd_mul_of_dvd_right (snap_divides h a) (2:ℤ)))
  norm_num at hv
  omega

theorem snap_repeat (hH : 2≤H)
    (h : Matches (biasSymbol H C x b) i p j) (hij : i≤j) (a : A) :
    (2:ℤ)^(j-i+H) ∣ snapNum H x (C a+b) j-snapNum H x (C a+b) (j-p) := by
  induction j, hij using Nat.le_induction with
  | base => simpa only [Nat.sub_self,Nat.zero_add] using snap_divides (h.2.2 i le_rfl le_rfl) a
  | succ j hj ih =>
    have hp := h.2.1
    have hh := h.2.2 (j+1) (by omega) le_rfl
    rw [show j+1-p=j-p+1 by omega] at hh
    rw [show j+1-p=j-p+1 by omega,snap_linear hH (h.2.2 j hj (by omega)) hh a,
      show j+1-i+H=j-i+H+1 by omega,pow_succ',mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)]
    exact ih ⟨h.1,hp,fun n hn hu => h.2.2 n hn (by omega)⟩

end SnapShift

section SnapMerge

variable {A : Type} {H i p j k : ℕ} {x b : ℝ} {C : A → ℝ}

theorem snap_after (H : ℕ) (x c : ℝ) (hij : i≤j) :
    (2:ℝ)^i*snapVal H x c j=(snapNum H x c j:ℝ)*pix (j-i+H) := by
  rw [snapVal,mul_left_comm,show j+H=i+(j-i+H) by omega,pix_shift]

theorem snap_finish (H : ℕ) (x c : ℝ) (j : ℕ) :
    stripDigit (snapVal H x c j) (j+H)=0 := by
  change Int.fract ((2:ℝ)^(j+H)*snapVal H x c j)=0
  rw [snapVal,mul_left_comm,pix_mul,mul_one,Int.fract_intCast]

theorem snap_merge (hH : 2≤H)
    (h : Matches (biasSymbol H C x b) i p j) (hij : i≤j) (a : A) :
    stripDigit (snapVal H x (C a+b) j) i =
      stripDigit (snapVal H x (C a+b) (j-p)) (i-p) := by
  obtain ⟨u,hu⟩ := snap_repeat hH h hij a
  have hp := h.2.1
  have he : (2:ℝ)^i*snapVal H x (C a+b) j =
      (2:ℝ)^(i-p)*snapVal H x (C a+b) (j-p)+u := by
    rw [snap_after H x (C a+b) hij,snap_after H x (C a+b) (Nat.sub_le_sub_right hij p),
      show j-p-(i-p)=j-i by omega,←sub_eq_iff_eq_add',←sub_mul,←Int.cast_sub,hu]
    push_cast
    rw [mul_right_comm,pix_mul,one_mul]
  change Int.fract ((2:ℝ)^i*snapVal H x (C a+b) j)=
    Int.fract ((2:ℝ)^(i-p)*snapVal H x (C a+b) (j-p))
  rw [he,Int.fract_add_intCast]

end SnapMerge

section MarkerType

variable {A : Type} {i j k n d p B Q R : ℕ} {S : ℕ → A}

/-- Type of a potential reset. -/
def markWord (S : ℕ → A) (Q n : ℕ) : Fin (Q+1) → A := fun t => S (n+t.val)

def spacedPeriod (B Q : ℕ) := B≤Q ∧ ∀ d, 0<d → d<B → d ∣ Q

theorem factorial_period {B : ℕ} (h : 0<B) : spacedPeriod B (Nat.factorial B) := by
  exact ⟨Nat.le_of_dvd (Nat.factorial_pos B) (Nat.dvd_factorial h le_rfl),
    fun _ hp hb => Nat.dvd_factorial hp hb.le⟩

theorem word_period (h : markWord S Q n=markWord S Q (n+d)) (hd : d ∣ Q) :
    S n=S (n+Q) := by
  have hf : ∀ j, d*j≤Q → S n=S (n+d*j) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ] at hj
      have he := congrFun h ⟨d*j,by omega⟩
      change S (n+d*j)=S (n+d+d*j) at he
      rw [Nat.mul_succ,show n+(d*j+d)=n+d+d*j by omega]
      exact (ih (by omega)).trans he
  obtain ⟨j,hj⟩ := hd
  simpa only [←hj] using hf j hj.ge

theorem word_separated (hBQ : spacedPeriod B Q) (hk : n<k)
    (hc : S n≠S (n+Q)) (he : markWord S Q n=markWord S Q k) :
    n+B≤k := by
  by_contra! hn
  have hd := hBQ.2 (k-n) (by omega) (by omega)
  apply hc
  apply word_period _ hd
  rwa [show n+(k-n)=k by omega]

theorem word_local (h : Matches S i p j) (hn : i≤n) (hj : n+Q≤j) :
    markWord S Q n=markWord S Q (n-p) := by
  funext t
  have ht := t.isLt
  have hp := h.2.1
  have he := h.2.2 (n+t.val) (by omega) (by omega)
  rwa [show n+t.val-p=n-p+t.val by omega] at he

end MarkerType

section MarkerLocal

def vacantAt (B : ℕ) (M : ℕ → Prop) (n : ℕ) :=
  ∀ k, M k → n+B≤k ∨ k+B≤n

def markLocal {A : Type} (S : ℕ → A) (R : ℕ) (M : ℕ → Prop) :=
  ∀ ⦃i p j n : ℕ⦄, Matches S i p j → i+R≤n → n+R≤j → (M n ↔ M (n-p))

def markPass {A : Type} (S : ℕ → A) (B Q : ℕ) :
    List (Fin (Q+1) → A) → ℕ → Prop
  | [],_ => False
  | t::ts,n => markPass S B Q ts n ∨
      (S n≠S (n+Q) ∧ markWord S Q n=t ∧ vacantAt B (markPass S B Q ts) n)

variable {A : Type} {i j k n p B Q R : ℕ} {S : ℕ → A} {M : ℕ → Prop}

theorem vacant_local (hm : markLocal S R M) (h : Matches S i p j)
    (hn : i+(R+B)≤n) (hj : n+(R+B)≤j) :
    vacantAt B M n ↔ vacantAt B M (n-p) := by
  have hp := h.2.1
  constructor
  · intro hv k hk
    by_contra! he
    have hu := hm (n:=k+p) h (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hu
    have hh := hv (k+p) (hu.mpr hk)
    omega
  intro hv k hk
  by_contra! he
  have hh := hv (k-p) ((hm h (by omega) (by omega)).mp hk)
  omega

theorem pass_local (S : ℕ → A) (B Q : ℕ) (ts : List (Fin (Q+1) → A)) :
    markLocal S (ts.length*(B+Q)) (markPass S B Q ts) := by
  induction ts with
  | nil => intro i p j n _ _ _;simp [markPass]
  | cons t ts ih =>
    intro i p j n h hn hj
    simp only [List.length_cons,Nat.succ_mul] at hn hj
    have hp := h.2.1
    have h₀ := ih (n:=n) h (by omega) (by omega)
    have h₁ := h.2.2 n (by omega) (by omega)
    have h₂ := h.2.2 (n+Q) (by omega) (by omega)
    rw [show n+Q-p=n-p+Q by omega] at h₂
    have h₃ := word_local (Q:=Q) (n:=n) h (by omega) (by omega)
    have h₄ := vacant_local (B:=B) (n:=n) ih h (by omega) (by omega)
    simp only [markPass,h₀,h₁,h₂,h₃,h₄]

end MarkerLocal

section MarkerSet

variable {A : Type} {i j k n p B Q R : ℕ} {S : ℕ → A} {M : ℕ → Prop}

def markSpread (B : ℕ) (M : ℕ → Prop) :=
  ∀ ⦃n k : ℕ⦄, n<k → M n → M k → n+B≤k

structure IsMarking (S : ℕ → A) (B Q R : ℕ) (M : ℕ → Prop) : Prop where
  spread : markSpread B M
  covers : ∀ n, S n≠S (n+Q) → vacantAt B M n → M n
  agrees : markLocal S R M

theorem pass_spread (S : ℕ → A) (hBQ : spacedPeriod B Q)
    (ts : List (Fin (Q+1) → A)) :
    markSpread B (markPass S B Q ts) := by
  induction ts with
  | nil => intro n k _ hn;simp [markPass] at hn
  | cons t ts ih =>
    intro n k hk hn hu
    simp only [markPass] at hn hu
    rcases hn with hn|⟨ha,hb,hc⟩ <;> rcases hu with hu|⟨hf,hg,hh⟩
    · exact ih hk hn hu
    · have he := hh n hn
      omega
    · have he := hc k hu
      omega
    exact word_separated hBQ hk ha (hb.trans hg.symm)

theorem pass_covers (ts : List (Fin (Q+1) → A))
    (ht : markWord S Q n ∈ ts) (hc : S n≠S (n+Q))
    (hv : vacantAt B (markPass S B Q ts) n) :
    markPass S B Q ts n := by
  induction ts with
  | nil => simp at ht
  | cons t ts ih =>
    have hv' : vacantAt B (markPass S B Q ts) n := by
      intro k hk
      exact hv k (by rw [markPass]; exact .inl hk)
    rw [markPass]
    rcases List.mem_cons.mp ht with he|he
    · exact .inr ⟨hc,he,hv'⟩
    exact .inl (ih he hv')

open Classical in
def markRadius (A : Type) [Fintype A] (B Q : ℕ) :=
  Fintype.card (Fin (Q+1) → A)*(B+Q)

theorem marking_exists [Fintype A] (S : ℕ → A) (hBQ : spacedPeriod B Q) :
    ∃ M : ℕ → Prop, IsMarking S B Q (markRadius A B Q) M := by
  classical
  let ts := (Finset.univ : Finset (Fin (Q+1) → A)).toList
  refine ⟨markPass S B Q ts,pass_spread S hBQ ts,fun n hc hv =>
    pass_covers ts (by simp [ts]) hc hv,?_⟩
  simpa only [ts,Finset.length_toList,Finset.card_univ,markRadius] using pass_local S B Q ts

theorem mark_quiet (hB : 0<B) (hm : IsMarking S B Q R M)
    (hBQ : spacedPeriod B Q)
    (h : ∀ k, i≤k → k≤j → ¬M k) :
    Matches S (i+B+Q) Q j := by
  by_cases hp : 0<Q
  · refine ⟨hp,by omega,?_⟩
    intro n ha hb
    have hq := hBQ.1
    have hv : vacantAt B M (n-Q) := by
      intro k hk
      by_contra! he
      exact h k (by omega) (by omega) hk
    by_contra he
    have hn : S (n-Q)≠S (n-Q+Q) := by rwa [Nat.sub_add_cancel (by omega : Q≤n),ne_comm]
    exact h (n-Q) (by omega) (by omega) (hm.covers _ hn hv)
  have he := hBQ.1
  omega

end MarkerSet

section GridOrigin

variable {A : Type} {i j k n p B Q R : ℕ} {S : ℕ → A} {M : ℕ → Prop}

open Classical in
def lastOrigin (M : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | j+1 => if M (j+1) then j+1 else lastOrigin M j

theorem origin_spec (M : ℕ → Prop) (j : ℕ) :
    lastOrigin M j≤j ∧ (lastOrigin M j=0 ∨ M (lastOrigin M j)) ∧
      ∀ k≤j, M k → k≤lastOrigin M j := by
  induction j with
  | zero => simp [lastOrigin]
  | succ j ih =>
    rw [lastOrigin]
    split
    · rename_i hh
      exact ⟨le_rfl,.inr hh,fun _ h _ => h⟩
    rename_i hh
    refine ⟨ih.1.trans (Nat.le_succ _),ih.2.1,?_⟩
    intro k hk hm
    exact ih.2.2 k (Nat.lt_succ_iff.mp (lt_of_le_of_ne hk (fun he => hh (by rw [he] at hm;exact hm)))) hm

theorem origin_le (M : ℕ → Prop) (j : ℕ) : lastOrigin M j≤j := (origin_spec M j).1

theorem origin_mono (M : ℕ → Prop) : Monotone (lastOrigin M) := by
  intro i j h
  rcases (origin_spec M i).2.1 with he|he
  · rw [he];exact Nat.zero_le _
  exact (origin_spec M j).2.2 _ ((origin_le M i).trans h) he

theorem origin_same (h : k≤j) (he : lastOrigin M j≤k) :
    lastOrigin M k=lastOrigin M j := by
  refine le_antisymm (origin_mono M h) ?_
  rcases (origin_spec M j).2.1 with hh|hh
  · rw [hh];exact Nat.zero_le _
  exact (origin_spec M k).2.2 _ he hh

theorem origin_shift (hm : markLocal S R M) (h : Matches S i p (j+R))
    (hn : i+R≤lastOrigin M j) :
    lastOrigin M (j-p)=lastOrigin M j-p := by
  have hp := h.2.1
  have hp' := h.1
  obtain ⟨he,hh,hu⟩ := origin_spec M j
  obtain ⟨he',hh',hu'⟩ := origin_spec M (j-p)
  refine le_antisymm ?_ ?_
  · by_contra! hf
    have hk := hh'.resolve_left (by omega)
    have hw := hm (n:=lastOrigin M (j-p)+p) h (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hw
    have hv := hu _ (by omega) (hw.mpr hk)
    omega
  exact hu' _ (by omega) ((hm (n:=lastOrigin M j) h hn (by omega)).mp
    (hh.resolve_left (by omega)))

end GridOrigin

section GridSpread

def logRoot (M : ℕ → Prop) (q z : ℕ) := q*lastOrigin M (z/q)

def logPick (M : ℕ → Prop) (q a z : ℕ) := a ∣ z-logRoot M q z

variable {M : ℕ → Prop} {q a z w B : ℕ}

theorem root_le (M : ℕ → Prop) (q z : ℕ) : logRoot M q z≤z :=
  (Nat.mul_le_mul_left q (origin_le M _)).trans (Nat.mul_div_le z q)

theorem root_same (hq : 0<q) (h : z≤w) (he : logRoot M q w≤z) :
    logRoot M q z=logRoot M q w := by
  unfold logRoot at *
  rw [origin_same (Nat.div_le_div_right (c:=q) h) ((Nat.le_div_iff_mul_le hq).mpr
    (by rwa [mul_comm]))]

theorem log_grid (M : ℕ → Prop) (hq : 0<q) (ha : 0<a) (z : ℕ) :
    ∃ w, w≤z ∧ z<w+a ∧ logPick M q a w := by
  let k := logRoot M q z
  have hk : k≤z := root_le M q z
  let w := k+a*((z-k)/a)
  have he := Nat.div_add_mod (z-k) a
  have hh := Nat.mod_lt (z-k) ha
  have hw : w≤z := by unfold w;omega
  refine ⟨w,hw,by unfold w;omega,?_⟩
  rw [logPick,root_same hq hw (show k≤w by unfold w;omega)]
  exact ⟨(z-k)/a,by show w-k=_;unfold w;omega⟩

theorem ordinary_spread (hq : 0<q) (h : z<w) (hz : logPick M q a z)
    (hw : logPick M q a w) (hn : logRoot M q w<w) :
    z+a≤w := by
  by_cases he : logRoot M q w≤z
  · rw [logPick,root_same hq h.le he] at hz
    have hh := Nat.dvd_sub hw hz
    rw [show w-logRoot M q w-(z-logRoot M q w)=w-z by omega] at hh
    have hu := Nat.le_of_dvd (by omega : 0<w-z) hh
    omega
  have hu := Nat.le_of_dvd (by omega : 0<w-logRoot M q w) hw
  omega

theorem reset_spread (hq : 0<q) (hm : markSpread B M)
    (hz : logRoot M q z=z) (hw : logRoot M q w=w) (hp : 0<z) (h : z<w) :
    z+q*B≤w := by
  let i := lastOrigin M (z/q)
  let j := lastOrigin M (w/q)
  change q*i=z at hz
  change q*j=w at hw
  have hi := (origin_spec M (z/q)).2.1.resolve_left (show i≠0 by
    intro he;rw [he,Nat.mul_zero] at hz;omega)
  have hj := (origin_spec M (w/q)).2.1.resolve_left (show j≠0 by
    intro he;rw [he,Nat.mul_zero] at hw;omega)
  have hij : i<j := (Nat.mul_lt_mul_left hq).mp (by omega)
  have hu := Nat.mul_le_mul_left q (hm hij hi hj)
  rw [Nat.mul_add,hz,hw] at hu
  exact hu

end GridSpread

section GridSync

variable {A : Type} {i j k n p B Q R q a r : ℕ} {S : ℕ → A} {M : ℕ → Prop}

theorem pick_sample (M : ℕ → Prop) (hr : r<q) (a j : ℕ) :
    logPick M q a (r+q*j) ↔ a ∣ r+q*(j-lastOrigin M j) := by
  have hq := Nat.zero_lt_of_lt hr
  rw [logPick,logRoot,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt hr,Nat.zero_add,Nat.mul_sub,
    Nat.add_sub_assoc (Nat.mul_le_mul_left q (origin_le M j))]

theorem pick_match (hm : markLocal S R M) (h : Matches S i p (j+R))
    (hn : i+R≤lastOrigin M j) (hr : r<q) (hz : logPick M q a (r+q*j)) :
    logPick M q a (r+q*(j-p)) := by
  have hp := h.2.1
  rw [pick_sample M hr,origin_shift hm h hn,
    show j-p-(lastOrigin M j-p)=j-lastOrigin M j by omega]
  exact (pick_sample M hr _ _).mp hz

theorem pick_quiet (ha : a ∣ Q) (hj : lastOrigin M j+Q≤j)
    (hr : r<q) (hz : logPick M q a (r+q*j)) :
    logPick M q a (r+q*(j-Q)) := by
  rw [pick_sample M hr,origin_same (Nat.sub_le j Q) (by omega),
    show j-Q-lastOrigin M j=j-lastOrigin M j-Q by omega,Nat.mul_sub,
    ←Nat.add_sub_assoc (Nat.mul_le_mul_left q (by omega : Q≤j-lastOrigin M j))]
  exact Nat.dvd_sub ((pick_sample M hr _ _).mp hz) (dvd_mul_of_dvd_right ha q)

theorem pick_sync (hB : 0<B) (hm : IsMarking S B Q R M)
    (hBQ : spacedPeriod B Q) (ha : a ∣ Q) (hr : r<q) (hz : logPick M q a (r+q*j))
    (hj : matchDepth S (j+R)+R+B+Q≤j) :
    ∃ k p, k≤matchDepth S (j+R)+R+B+Q ∧
      Matches S k p j ∧ logPick M q a (r+q*(j-p)) := by
  let i := matchDepth S (j+R)
  change i+R+B+Q≤j at hj
  obtain ⟨p,hp⟩ := match_attained S (j+R)
  by_cases he : i+R≤lastOrigin M j
  · exact ⟨i,p,by omega,⟨hp.1,hp.2.1,fun _ hn hu => hp.2.2 _ hn (by omega)⟩,
      pick_match hm.agrees hp he hr hz⟩
  have hh : ∀ k, i+R≤k → k≤j → ¬M k := by
    intro k hk hu hf
    exact he (hk.trans ((origin_spec M j).2.2 k hu hf))
  exact ⟨i+R+B+Q,Q,le_rfl,mark_quiet hB hm hBQ hh,pick_quiet ha (by omega) hr hz⟩

end GridSync

section PathCharge

/-- For each generator either hit zero or merge into an earlier orbit
within its allocated length. -/
def LinkCharge (Z : Finset ℕ) (f : ℕ → ℝ) (L : ℕ → ℕ) :=
  ∀ z ∈ Z, ∃ k≤L z, stripDigit (f z) k=0 ∨
    ∃ w ∈ Z, w<z ∧ ∃ l, stripDigit (f z) k=stripDigit (f w) l

def shortPaths (Z : Finset ℕ) (f : ℕ → ℝ) (L : ℕ → ℕ) : Finset ℝ := by
  classical
  exact (Z.biUnion (fun z => (Finset.range (L z)).image (stripDigit (f z)))).erase 0

variable {Z : Finset ℕ} {f : ℕ → ℝ} {L : ℕ → ℕ} {x : ℝ} {i k : ℕ}

theorem short_paths : x∈shortPaths Z f L ↔
    x≠0 ∧ ∃ z∈Z, ∃ j<L z, stripDigit (f z) j=x := by
  simp [shortPaths]

theorem paths_price (Z : Finset ℕ) (f : ℕ → ℝ) (L : ℕ → ℕ) :
    (shortPaths Z f L).card ≤ ∑ z∈Z, L z := by
  unfold shortPaths
  refine Finset.card_erase_le.trans (Finset.card_biUnion_le.trans ?_)
  exact Finset.sum_le_sum fun z _ => Finset.card_image_le.trans (Finset.card_range (L z)).le

theorem paths_inside (Z : Finset ℕ) (f : ℕ → ℝ) (L : ℕ → ℕ) :
    CutsIn (shortPaths Z f L) := by
  intro x hx
  obtain ⟨hn,z,_,j,_,rfl⟩ := short_paths.mp hx
  have he := digit_bounds (f z) j
  exact ⟨lt_of_le_of_ne he.1 (Ne.symm hn),he.2⟩

theorem trail_zero (he : stripDigit x i=0) (k : ℕ) :
    stripDigit x (i+k)=0 := by
  induction k with
  | zero => exact he
  | succ k ih =>
    rw [←Nat.add_assoc,←strip_twice,ih]
    norm_num [twice]

theorem trail_merge {y : ℝ} {j : ℕ} (he : stripDigit x i=stripDigit y j) (k : ℕ) :
    stripDigit x (i+k)=stripDigit y (j+k) := by
  induction k with
  | zero => exact he
  | succ k ih => rw [←Nat.add_assoc,←Nat.add_assoc,←strip_twice,←strip_twice,ih]

end PathCharge

section PathClose

variable {Z : Finset ℕ} {f : ℕ → ℝ} {L : ℕ → ℕ} {z : ℕ}

theorem paths_cover (hc : LinkCharge Z f L) (hz : z∈Z) (i : ℕ) :
    stripDigit (f z) i=0 ∨ stripDigit (f z) i∈shortPaths Z f L := by
  induction z using Nat.strong_induction_on generalizing i with
  | ind z ih =>
    obtain ⟨j,hj,h⟩ := hc z hz
    by_cases hi : i<j
    · exact or_iff_not_imp_left.mpr fun hn => short_paths.mpr
        ⟨hn,z,hz,i,hi.trans_le hj,rfl⟩
    rw [show i=j+(i-j) by omega]
    rcases h with he|⟨w,hw,hu,l,he⟩
    · exact .inl (trail_zero he _)
    rw [trail_merge he]
    exact ih w hu hw _

theorem paths_forward (hc : LinkCharge Z f L) :
    Forward (shortPaths Z f L) := by
  intro x hx
  obtain ⟨_,z,hz,j,_,rfl⟩ := short_paths.mp hx
  rw [strip_twice]
  exact paths_cover hc hz _

end PathClose

section SnapSeed

variable {A : Type} {N B Q R q a H : ℕ} {M : ℕ → Prop} {x b : ℝ}

open Classical in
def logKeys (M : ℕ → Prop) (q a N : ℕ) :=
  (Finset.range (q*N)).filter (logPick M q a)

theorem mem_logKeys {z : ℕ} :
    z∈logKeys M q a N ↔ z<q*N ∧ logPick M q a z := by simp [logKeys]

def tick (hq : 0<q) (z : ℕ) : Fin q := ⟨z%q,Nat.mod_lt _ hq⟩

def snapSeed (hq : 0<q) (H : ℕ) (C : A → ℝ) (x b : ℝ)
    (g : Fin q → A) (z : ℕ) : ℝ :=
  snapVal H x (C (g (tick hq z))+b) (z/q)

theorem seed_sample (hq : 0<q) (H : ℕ) (C : A → ℝ) (x b : ℝ)
    (g : Fin q → A) (r : Fin q) (j : ℕ) :
    snapSeed hq H C x b g (r.val+q*j) =
      snapVal H x (C (g r)+b) j := by
  have he : tick hq (r.val+q*j)=r := by
    ext
    simp only [tick,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt]
  rw [snapSeed,he,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt r.isLt,Nat.zero_add]

def mergeBudget (H B Q R q : ℕ) (S : ℕ → A) (z : ℕ) :=
  matchDepth S (z/q+R)+R+B+Q+H

end SnapSeed

section SeedLink

variable {A : Type} {N B Q R q a H : ℕ} {M : ℕ → Prop} {x b : ℝ} {C : A → ℝ}

theorem tick_decomp (hq : 0<q) (z : ℕ) : ∃ r : Fin q, ∃ j, z=r.val+q*j :=
  ⟨tick hq z,z/q,(Nat.mod_add_div _ _).symm⟩

theorem seeds_link (hB : 0<B) (hH : 2≤H)
    (hm : IsMarking (biasSymbol H C x b) B Q R M)
    (hBQ : spacedPeriod B Q) (ha : a ∣ Q) (hq : 0<q) (g : Fin q → A) :
    LinkCharge (logKeys M q a N) (snapSeed hq H C x b g)
      (mergeBudget H B Q R q (biasSymbol H C x b)) := by
  intro z hz
  obtain ⟨r,j,rfl⟩ := tick_decomp hq z
  obtain ⟨ht,hz'⟩ := mem_logKeys.mp hz
  rw [mergeBudget,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt r.isLt,Nat.zero_add,seed_sample]
  by_cases hj : matchDepth (biasSymbol H C x b) (j+R)+R+B+Q≤j
  · obtain ⟨k,p,hk,hp,hw⟩ := pick_sync hB hm hBQ ha r.isLt hz' hj
    have hn := hp.1
    have hu := hp.2.1
    have hv := (Nat.mul_lt_mul_left hq).mpr (show j-p<j by omega)
    refine ⟨k,by omega,.inr ⟨r.val+q*(j-p),mem_logKeys.mpr ⟨by omega,hw⟩,
      by omega,k-p,?_⟩⟩
    rw [seed_sample]
    exact snap_merge hH hp (hk.trans hj) (g r)
  exact ⟨j+H,by omega,.inl (snap_finish _ _ _ _)⟩

end SeedLink

end Feedback

#print axioms Feedback.snap_error
#print axioms Feedback.snap_discrepancy
#print axioms Feedback.snap_divides
#print axioms Feedback.snap_linear
#print axioms Feedback.snap_repeat
#print axioms Feedback.snap_after
#print axioms Feedback.snap_finish
#print axioms Feedback.snap_merge
#print axioms Feedback.factorial_period
#print axioms Feedback.word_period
#print axioms Feedback.word_separated
#print axioms Feedback.word_local
#print axioms Feedback.vacant_local
#print axioms Feedback.pass_local
#print axioms Feedback.pass_spread
#print axioms Feedback.pass_covers
#print axioms Feedback.marking_exists
#print axioms Feedback.mark_quiet
#print axioms Feedback.origin_spec
#print axioms Feedback.origin_le
#print axioms Feedback.origin_mono
#print axioms Feedback.origin_same
#print axioms Feedback.origin_shift
#print axioms Feedback.root_le
#print axioms Feedback.root_same
#print axioms Feedback.log_grid
#print axioms Feedback.ordinary_spread
#print axioms Feedback.reset_spread
#print axioms Feedback.pick_sample
#print axioms Feedback.pick_match
#print axioms Feedback.pick_quiet
#print axioms Feedback.pick_sync
#print axioms Feedback.short_paths
#print axioms Feedback.paths_price
#print axioms Feedback.paths_inside
#print axioms Feedback.trail_zero
#print axioms Feedback.trail_merge
#print axioms Feedback.paths_cover
#print axioms Feedback.paths_forward
#print axioms Feedback.mem_logKeys
#print axioms Feedback.seed_sample
#print axioms Feedback.tick_decomp
#print axioms Feedback.seeds_link
