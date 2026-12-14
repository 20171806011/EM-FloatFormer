import Std

/-! Counting inverses and prefix-optimal fixed-width disposal for an online handoff.
The finite network is described by incoming lists; repeated predecessors
represent distinct incoming symbol ports. Port lists are disjoint by occurrence.
The emitted colour is mandatory and cannot be chosen by the encoder.
-/
namespace Handoff

def dropSlot {m : Nat} (c x : Fin (m + 1)) (h : x ≠ c) : Fin m :=
  ⟨if x.val < c.val then x.val else x.val - 1, by
    have hne : x.val ≠ c.val := fun he => h (Fin.ext he)
    split <;> omega⟩

theorem dropSlot_injective {m : Nat} {c x y : Fin (m + 1)} (hx : x ≠ c) (hy : y ≠ c)
    (h : dropSlot c x hx = dropSlot c y hy) : x = y := by
  have a : x.val ≠ c.val := fun he => hx (Fin.ext he)
  have b : y.val ≠ c.val := fun he => hy (Fin.ext he)
  have hv := congrArg Fin.val h
  simp only [dropSlot] at hv
  apply Fin.ext
  split at hv <;> split at hv <;> omega

theorem inj_bound {n m : Nat} (f : Fin n → Fin m) (hi : Function.Injective f) : n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f 0)
    | succ m =>
      have hn : ∀ i : Fin n, f i.succ ≠ f 0 := by
        intro i h
        exact Fin.succ_ne_zero i (hi h)
      let g : Fin n → Fin m := fun i => dropSlot (f 0) (f i.succ) (hn i)
      have gi : Function.Injective g := by
        intro i j he
        have h := hi (dropSlot_injective (hn i) (hn j) he)
        exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
      exact Nat.succ_le_succ (ih g gi)

def pack {m w : Nat} (p : Fin m × Fin w) : Fin (m * w) :=
  ⟨p.1.val * w + p.2.val, by
    have h := Nat.mul_le_mul_right w (Nat.succ_le_of_lt p.1.isLt)
    rw [Nat.succ_mul] at h
    omega⟩

theorem pack_injective {m w : Nat} : Function.Injective (@pack m w) := by
  intro x y he
  have h := congrArg Fin.val he
  simp only [pack] at h
  have tr : ∀ (a b : Fin m × Fin w), a.1.val * w + a.2.val = b.1.val * w + b.2.val →
      a.1.val ≤ b.1.val := by
    intro a b eq
    apply Nat.le_of_not_lt
    intro h'
    have hh := Nat.mul_le_mul_right w (Nat.succ_le_of_lt h')
    rw [Nat.succ_mul] at hh
    omega
  have ha := Nat.le_antisymm (tr x y h) (tr y x h.symm)
  rw [ha] at h
  exact Prod.ext (Fin.ext ha) (Fin.ext (Nat.add_left_cancel h))

def splitRank {n m w : Nat} (hw : 0 < w) (h : n ≤ m * w) (i : Fin n) : Fin m × Fin w :=
  (⟨i.val / w, (Nat.div_lt_iff_lt_mul hw).mpr (Nat.lt_of_lt_of_le i.isLt h)⟩,
   ⟨i.val % w, Nat.mod_lt i.val hw⟩)

theorem rank_inverse {n m w : Nat} (hw : 0 < w) (h : n ≤ m * w) (i : Fin n) :
    (pack (splitRank hw h i)).val = i.val := by
  simp only [pack, splitRank]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem splitRank_injective {n m w : Nat} (hw : 0 < w) (h : n ≤ m * w) :
    Function.Injective (splitRank hw h) := by
  intro i j eq
  have hp := congrArg (fun p => (pack p).val) eq
  rw [rank_inverse, rank_inverse] at hp
  exact Fin.ext hp

def Fits (n m w : Nat) : Prop := ∃ f : Fin n → Fin m × Fin w, Function.Injective f

theorem fits_iff {n m w : Nat} (hw : 0 < w) : Fits n m w ↔ n ≤ m * w := by
  constructor
  · rintro ⟨f, hi⟩
    exact inj_bound (pack ∘ f) (Function.Injective.comp pack_injective hi)
  · intro h
    exact ⟨splitRank hw h, splitRank_injective hw h⟩

def ceilQ (n w : Nat) := (n + w - 1) / w

theorem ceil_iff {n w k : Nat} (hw : 0 < w) : ceilQ n w ≤ k ↔ n ≤ k * w := by
  rw [ceilQ, Nat.div_le_iff_le_mul hw]
  omega

theorem ceil_cover (n : Nat) {w : Nat} (hw : 0 < w) : n ≤ ceilQ n w * w :=
  (ceil_iff hw).mp (Nat.le_refl _)

theorem ceil_mono {n m w : Nat} (hw : 0 < w) (h : n ≤ m) : ceilQ n w ≤ ceilQ m w :=
  (ceil_iff hw).mpr (Nat.le_trans h (ceil_cover m hw))

theorem ceil_one (n : Nat) : ceilQ n 1 = n := by simp [ceilQ]

abbrev Counts (P : Type) := P → Nat
abbrev Layer (P Q : Type) := Q → List (List P)

variable {P Q : Type}

def mass (m : Counts P) : List P → Nat
  | [] => 0
  | p :: ps => m p + mass m ps

def load (m : Counts P) : List (List P) → Nat
  | [] => 0
  | bucket :: rest => max (mass m bucket) (load m rest)

def next (f : Layer P Q) (m : Counts P) (e : Nat) : Counts Q :=
  fun q => ceilQ (load m (f q)) (2 ^ e)

def Realizable (f : Layer P Q) (m : Counts P) (e : Nat) (z : Counts Q) : Prop :=
  ∀ q, ∀ b ∈ f q, Fits (mass m b) (z q) (2 ^ e)

theorem load_le_iff {m : Counts P} {bs : List (List P)} {r : Nat} :
    load m bs ≤ r ↔ ∀ b ∈ bs, mass m b ≤ r := by
  induction bs with
  | nil => simp [load]
  | cons b bs ih => simp [load, Nat.max_le, ih]

theorem layer_iff {f : Layer P Q} {m : Counts P} {e : Nat} {z : Counts Q} :
    Realizable f m e z ↔ ∀ q, next f m e q ≤ z q := by
  have hw : 0 < 2 ^ e := Nat.pow_pos (by decide)
  simp only [Realizable, fits_iff hw, next, ceil_iff hw, load_le_iff]

theorem rank_realizes (f : Layer P Q) (m : Counts P) (e : Nat) :
    Realizable f m e (next f m e) := layer_iff.mpr (fun _ => Nat.le_refl _)

theorem mass_scaled {m z : Counts P} {D : Nat} (h : ∀ p, m p ≤ D * z p) (ps : List P) :
    mass m ps ≤ D * mass z ps := by
  induction ps with
  | nil => simp [mass]
  | cons p ps ih =>
    simp only [mass, Nat.mul_add]
    exact Nat.add_le_add (h p) ih

theorem load_scaled {m z : Counts P} {D : Nat} (h : ∀ p, m p ≤ D * z p) (bs : List (List P)) :
    load m bs ≤ D * load z bs := by
  apply load_le_iff.mpr
  intro b hb
  exact Nat.le_trans (mass_scaled h b)
    (Nat.mul_le_mul_left D (load_le_iff.mp (Nat.le_refl (load z bs)) b hb))

theorem layer_reserve {f : Layer P Q} {m z : Counts P} {d b : Nat} {w : Counts Q}
    (h : ∀ p, m p ≤ 2^d * z p) (hz : Realizable f z b w) :
    ∀ q, next f m (d+b) q ≤ w q := by
  intro q
  have ha := (ceil_iff (n := load z (f q)) (Nat.pow_pos (by decide : 0 < 2) (n := b))).mp
                (layer_iff.mp hz q)
  apply (ceil_iff (Nat.pow_pos (by decide : 0 < 2) (n := d+b))).mpr
  calc
    load m (f q) ≤ 2^d * load z (f q) := load_scaled h _
    _ ≤ 2^d * (w q * 2^b) := Nat.mul_le_mul_left _ ha
    _ = w q * 2^(d+b) := by rw [Nat.pow_add, Nat.mul_left_comm]

theorem fewer_slots {f : Layer P Q} {m : Counts P} {a d : Nat} {w : Counts Q}
    (h : ∀ q, next f m (d+a) q ≤ w q) :
    ∀ q, next f m a q ≤ 2^d * w q := by
  intro q
  have ha := (ceil_iff (n := load m (f q)) (Nat.pow_pos (by decide : 0 < 2) (n := d+a))).mp
              (h q)
  apply (ceil_iff (Nat.pow_pos (by decide : 0 < 2) (n := a))).mpr
  rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm (w q)] at ha
  exact ha

theorem rank_path_minimal {f : Nat → Layer P P} {m z : Nat → Counts P} {e : Nat → Nat}
    (hi : ∀ p, m 0 p ≤ z 0 p) (hm : ∀ t, m (t+1) = next (f t) (m t) (e t))
    (hz : ∀ t, Realizable (f t) (z t) (e t) (z (t+1))) (t : Nat) :
    ∀ p, m t p ≤ z t p := by
  induction t with
  | zero => exact hi
  | succ t ih =>
    rw [hm]
    have h : ∀ p, m t p ≤ 2^0 * z t p := by simpa using ih
    simpa using layer_reserve h (hz t)

/-- Counts are the whole after-step state, including retained work records.
    Labels enumerate logical answers once each in applications. -/
structure Job (X : Type) where
  graph : Layer X X
  labels : List X
  cap : Nat

def Within (j : Job P) (z : Counts P) := mass z j.labels ≤ j.cap

theorem within_mono {j : Job P} {m z : Counts P} (h : ∀ p, m p ≤ z p)
    (hz : Within j z) : Within j m := by
  have h' : ∀ p, m p ≤ 1 * z p := by simpa using h
  have t := mass_scaled h' j.labels
  rw [Nat.one_mul] at t
  exact Nat.le_trans t hz

def Smallest (j : Job P) (m : Counts P) (a : Nat) : Prop :=
  Within j (next j.graph m a) ∧ ∀ b, Within j (next j.graph m b) → a ≤ b

/-- The word length, not its contents, is fixed by this schedule. -/
inductive Schedule (X : Type) :
    Counts X → List (Job X) → List Nat → Counts X → Prop
  | stop (m) : Schedule X m [] [] m
  | step {m u w j js a as'} : Realizable j.graph m a u → Within j u →
      Schedule X u js as' w → Schedule X m (j :: js) (a :: as') w

inductive Greedy (X : Type) :
    Counts X → List (Job X) → List Nat → Counts X → Prop
  | stop (m) : Greedy X m [] [] m
  | step {m w j js a as'} : Smallest j m a →
      Greedy X (next j.graph m a) js as' w → Greedy X m (j :: js) (a :: as') w

theorem greedy_valid {m w : Counts P} {jobs : List (Job P)} {as' : List Nat}
    (g : Greedy P m jobs as' w) : Schedule P m jobs as' w := by
  induction g with
  | stop _ => exact .stop _
  | step h _ ih => exact .step (rank_realizes _ _ _) h.1 ih

theorem least_nat {f : Nat → Prop} {k : Nat} (hf : f k) :
    ∃ n, f n ∧ ∀ r, f r → n ≤ r := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ r, r < k ∧ f r
    · obtain ⟨r, hr, hr'⟩ := h
      exact ih r hr hr'
    · exact ⟨k, hf, fun r hr => Nat.le_of_not_lt (fun hlt => h ⟨r, hlt, hr⟩)⟩

theorem reserve_step {m z w : Counts P} {d b a : Nat} {j : Job P}
    (h : ∀ p, m p ≤ 2^d * z p) (hz : Realizable j.graph z b w) (hc : Within j w)
    (hg : Smallest j m a) :
    a ≤ d+b ∧ ∀ p, next j.graph m a p ≤ 2^(d+b-a) * w p := by
  have r := layer_reserve h hz
  have ha := hg.2 _ (within_mono r hc)
  refine ⟨ha, fewer_slots ?_⟩
  rw [Nat.sub_add_cancel ha]
  exact r

theorem greedy_exists_aux {m z w : Counts P} {d : Nat} {jobs : List (Job P)}
    {bs : List Nat} (h : ∀ p, m p ≤ 2^d * z p) (r : Schedule P z jobs bs w) :
    ∃ as' v, Greedy P m jobs as' v := by
  induction r generalizing m d with
  | stop _ => exact ⟨[], m, .stop _⟩
  | @step z u w j js b bs hz hc _ ih =>
    have hf : Within j (next j.graph m (d+b)) := within_mono (layer_reserve h hz) hc
    obtain ⟨a, ha⟩ := least_nat (f := fun a => Within j (next j.graph m a)) hf
    obtain ⟨as', v, g⟩ := ih (reserve_step h hz hc ha).2
    exact ⟨a :: as', v, .step ha g⟩

theorem greedy_exists {m z w : Counts P} {jobs : List (Job P)} {bs : List Nat}
    (h : ∀ p, m p ≤ z p) (r : Schedule P z jobs bs w) :
    ∃ as' v, Greedy P m jobs as' v := by
  apply greedy_exists_aux (d := 0) _ r
  simpa using h

theorem prefix_bound_aux {m z v w : Counts P} {jobs : List (Job P)} {as' bs : List Nat}
    {d : Nat} (h : ∀ p, m p ≤ 2^d * z p) (g : Greedy P m jobs as' v)
    (r : Schedule P z jobs bs w) (k : Nat) :
    (as'.take k).sum ≤ d + (bs.take k).sum := by
  induction g generalizing d z bs k with
  | stop _ => simp
  | @step m v j js a as' ha _ ih =>
    cases r with
    | @step _ u _ _ _ b bs hz hc rest =>
      obtain ⟨hle, hnext⟩ := reserve_step h hz hc ha
      cases k with
      | zero => simp
      | succ k =>
        have t := ih hnext rest k
        simp only [List.take_succ_cons, List.sum_cons]
        omega

theorem prefix_optimal {m z v w : Counts P} {jobs : List (Job P)} {as' bs : List Nat}
    (h : ∀ p, m p ≤ z p) (g : Greedy P m jobs as' v) (r : Schedule P z jobs bs w)
    (k : Nat) : (as'.take k).sum ≤ (bs.take k).sum := by
  have h' : ∀ p, m p ≤ 2^0 * z p := by simpa using h
  simpa using prefix_bound_aux h' g r k

theorem greedy_complete {m : Counts P} {jobs : List (Job P)} :
    (∃ bs w, Schedule P m jobs bs w) ↔
    ∃ as' v, Greedy P m jobs as' v ∧ Schedule P m jobs as' v ∧
      ∀ z bs w, (∀ p, m p ≤ z p) → Schedule P z jobs bs w →
        ∀ k : Nat, (as'.take k).sum ≤ (bs.take k).sum := by
  constructor
  · rintro ⟨bs, w, r⟩
    obtain ⟨as', v, g⟩ := greedy_exists (fun p => Nat.le_refl (m p)) r
    exact ⟨as', v, g, greedy_valid g, fun _ _ _ h r' k => prefix_optimal h g r' k⟩
  · rintro ⟨as', v, _, r, _⟩
    exact ⟨as', v, r⟩


/-! Integer envelope: a block of t+1 updates can wait until the final
    update to pay, and every schedule pays the counting lower bound. -/

def cold (f : Layer P P) (m : Counts P) : Nat → Counts P
  | 0 => m
  | t+1 => next f (cold f m t) 0

def ones (X : Type) : Counts X := fun _ => 1

def peak (m : Counts P) : List P → Nat
  | [] => 0
  | p::ps => max (m p) (peak m ps)

def envelope (f : Layer P P) (labels : List P) (n : Nat) :=
  peak (cold f (ones P) n) labels

theorem zero_cost (f : Layer P Q) (m : Counts P) (q : Q) :
    next f m 0 q = load m (f q) := by simp [next, ceil_one]

theorem paid_contraction {f : Layer P Q} {m z : Counts P} {e : Nat} {w : Counts Q}
    {d : Nat} (h : ∀ p, m p ≤ d * z p) (hz : Realizable f z e w) :
    ∀ q, next f m 0 q ≤ (d * 2^e) * w q := by
  intro q
  have hc := (ceil_iff (n := load z (f q)) (Nat.two_pow_pos e)).mp (layer_iff.mp hz q)
  rw [zero_cost, Nat.mul_assoc, Nat.mul_comm (2^e)]
  exact Nat.le_trans (load_scaled h _) (Nat.mul_le_mul_left _ hc)

theorem cold_scaled {m z : Counts P} {d : Nat} (f : Layer P P)
    (h : ∀ p, m p ≤ d * z p) (t : Nat) :
    ∀ p, cold f m t p ≤ d * cold f z t p := by
  induction t with
  | zero => exact h
  | succ t ih =>
    simp only [cold]
    simpa using paid_contraction ih (rank_realizes f (cold f z t) 0)

theorem cold_add (f : Layer P P) (m : Counts P) (k n : Nat) :
    cold f m (k+n) = cold f (cold f m k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change next f (cold f m (k+n)) 0 = next f (cold f (cold f m k) n) 0
    rw [ih]

theorem peak_le_iff {m : Counts P} {ps : List P} {R : Nat} :
    peak m ps ≤ R ↔ ∀ p ∈ ps, m p ≤ R := by
  induction ps with
  | nil => simp [peak]
  | cons p ps ih => simp [peak, Nat.max_le, ih]

theorem peak_bound (m : Counts P) {ps : List P} {p : P} (h : p ∈ ps) :
    m p ≤ peak m ps := peak_le_iff.mp (Nat.le_refl (peak m ps)) p h

theorem peak_mass (m : Counts P) (ps : List P) : peak m ps ≤ mass m ps := by
  induction ps with
  | nil => simp [peak, mass]
  | cons p ps ih =>
    simp only [peak, mass]
    omega

theorem cold_peak_bound {f : Layer P P} {m : Counts P} {ps : List P}
    (allP : ∀ p, p ∈ ps) (n : Nat) (p : P) :
    cold f m n p ≤ peak m ps * envelope f ps n := by
  have h : ∀ y, m y ≤ peak m ps * ones P y := by
    intro y
    simpa [ones] using peak_bound m (allP y)
  exact Nat.le_trans (cold_scaled f h n p)
    (Nat.mul_le_mul_left _ (peak_bound _ (allP p)))

theorem envelope_submul (f : Layer P P) {ps : List P} (allP : ∀ p, p ∈ ps) (k n : Nat) :
    envelope f ps (k+n) ≤ envelope f ps k * envelope f ps n := by
  unfold envelope
  rw [cold_add]
  exact peak_le_iff.mpr (fun p _ => cold_peak_bound allP n p)

theorem cold_lower_aux {jobs : List (Job P)} {es : List Nat} {m z w : Counts P}
    {f : Layer P P} {d : Nat} (h : ∀ p, m p ≤ d * z p) (r : Schedule P z jobs es w)
    (hf : ∀ j ∈ jobs, j.graph = f) :
    ∀ p, cold f m jobs.length p ≤ (d * 2^es.sum) * w p := by
  induction r generalizing m d with
  | stop _ => simpa [cold] using h
  | @step z u w j js b bs hz _ _ ih =>
    have hj := hf j (by simp)
    rw [hj] at hz
    have hr := ih (paid_contraction h hz) (fun k hk => hf k (by simp [hk]))
    rw [List.length_cons, Nat.add_comm, cold_add,
        List.sum_cons, Nat.pow_add, ← Nat.mul_assoc]
    exact hr

theorem envelope_converse {jobs : List (Job P)} {es : List Nat} {z w : Counts P}
    {f : Layer P P} (h : ∀ p, 1 ≤ z p) (r : Schedule P z jobs es w)
    (hf : ∀ j ∈ jobs, j.graph = f) (ps : List P) :
    envelope f ps jobs.length ≤ 2^es.sum * mass w ps := by
  have h' : ∀ p, ones P p ≤ 1 * z p := by simpa [ones] using h
  have hr := cold_lower_aux h' r hf
  rw [Nat.one_mul] at hr
  apply peak_le_iff.mpr
  intro p hp
  have hp' := Nat.le_trans (peak_bound w hp) (peak_mass w ps)
  exact Nat.le_trans (hr p) (Nat.mul_le_mul_left _ hp')

theorem envelope_bits {jobs : List (Job P)} {es : List Nat} {z w : Counts P}
    {f : Layer P P} (h : ∀ p, 1 ≤ z p) (r : Schedule P z jobs es w)
    (hf : ∀ j ∈ jobs, j.graph = f) {ps : List P} {B : Nat} (hw : mass w ps ≤ 2^B) :
    envelope f ps jobs.length ≤ 2^(es.sum+B) := by
  rw [Nat.pow_add]
  exact Nat.le_trans (envelope_converse h r hf ps) (Nat.mul_le_mul_left _ hw)

def block (f : Layer P P) (m : Counts P) (t e : Nat) : Counts P :=
  next f (cold f m t) e

theorem block_compression (f : Layer P P) {ps : List P} (allP : ∀ p, p ∈ ps)
    (m : Counts P) (t e : Nat) :
    peak (block f m t e) ps ≤ ceilQ (peak m ps * envelope f ps (t+1)) (2^e) := by
  apply peak_le_iff.mpr
  intro p _
  apply ceil_mono (Nat.two_pow_pos e)
  have h := cold_peak_bound (f := f) (m := m) allP (t+1) p
  rw [cold, zero_cost] at h
  exact h

theorem block_reset (f : Layer P P) {ps : List P} (allP : ∀ p, p ∈ ps)
    (t e : Nat) (h : envelope f ps (t+1) ≤ 2^e) :
    peak (block f (ones P) t e) ps ≤ 1 := by
  apply Nat.le_trans (block_compression f allP _ _ _)
  apply (ceil_iff (Nat.two_pow_pos _)).mpr
  have hp : peak (ones P) ps ≤ 1 := peak_le_iff.mpr (fun _ _ => Nat.le_refl _)
  exact Nat.mul_le_mul hp h

/-! One reset/flip bit. False = 0; True = 1. Each list represents one
    returned symbol colour. Repeated colour-zero empty buckets are omitted. -/

def rf : Layer Bool Bool
  | false => [[false, true], [true]]
  | true => [[false]]

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n

theorem rf_load (m : Counts Bool) :
    load m (rf false) = m false + m true ∧ load m (rf true) = m false := by
  simp only [rf, load, mass, Nat.add_zero]
  omega

theorem rf_step (m : Counts Bool) (e : Nat) :
    next rf m e false = ceilQ (m false + m true) (2^e) ∧
    next rf m e true = ceilQ (m false) (2^e) := by
  simp only [next, (rf_load m).1, (rf_load m).2, and_self]

theorem rf_copies (t : Nat) :
    cold rf (ones Bool) t false = fib (t+2) ∧ cold rf (ones Bool) t true = fib (t+1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [cold, zero_cost, zero_cost, (rf_load _).1, (rf_load _).2, ih.1, ih.2]
    constructor <;> rfl

theorem rf_states (t : Nat) :
    mass (cold rf (ones Bool) t) [false,true] = fib (t+3) := by
  simp only [mass, Nat.add_zero, (rf_copies t).1, (rf_copies t).2]
  rfl

theorem rf_one_disposal_suffices (m : Counts Bool) (h : 1 ≤ m true) :
    mass (next rf m 1) [false,true] ≤ mass m [false,true] := by
  simp only [mass, Nat.add_zero, (rf_step m 1).1, (rf_step m 1).2, ceilQ]
  omega

def divisible (m : Counts Bool) (d : Nat) : Prop := d ∣ m false ∧ d ∣ m true

inductive NoRound : Counts Bool → List Nat → Counts Bool → Prop
  | stop (m) : NoRound m [] m
  | step {m u w e es} : m false + m true = 2^e * u false → m false = 2^e * u true →
      NoRound u es w → NoRound m (e :: es) w

theorem rf_exact_divisor {m w : Counts Bool} {es : List Nat} (hr : NoRound m es w) :
    divisible m (2^es.sum) := by
  induction hr with
  | stop m => simp [divisible]
  | @step m u w e es h1 h2 _ ih =>
    rw [List.sum_cons, Nat.pow_add]
    have a := Nat.mul_dvd_mul_left (2^e) ih.1
    have b := Nat.mul_dvd_mul_left (2^e) ih.2
    rw [← h1] at a
    rw [← h2] at b
    exact ⟨b, (Nat.dvd_add_right b).mp a⟩

theorem rf_run_bound {m w : Counts Bool} {es : List Nat} (hr : NoRound m es w)
    (h0 : m false > 0) (h1 : m true > 0) :
    2 * 2^es.sum ≤ mass m [false,true] := by
  have d := rf_exact_divisor hr
  have a := Nat.le_of_dvd h0 d.1
  have b := Nat.le_of_dvd h1 d.2
  simp only [mass, Nat.add_zero]
  omega

end Handoff
