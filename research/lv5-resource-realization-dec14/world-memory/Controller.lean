import ParityMarginal
/-! Markov support splicing, followed by the sharp autonomous count/parity code.
    An idle tick is none; a charged noisy receipt is some b. -/
namespace WorldMemory
set_option maxHeartbeats 3000000

def readCount : List (Option Bool) → Nat
  | [] => 0
  | none::w => readCount w
  | some _::w => 1 + readCount w

def tracePhase : List (Option Bool) → Bool
  | [] => false
  | none::w => tracePhase w
  | some x::w => x ^^ tracePhase w

theorem count_append (u v : List (Option Bool)) :
    readCount (u++v)=readCount u+readCount v := by
  induction u with
  | nil => simp [readCount]
  | cons x u ih => cases x <;> simp [readCount,ih,Nat.add_assoc]

theorem phase_append (u v : List (Option Bool)) :
    tracePhase (u++v)=(tracePhase u ^^ tracePhase v) := by
  induction u with
  | nil => simp [tracePhase]
  | cons x u ih =>
    cases x
    · simp [tracePhase,ih]
    · simp [tracePhase,ih]

inductive Walk {S : Type} (step : S → Option Bool → S → Prop) : S → List (Option Bool) → S → Prop
  | nil (s : S) : Walk step s [] s
  | cons {s u v x w} : step s x u → Walk step u w v → Walk step s (x::w) v

theorem walk_append {S : Type} {step : S → Option Bool → S → Prop}
    {i j k : S} {u v : List (Option Bool)}
    (hu : Walk step i u j) (hv : Walk step j v k) : Walk step i (u++v) k := by
  induction hu with
  | nil => exact hv
  | cons hs _ ih => exact Walk.cons hs (ih hv)

theorem splice_signatures {S : Type} (step : S → Option Bool → S → Prop)
    (terminal : S → Bool → Prop) (init : S) (L : Nat)
    (complete : ∀ u s b, Walk step init u s → terminal s b →
       readCount u=L ∧ tracePhase u=b)
    (canFinish : ∀ u s, Walk step init u s →
       ∃ w t b, Walk step s w t ∧ terminal t b)
    {u v : List (Option Bool)} {s : S}
    (hu : Walk step init u s) (hv : Walk step init v s) :
    readCount u=readCount v ∧ tracePhase u=tracePhase v := by
  obtain ⟨w,t,b,hw,ht⟩ := canFinish u s hu
  obtain ⟨hcu,hpu⟩ := complete _ t b (walk_append hu hw) ht
  obtain ⟨hcv,hpv⟩ := complete _ t b (walk_append hv hw) ht
  rw [count_append] at hcu hcv
  rw [phase_append] at hpu hpv
  constructor
  · omega
  · have h := hpu.trans hpv.symm
    cases h1 : tracePhase u <;> cases h2 : tracePhase v <;> cases h3 : tracePhase w <;> simp_all

def codeDepth (i : Nat) : Nat := (i+1)/2
def codePhase (i : Nat) : Bool := decide (i%2=1)
def codeIndex (d : Nat) (p : Bool) : Nat := if p then 2*d-1 else 2*d

theorem code_injective {i j : Nat} (hd : codeDepth i=codeDepth j)
    (hp : codePhase i=codePhase j) : i=j := by
  unfold codeDepth at hd
  have hh : i%2=1 ↔ j%2=1 := by
    simpa [codePhase] using hp
  omega

theorem code_covers (d : Nat) (p : Bool) (hp : d=0 → p=false) :
    codeDepth (codeIndex d p)=d ∧ codePhase (codeIndex d p)=p := by
  cases p
  · simp [codeDepth,codePhase,codeIndex]
    omega
  · have hd : 0<d := by
      by_cases h : d=0
      · simpa using hp h
      · omega
    constructor
    · simp only [codeIndex, ↓reduceIte, codeDepth]
      omega
    · unfold codePhase codeIndex
      simp only [↓reduceIte,decide_eq_true_eq]
      omega

theorem code_admissible {L : Nat} (i : Fin (2*L+1)) :
    codeDepth i.val≤L ∧ (codeDepth i.val=0 → codePhase i.val=false) := by
  have h := i.isLt
  constructor
  · unfold codeDepth
    omega
  · intro hd
    have hi : i.val=0 := by unfold codeDepth at hd; omega
    simp [codePhase,hi]

theorem unique_list_image {A B : Type} (l : List A) (f : A → B) (hl : l.Nodup)
    (hi : ∀ x ∈ l, ∀ z ∈ l, f x = f z → x = z) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      have hxa := hi x (by simp [hx]) a (by simp) he
      exact hl.1 (hxa ▸ hx)
    · exact ih hl.2 (fun x hx z hz => hi x (by simp [hx]) z (by simp [hz]))

theorem finite_label_count {m M : Nat} (c : Fin m → Fin M) (h : Function.Injective c) :
    m≤M := by
  have hs : (List.finRange m).map c ⊆ List.finRange M := fun y _ => List.mem_finRange y
  have hn := unique_list_image (List.finRange m) c (List.nodup_finRange m)
    (fun _ _ _ _ hh => h hh)
  simpa only [List.length_map,List.length_finRange] using hn.length_le_of_subset hs

theorem exact_autonomous_lower {M L : Nat}
    (step : Fin M → Option Bool → Fin M → Prop)
    (terminal : Fin M → Bool → Prop) (init : Fin M)
    (complete : ∀ u s b, Walk step init u s → terminal s b →
       readCount u=L ∧ tracePhase u=b)
    (canFinish : ∀ u s, Walk step init u s →
       ∃ w t b, Walk step s w t ∧ terminal t b)
    (rich : ∀ d≤L, ∀ p, (d=0 → p=false) →
       ∃ s u, Walk step init u s ∧ readCount u=d ∧ tracePhase u=p) :
    2*L+1≤M := by
  classical
  have ex : ∀ j : Fin (2*L+1), ∃ s u,
      Walk step init u s ∧ readCount u=codeDepth j.val ∧ tracePhase u=codePhase j.val :=
    fun j => rich _ (code_admissible j).1 _ (code_admissible j).2
  let c := fun j => Classical.choose (ex j)
  apply finite_label_count c
  intro i j hij
  obtain ⟨u,hu,hdu,hpu⟩ := Classical.choose_spec (ex i)
  obtain ⟨v,hv,hdv,hpv⟩ := Classical.choose_spec (ex j)
  have h : c i=c j := hij
  change Walk step init u (c i) at hu
  change Walk step init v (c j) at hv
  rw [← h] at hv
  obtain ⟨hd,hp⟩ := splice_signatures step terminal init L complete canFinish hu hv
  exact Fin.ext (code_injective (hdu.symm.trans (hd.trans hdv)) (hpu.symm.trans (hp.trans hpv)))

theorem code_step (i : Nat) (x : Bool) :
    let j := codeIndex (codeDepth i+1) (codePhase i ^^ x)
    codeDepth j=codeDepth i+1 ∧ codePhase j=(codePhase i ^^ x) := by
  apply code_covers
  omega

theorem code_value_cap (d L : Nat) (p : Bool) (hd : d≤L) :
    codeIndex d p<2*L+1 := by
  cases p <;> simp only [codeIndex,Bool.false_eq_true,↓reduceIte] <;> omega

end WorldMemory
