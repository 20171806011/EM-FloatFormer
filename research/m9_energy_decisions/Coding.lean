import Decision
import Noise

/-! Transfer a bounded decision protocol through a lossless report channel.
All quantifiers are over the original feasible-world list, which is shared by
both protocols. The encoder/decoder of a single response may depend on the
queried location but cannot depend on the unknown world or the previous noise. -/
namespace Dec08.Coding

open Decision

variable {W Q A B : Type}

/-- A target report can always be simulated as a valid source report on the
same world without another query. Labels and available source actions persist. -/
structure Simulation (ws : List W) (src : Model W Q A) (dst : Model W Q B) where
  convert : Q → B → A
  queries : ∀ q ∈ src.queries, q ∈ dst.queries
  labels : ∀ w ∈ ws, dst.label w = src.label w
  reads : ∀ w ∈ ws, ∀ q ∈ src.queries, ∀ b ∈ dst.answers, dst.allowed w q b = true →
    convert q b ∈ src.answers ∧ src.allowed w q (convert q b) = true

/-- Unreachable reports outside the original answer menu may stop immediately.
The depth parameter is unchanged. -/
noncomputable def relay (src : Model W Q A) (convert : Q → B → A) :
    {k : Nat} → Tree Q A k → Tree Q B k
  | _, .leaf b => .leaf b
  | _, .ask q br => .ask q (fun b => by
      classical
      exact if convert q b ∈ src.answers then relay src convert (br (convert q b)) else .leaf false)

theorem relay_sound {ws : List W} {src : Model W Q A} {dst : Model W Q B}
    (s : Simulation ws src dst) {k : Nat} (t : Tree Q A k) (hl : Legal src t) :
    Legal dst (relay src s.convert t) ∧
      ∀ w ∈ ws, Correct src w t → Correct dst w (relay src s.convert t) := by
  classical
  induction t with
  | leaf b =>
    exact ⟨trivial, fun w hw h => (s.labels w hw).trans h⟩
  | ask q br ih =>
    refine ⟨⟨s.queries q hl.1, ?_⟩, ?_⟩
    · intro b _
      by_cases hb : s.convert q b ∈ src.answers
      · simpa only [ite_eq_left hb] using (ih (s.convert q b) (hl.2 _ hb)).1
      · simp only [ite_eq_right hb, Legal]
    · intro w hw hc b hb hread
      obtain ⟨hin, hok⟩ := s.reads w hw q hl.1 b hb hread
      simpa only [ite_eq_left hin] using
        (ih (s.convert q b) (hl.2 _ hin)).2 w hw (hc _ hin hok)

theorem adapt_transfer {ws : List W} {src : Model W Q A} {dst : Model W Q B}
    (s : Simulation ws src dst) (k : Nat) (h : adapt src k ws = true) :
    adapt dst k ws = true := by
  obtain ⟨t, hl, hc⟩ := (adapt_iff_tree src k ws).mp h
  obtain ⟨hl', hc'⟩ := relay_sound s t hl
  exact (adapt_iff_tree dst k ws).mpr ⟨_, hl', fun w hw => hc' w hw (hc w hw)⟩

theorem fixed_transfer {ws : List W} {src : Model W Q A} {dst : Model W Q B}
    (s : Simulation ws src dst) (k : Nat) (h : fixed src k ws = true) :
    fixed dst k ws = true := by
  obtain ⟨qs,hlen,hq,hdec⟩ := (fixed_iff_plan src k ws).mp h
  refine (fixed_iff_plan dst k ws).mpr
    ⟨qs,hlen,fun q hmem => s.queries q (hq q hmem),(decodes_iff_separates dst ws qs).mpr ?_⟩
  intro u hu v hv hover
  rw [s.labels u hu, s.labels v hv]
  apply (decodes_iff_separates src ws qs).mp hdec u hu v hv
  intro q hmem
  obtain ⟨b,hb,hr₁,hr₂⟩ := hover q hmem
  obtain ⟨hin,h₁⟩ := s.reads u hu q (hq q hmem) b hb hr₁
  have h₂ := (s.reads v hv q (hq q hmem) b hb hr₂).2
  exact ⟨_,hin,h₁,h₂⟩

theorem same_budget_iff {ws : List W} {src : Model W Q A} {dst : Model W Q B}
    (forward : Simulation ws src dst) (backward : Simulation ws dst src) (k : Nat) :
    (adapt src k ws = true ↔ adapt dst k ws = true) ∧
    (fixed src k ws = true ↔ fixed dst k ws = true) :=
  ⟨⟨adapt_transfer forward k, adapt_transfer backward k⟩,
   ⟨fixed_transfer forward k, fixed_transfer backward k⟩⟩

def exactMenu (qs : List Q) (digits : List Nat) (read : W → Q → Nat) (tag : W → Bool) :
    Model W Q Nat where
  queries := qs
  answers := digits
  allowed := fun w x d => decide (read w x = d)
  label := tag

def noisyMenu (qs : List Q) (reports : List Nat) (read : W → Q → Nat) (tag : W → Bool)
    (p q : Nat) : Model W Q Nat where
  queries := qs
  answers := reports
  allowed := fun w x y => decide (read w x * q ≤ y+p ∧ y ≤ read w x * q + p)
  label := tag

/-- The noisy list may be any subset of legal-sized integers as long as it
contains the noiseless replay of each true digit. The noiseless digit menu
must represent every candidate world on every available probe. -/
theorem sub_tick_menu_iff (ws : List W) (qs : List Q) (digits reports : List Nat)
    (read : W → Q → Nat) (tag : W → Bool) (p q k : Nat) (small : 2*p < q)
    (hd : ∀ w ∈ ws, ∀ x ∈ qs, read w x ∈ digits)
    (hr : ∀ w ∈ ws, ∀ x ∈ qs, read w x * q ∈ reports) :
    (adapt (exactMenu qs digits read tag) k ws = true ↔
      adapt (noisyMenu qs reports read tag p q) k ws = true) ∧
    (fixed (exactMenu qs digits read tag) k ws = true ↔
      fixed (noisyMenu qs reports read tag p q) k ws = true) := by
  apply same_budget_iff
  · refine ⟨fun _ y => (y+p)/q, fun _ h => h, fun _ _ => rfl, ?_⟩
    intro w hw x hx y _ hy
    have hbounds : read w x * q ≤ y+p ∧ y ≤ read w x * q + p := of_decide_eq_true hy
    have he := M9Noise.round_read p q (read w x) y small hbounds.1 hbounds.2
    exact ⟨he ▸ hd w hw x hx, decide_eq_true he.symm⟩
  · refine ⟨fun _ d => d*q, fun _ h => h, fun _ _ => rfl, ?_⟩
    intro w hw x hx d _ hd'
    have he : read w x = d := of_decide_eq_true hd'
    subst d
    exact ⟨hr w hw x hx, decide_eq_true (by constructor <;> omega)⟩

/-- For bounded world amplitudes the finite menus here include *every* legal
nonnegative integer report, together with all exact replays. -/
theorem sub_tick_full_menu_iff (ws : List W) (qs : List Q) (M : Nat)
    (read : W → Q → Nat) (tag : W → Bool) (p q k : Nat) (small : 2*p < q)
    (hM : ∀ w ∈ ws, ∀ x ∈ qs, read w x ≤ M) :
    (adapt (exactMenu qs (List.range (M+1)) read tag) k ws = true ↔
      adapt (noisyMenu qs (List.range (M*q+p+1)) read tag p q) k ws = true) ∧
    (fixed (exactMenu qs (List.range (M+1)) read tag) k ws = true ↔
      fixed (noisyMenu qs (List.range (M*q+p+1)) read tag p q) k ws = true) := by
  apply sub_tick_menu_iff ws qs _ _ read tag p q k small
  · intro w hw x hx
    exact List.mem_range.mpr (Nat.lt_succ_of_le (hM w hw x hx))
  · intro w hw x hx
    have h := Nat.mul_le_mul_right q (hM w hw x hx)
    exact List.mem_range.mpr (by omega)

theorem full_menu_contains_all {M p q d y : Nat} (hd : d ≤ M) (hy : y ≤ d*q+p) :
    y ∈ List.range (M*q+p+1) := by
  have h := Nat.mul_le_mul_right q hd
  exact List.mem_range.mpr (by omega)

#print axioms relay_sound
#print axioms adapt_transfer
#print axioms fixed_transfer
#print axioms same_budget_iff
#print axioms sub_tick_menu_iff
#print axioms sub_tick_full_menu_iff
#print axioms full_menu_contains_all
end Dec08.Coding
