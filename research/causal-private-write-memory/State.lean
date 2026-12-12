import Grid
noncomputable section
namespace Marginal

inductive Record
  | high (k : ℕ)
  | clock (late : Bool) (s w : ℝ)
  | overflow

def cap (K : Kit) (late : Bool) : ℝ := if late then K.P else K.β
def extra (K : Kit) (late : Bool) : ℝ := if late then 0 else K.β
def lengthCap (K : Kit) (late : Bool) := if late then 1 else K.η^K.p
def height (K : Kit) (late : Bool) := if late then longCount K else shortCount K
def radius (K : Kit) (s : ℝ) := phi K.p (max 1 s)

def window (K : Kit) (l : Bool) (s w x : ℝ) :=
  0 < x ∧ x ≤ 1 ∧ x ≤ phi K.p s ∧ phi K.p (s+w)-x ≤ due K l

def gapOK (K : Kit) (l : Bool) (b : ℝ) :=
  (K.η-extra K l)*phi K.p b ≤ K.r

structure Live (K : Kit) (t : Fin K.P) (l : Bool) (s w : ℝ) : Prop where
  cap_ok : 0 < cap K l
  phase_ok : Full K.p t.val (cap K l) K.r s w
  end_ok : 1 ≤ s+w
  age_ok : K.r^K.p*s ≤ lengthCap K l
  gap_ok : gapOK K l (s+w)

def legal (K : Kit) (t : Fin K.P) : Record → Prop
  | .high k => (k:ℝ) ≤ longCount K
  | .clock l s w => Live K t l s w
  | .overflow => True

def around (K : Kit) : Record → ℝ → Prop
  | .high k => tracks (allowance K) (point K k)
  | .clock l s w => window K l s w
  | .overflow => fun x => 0 < x ∧ x ≤ K.r

def centerAt (K : Kit) : Record → ℝ
  | .high k => point K k
  | .clock _ s _ => radius K s
  | .overflow => K.r

abbrev CardCode (K : Kit) := Unit ⊕ Bin (longCount K) ⊕
  LaneBin K.p K.r (shortCount K) ⊕ LaneBin K.p K.r (longCount K)

def encode (K : Kit) : Record → CardCode K
  | .high k => Sum.inr (Sum.inl (rankIn (longCount K) k))
  | .clock false s w =>
    Sum.inr (Sum.inr (Sum.inl (laneIndex K.p K.r K.β (shortCount K) s w)))
  | .clock true s w =>
    Sum.inr (Sum.inr (Sum.inr (laneIndex K.p K.r K.P (longCount K) s w)))
  | .overflow => Sum.inl ()

variable (K : Kit) {l : Bool} {s w x : ℝ} {t : Fin K.P}

theorem count_window (e : K.r^K.p*s ≤ lengthCap K l) (_hs : 0 < s) :
    K.r^K.p*s ≤ 1 ∧ s ≤ height K l * cap K l := by
  have rp := K.rp
  have pp := period_pos K
  cases l
  · change K.r^K.p*s ≤ K.η^K.p at e
    have h : K.η^K.p ≤ 1 := by simpa using pow_le_pow_left₀ K.ep K.top K.p
    refine ⟨e.trans h,?_⟩
    change s ≤ 2*K.η^(K.p-1)/K.r^K.p*K.β
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have z := mul_le_mul_of_nonneg_left K.half (pow_nonneg K.ep (K.p-1))
    have j := pos_p K
    rw [← pow_succ,show K.p-1+1=K.p by omega] at z
    linarith
  change K.r^K.p*s ≤ 1 at e
  refine ⟨e,?_⟩
  change s ≤ 1/((K.P:ℝ)*K.r^K.p)*K.P
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left e pp.le]

theorem active_of_live (f : Live K t l s w) :
    Active K.p t.val (cap K l) K.r (height K l) s w := by
  obtain ⟨a,b⟩ := count_window K f.age_ok f.phase_ok.size.1
  exact ⟨f.phase_ok,a,f.end_ok,b⟩

theorem code_unique (t : Fin K.P) (u v : Record) (a : legal K t u) (b : legal K t v)
    (e : encode K u = encode K v) : u=v := by
  cases u <;> cases v <;> simp only [encode,legal] at *
  · next j k =>
      have w := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj e))
      rw [rank_val a,rank_val b,Nat.floor_natCast,Nat.floor_natCast] at w
      rw [w]
  · next _ l _ _ => cases l <;> simp at e
  · contradiction
  · next l _ _ _ => cases l <;> simp at e
  · next l s w m h d =>
      have endgame (z : l=m) : Record.clock l s w = .clock m h d := by
        subst m
        have eq : laneIndex K.p K.r (cap K l) (height K l) s w =
            laneIndex K.p K.r (cap K l) (height K l) h d := by
          cases l <;> simpa [encode,cap,height] using e
        obtain ⟨x,y⟩ := lane_injective (pos_p K) K.rp a.cap_ok
          (active_of_live K a) (active_of_live K b) eq
        rw [x,y]
      apply endgame
      cases l <;> cases m <;> simp_all
  · next l _ _ => cases l <;> simp at e
  · contradiction
  · next l _ _ => cases l <;> simp at e

theorem radial_error (h : fits K.p K.r s w) (h1 : 1 ≤ s+w) :
    radius K s ≤ 1 ∧ radius K s-phi K.p (s+w) ≤ K.r := by
  have a : (0:ℝ) < max 1 s := zero_lt_one.trans_le (le_max_left _ _)
  have b : max 1 s ≤ s+w := max_le h1 (le_add_of_nonneg_right h.2.1.le)
  have g := later h K.rp.le (le_max_right 1 s)
  exact ⟨phi_cap (pos_p K) (le_max_left _ _),
    (interval_error (pos_p K) K.rp g (phi_pos _ _) (phi_pos _ _) b
    (phi_law (pos_p K) a) (phi_law (pos_p K) (a.trans_le b))
    (add_le_add_left (le_max_right _ _) _)).2⟩

theorem in_radius (_g : 0 < s) (hx : x ≤ 1) (h : x ≤ phi K.p s) :
    x ≤ radius K s := by
  unfold radius
  rcases le_total 1 s with z|z
  · rwa [max_eq_right z]
  rwa [max_eq_left z,phi_one (pos_p K)]

theorem all_estimates (t : Fin K.P) (u : Record) (a : legal K t u)
    (x : ℝ) (b : around K u x) : tracks K.δ (centerAt K u) x := by
  cases u with
  | high k =>
    obtain ⟨z,g,h,e⟩ := b
    exact ⟨z,g,h,e.trans (by unfold allowance; linarith [K.tol])⟩
  | clock l s w =>
    change Live K t l s w at a
    obtain ⟨z,x1,h,e⟩ := b
    obtain ⟨y,f⟩ := radial_error K a.phase_ok.size a.end_ok
    exact ⟨z,in_radius K a.phase_ok.size.1 x1 h,y,
      show radius K s-x ≤ K.δ by linarith [(available K l).2]⟩
  | overflow =>
    obtain ⟨z,x1⟩ := b
    exact ⟨z,x1,(unit_lt_one K).le,show K.r-x ≤ K.δ by linarith [small_unit K,K.rp]⟩

end Marginal
#print axioms Marginal.count_window
#print axioms Marginal.active_of_live
#print axioms Marginal.code_unique
#print axioms Marginal.radial_error
#print axioms Marginal.in_radius
#print axioms Marginal.all_estimates
