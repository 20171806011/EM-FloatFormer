import TreeAudit

/-!
An imperfect-sharing law reuses the noise on its second acquisition with
probability λ, and otherwise redraws. The alternative is fully fresh.
This module proves exact reduction to a useful-quadrant polytope and
the full-budget strict value-of-calibration thresholds.
-/
namespace SharedNoise
set_option maxHeartbeats 3000000

def FreshBounds (l : Law) (m : Timing) (P : Point) :=
  P.fresh l ≤ l.g*l.e ∧ P.fresh l ≤ l.g*P.c ∧
    (m = .batch → P.fresh l ≤ l.g*l.e*P.c)

theorem fresh_idle (l : Law) (m : Timing) : FreshBounds l m (idle l) := by
  have he : l.e ≤ 1 := by have := l.a0; unfold Law.e; grind
  have hg := gpos l
  have hge := Rat.mul_pos hg (epos l)
  have hc : (idle l).c = -1 := rfl
  have hf : (idle l).fresh l = -l.g := raw_fresh _ _ _ _
  have := Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt hg)
  unfold FreshBounds; rw [hc,hf]; grind

theorem fresh_data (l : Law) (m : Timing) (u v : Rat) (h : Allowed m u v) :
    FreshBounds l m (data l m u v) := by
  obtain ⟨⟨hu0,hu⟩,⟨hv0,_⟩,_⟩ := h
  have he : l.e ≤ 1 := by have := l.a0; unfold Law.e; grind
  have hg := gpos l
  have hge := Rat.mul_pos hg (epos l)
  have h1 := Rat.mul_le_mul_of_nonneg_left hu (Rat.le_of_lt hge)
  have h2 := Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos hg (dpos l))) hv0
  have h3 := Rat.mul_nonneg (Rat.le_of_lt hge) hv0
  have h4 := Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos hg l.a0)) hv0
  have h5 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right he hu0) (Rat.le_of_lt hg)
  have h6 := Rat.mul_nonneg (Rat.le_of_lt hg) hv0
  have hc : (data l m u v).c = dataCost l m u v := rfl
  unfold FreshBounds; rw [hc,data_gain_F]; unfold dataCost
  split <;> grind

theorem fresh_pilot (l : Law) (m : Timing) (z w v r : Rat)
    (hz : UnitI z) (hw : UnitI w) (hv : UnitI v) (hr : 0 ≤ r) :
    FreshBounds l m (pilot l m z w v r) := by
  have he := Rat.le_of_lt (epos l)
  have hb := Rat.le_of_lt (bpos l)
  have hd := Rat.le_of_lt (dpos l)
  have hg := Rat.le_of_lt (gpos l)
  have hge := Rat.mul_nonneg hg he
  have hz1 := Rat.mul_le_mul_of_nonneg_left hz.2 he
  have hw1 := Rat.mul_le_mul_of_nonneg_left hw.2 hb
  have hv1 := Rat.mul_le_mul_of_nonneg_left hv.2 hd
  have hz0 := Rat.mul_nonneg he hz.1
  have hw0 := Rat.mul_nonneg hb hw.1
  have hv0 := Rat.mul_nonneg hd hv.1
  have hsum := law_sum l
  have h0 : 0 ≤ second l z w v := by unfold second; grind
  have h1 : second l z w v ≤ 1 := by unfold second; grind
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 hg
  have h3 := Rat.mul_nonneg hg (Rat.mul_nonneg hd hr)
  have hf : (pilot l m z w v r).fresh l ≤ 0 := by
    unfold pilot; rw [raw_fresh]; unfold pilotF; grind
  have hc : 0 ≤ (pilot l m z w v r).c := by
    unfold pilot raw; dsimp; split <;> grind
  have h4 := Rat.mul_nonneg hg hc
  have h5 := Rat.mul_nonneg hge hc
  unfold FreshBounds; grind

theorem fresh_mix (l : Law) (m : Timing) (t : Rat) (P Q : Point) (ht : UnitI t)
    (hP : FreshBounds l m P) (hQ : FreshBounds l m Q) :
    FreshBounds l m (blend t P Q) := by
  have ha := ht.1
  have hb : 0 ≤ 1-t := by have := ht.2; grind
  obtain ⟨hp1,hp2,hp3⟩ := hP
  obtain ⟨hq1,hq2,hq3⟩ := hQ
  have hc : (blend t P Q).c = t*P.c+(1-t)*Q.c := rfl
  unfold FreshBounds; rw [hc,blend_fresh]
  refine ⟨?_,?_,?_⟩
  · have h1 := Rat.mul_le_mul_of_nonneg_left hp1 ha
    have h2 := Rat.mul_le_mul_of_nonneg_left hq1 hb
    grind
  · have h1 := Rat.mul_le_mul_of_nonneg_left hp2 ha
    have h2 := Rat.mul_le_mul_of_nonneg_left hq2 hb
    grind
  · intro hm
    have h1 := Rat.mul_le_mul_of_nonneg_left (hp3 hm) ha
    have h2 := Rat.mul_le_mul_of_nonneg_left (hq3 hm) hb
    grind

theorem fresh_reduced {l : Law} {m : Timing} {P : Point} (h : Reduced l m P) :
    FreshBounds l m P := by
  induction h with
  | none => exact fresh_idle l m
  | d u v h => exact fresh_data l m u v h
  | r z w v r hz hw hv hr => exact fresh_pilot l m z w v r hz hw hv hr.1
  | mix t ht P Q _ _ ih1 ih2 => exact fresh_mix l m t P Q ht ih1 ih2

theorem fresh_transfer {l : Law} {m : Timing} {P : Point} {s f c : Rat}
    (hr : Reduced l m P) (hm : Meets l P s f c) : FreshBounds l m (raw l s f c) := by
  obtain ⟨h1,h2,h3⟩ := fresh_reduced hr
  have hc : (raw l s f c).c = c := rfl
  have hg := Rat.le_of_lt (gpos l)
  have h4 := Rat.mul_le_mul_of_nonneg_left hm.2.2 hg
  have h5 := Rat.mul_le_mul_of_nonneg_left hm.2.2 (Rat.mul_nonneg hg (Rat.le_of_lt (epos l)))
  have hf := hm.2.1
  unfold FreshBounds; rw [hc,raw_fresh]; grind

theorem fresh_realized {l : Law} {m : Timing} {P : Point} (h : Realized l m P) :
    FreshBounds l m P := by
  induction h with
  | none => exact fresh_idle l m
  | act c tr ht =>
    cases c
    · exact fresh_transfer (d_bound l m tr ht).1 (d_bound l m tr ht).2
    · obtain ⟨_,h1,h2⟩ := r_bound l m tr ht
      exact fresh_transfer h1 h2
  | mix t ht P Q _ _ ih1 ih2 => exact fresh_mix l m t P Q ht ih1 ih2

def mixedGain (k s f : Rat) := k*s+(1-k)*f
def Robust (l : Law) (P : Point) (k t ρ : Rat) :=
  t ≤ P.fresh l ∧ t ≤ mixedGain k (P.shared l) (P.fresh l) ∧ P.c ≤ ρ

def Possible (l : Law) (m : Timing) (k t ρ : Rat) :=
  ∃ P, Program l m P ∧ ∀ b, Robust l (P b) k t ρ

theorem robust_pair {l : Law} {P : Bool → Point} {k t ρ : Rat}
    (h : ∀ b, Robust l (P b) k t ρ) : Robust l (pair P) k t ρ := by
  obtain ⟨h1,h2,h3⟩ := h false
  obtain ⟨h4,h5,h6⟩ := h true
  unfold Robust pair
  rw [blend_shared,blend_fresh]
  unfold mixedGain at *
  refine ⟨by grind,by grind,?_⟩
  unfold blend; dsimp; grind

theorem zero_shared {l : Law} {m : Timing} {P : Point} {ρ : Rat} (hf : FreshBounds l m P)
    (hc : P.c ≤ ρ) : Support l m (raw l 0 (P.fresh l) ρ) := by
  obtain ⟨h1,h2,h3⟩ := hf
  have hg := gpos l
  have ha := l.a0
  have he := epos l
  have heq := inv_cancel (P.fresh l) _ hg
  have h4 : P.fresh l/l.g ≤ l.e := by
    apply Rat.le_of_mul_le_mul_left _ hg; rw [heq]; exact h1
  have h5 : P.fresh l/l.g ≤ P.c := by
    apply Rat.le_of_mul_le_mul_left _ hg; rw [heq]; exact h2
  have h6 := Rat.mul_le_mul_of_nonneg_left h4 (Rat.le_of_lt ha)
  have hz : (0:Rat) / l.p = 0 := by rw [Rat.div_def]; grind
  unfold Support raw; dsimp; rw [hz]
  refine ⟨by grind, by grind, by grind, fun _ => by grind, ?_⟩
  intro hm
  have h7 : P.fresh l/l.g ≤ l.e * P.c := by
    apply Rat.le_of_mul_le_mul_left _ hg; rw [heq]
    have := h3 hm; grind
  have h8 := Rat.mul_le_mul_of_nonneg_left h7 (Rat.le_of_lt ha)
  have h9 := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt (Rat.mul_pos he ha))
  grind

theorem own_coords (l : Law) (P : Point) :
    raw l (P.shared l) (P.fresh l) P.c = P :=
  unique_point l _ _ (raw_shared _ _ _ _) (raw_fresh _ _ _ _) rfl

theorem afford_more {l : Law} {m : Timing} {P : Point} {ρ : Rat}
    (hr : Support l m P) (hc : P.c ≤ ρ) :
    Support l m (raw l (P.shared l) (P.fresh l) ρ) := by
  have h := own_coords l P
  have hx := congrArg Point.x h
  have hy := congrArg Point.y h
  have hx' : (raw l (P.shared l) (P.fresh l) ρ).x = P.x := hx
  have hy' : (raw l (P.shared l) (P.fresh l) ρ).y = P.y := hy
  have hc' : (raw l (P.shared l) (P.fresh l) ρ).c = ρ := rfl
  have h1 := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt (Rat.mul_pos (epos l) l.a0))
  unfold Support; rw [hx',hy',hc']
  obtain ⟨hu,hv,hw,hr,hb⟩ := hr
  exact ⟨hu,hv,Rat.le_trans hw hc,hr,fun hm => Rat.le_trans (hb hm) h1⟩

theorem imperfect_region (l : Law) (m : Timing) (k t ρ : Rat) (hk : UnitI k) (ht : 0 ≤ t) :
    Possible l m k t ρ ↔
      ∃ s f, 0 ≤ s ∧ t ≤ f ∧ t ≤ mixedGain k s f ∧ Support l m (raw l s f ρ) := by
  constructor
  · rintro ⟨P,hp,hm⟩
    obtain ⟨hf,hs,hc⟩ := robust_pair hm
    have hr := program_pair hp
    by_cases hn : 0 ≤ (pair P).shared l
    · exact ⟨_,_,hn,hf,hs,afford_more (realized_support hr) hc⟩
    · have h1 := Rat.mul_le_mul_of_nonneg_left (show (pair P).shared l ≤ 0 by grind) hk.1
      exact ⟨0,_,Rat.le_refl,hf,by unfold mixedGain at *; grind,zero_shared (fresh_realized hr) hc⟩
  · rintro ⟨s,f,hs,hf,hm,hr⟩
    have h := implement l m s f ρ hs (Rat.le_trans ht hf) hr
    refine ⟨_,h.1,?_⟩
    intro b
    change Robust l (policy l m s f ρ) k t ρ
    unfold Robust; rw [policy_shared,policy_fresh]
    exact ⟨hf,hm,(h.2 b).2.2⟩

theorem blind_robust {l : Law} {m : Timing} {k t ρ : Rat} {P : Bool → Point}
    (hk : UnitI k) (hp : NoPilot l m P) (hm : ∀ b, Robust l (P b) k t ρ) :
    t ≤ (1-k) * (l.g*l.e) := by
  obtain ⟨ht1,h1,ht2⟩ := robust_pair hm
  have h2 := Rat.mul_le_mul_of_nonneg_left (no_pilot_bound hp) hk.1
  have hr : Program l m P := by
    clear hm h1 h2 ht1 ht2
    induction hp with
    | skip q => exact Program.skip _
    | tree tr h _ => exact Program.tree .D _ h
    | mix t ht Q R _ _ ihQ ihR => exact Program.mix t ht Q R ihQ ihR
  have h3 := Rat.mul_le_mul_of_nonneg_left (fresh_realized (program_pair hr)).1
    (show 0 ≤ 1-k by have := hk.2; grind)
  unfold mixedGain at h1; grind

def base (l : Law) := l.g*l.e
def tax (l : Law) (m : Timing) :=
  if m = .feedback then 2*l.g else l.g * (2 + l.e / l.d)
def switch (l : Law) (m : Timing) := tax l m / (1+tax l m)
def peak (l : Law) (m : Timing) := min l.d (base l/(1+tax l m))

theorem tax_pos (l : Law) (m : Timing) : 0 < tax l m := by
  have hg := gpos l
  have he := div_pos (epos l) (dpos l)
  unfold tax; split
  · grind
  · exact Rat.mul_pos hg (by grind)

theorem tax_charge (l : Law) :
    (l.e/l.d) * l.p * l.a = l.e := by
  have h := inv_cancel l.e _ (dpos l)
  have h2 : l.p*l.a = l.d := by unfold Law.d; grind
  rw [Rat.mul_assoc,h2,Rat.mul_comm]; exact h

theorem useful_ceiling (l : Law) (m : Timing) (s f : Rat)
    (h : Support l m (raw l s f 1)) : s ≤ l.d ∧ f ≤ base l - tax l m * s := by
  obtain ⟨hx,hy,_,hw,_⟩ := h
  have hs := inv_cancel s _ l.p0
  have hf := inv_cancel f _ (gpos l)
  have hu := Rat.mul_le_mul_of_nonneg_left hy (Rat.le_of_lt l.p0)
  unfold raw at hx hu hw; dsimp at hx hu hw
  constructor
  · unfold Law.d; grind
  · unfold tax base; split
    · have hv := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt (gpos l))
      grind
    · rename_i hm
      have hv := Rat.mul_le_mul_of_nonneg_left (hw hm) (Rat.le_of_lt (gpos l))
      have hz : l.a * ((l.e/l.d) * s) = l.e * (s/l.p) := by
        calc
          _ = ((l.e/l.d) * l.p * l.a) * (s/l.p) := by rw [←hs] <;> grind
          _ = _ := by rw [tax_charge]
      apply Rat.le_of_mul_le_mul_left _ l.a0
      have hh := congrArg (fun x => l.g*x) hz
      have ht := congrArg (fun x => l.a*x) hf
      grind

theorem peak_info (l : Law) (m : Timing) :
    0 ≤ peak l m ∧ peak l m ≤ l.d ∧
      peak l m ≤ base l - tax l m * peak l m ∧
      (peak l m = l.d ∨ peak l m = base l - tax l m * peak l m) := by
  have hd := dpos l
  have hp : 0 < 1 + tax l m := by have := tax_pos l m; grind
  have hb : 0 < base l := Rat.mul_pos (gpos l) (epos l)
  have h1 := div_pos hb hp
  have h2 := inv_cancel (base l) _ hp
  unfold peak; rw [Rat.min_def]; split
  · rename_i hc
    have hh := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt hp)
    grind
  · grind

theorem edge_feasible (l : Law) (m : Timing) (s : Rat)
    (hs : 0 ≤ s) (hd : s ≤ l.d) :
    Support l m (raw l s (base l - tax l m * s) 1) := by
  have he := epos l
  have ha := l.a0
  have hy : s/l.p ≤ l.a := by
    apply Rat.le_of_mul_le_mul_left _ l.p0; rw [inv_cancel _ _ l.p0]
    unfold Law.d at hd; grind
  have hsum : l.e+l.a=1 := by unfold Law.e; grind
  have hf := inv_cancel (base l - tax l m * s) _ (gpos l)
  have hc : (raw l s (base l - tax l m * s) 1).c = 1 := rfl
  unfold Support; rw [hc]; unfold raw; dsimp
  by_cases hm : m = .feedback
  · have hx : (base l - tax l m * s) / l.g + 2*s = l.e := by
      apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ (gpos l) <;>
        rw [Rat.mul_add,hf] <;> unfold base tax <;> rw [ite_eq_left hm] <;> grind
    rw [hx]; grind
  · have hx : (base l - tax l m * s)/l.g + 2*s = l.e - l.e/l.d * s := by
      apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ (gpos l) <;>
        rw [Rat.mul_add,hf] <;> unfold base tax <;> rw [ite_eq_right hm] <;> grind
    have hx' := Rat.mul_nonneg (Rat.le_of_lt (div_pos he (dpos l))) hs
    have hz : l.a * ((l.e/l.d) * s) = l.e * (s/l.p) := by
      calc
        _ = ((l.e/l.d) * l.p * l.a) * (s/l.p) := by
          have := inv_cancel s _ l.p0
          grind
        _ = _ := by rw [tax_charge]
    rw [hx]; grind

def edgeValue (l : Law) (m : Timing) (k s : Rat) :=
  mixedGain k s (base l - tax l m * s)
def bestS (l : Law) (m : Timing) (k : Rat) :=
  if k ≤ switch l m then 0 else peak l m
def value (l : Law) (m : Timing) (k : Rat) :=
  edgeValue l m k (bestS l m k)

theorem switch_test (l : Law) (m : Timing) (k : Rat) :
    k ≤ switch l m ↔ k - (1-k)*tax l m ≤ 0 := by
  have hp : 0 < 1+tax l m := by have := tax_pos l m; grind
  have h := inv_cancel (tax l m) _ hp
  unfold switch
  constructor
  · intro ht
    have h1 := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_of_lt hp)
    grind
  · intro ht
    apply Rat.le_of_mul_le_mul_left _ hp
    rw [h]; grind

theorem full_achieves (l : Law) (m : Timing) (k t : Rat) (hk : UnitI k) (ht : 0 ≤ t)
    (hu : t ≤ value l m k) : Possible l m k t 1 := by
  obtain ⟨h1,h2,h3,_⟩ := peak_info l m
  have hp : 0 < base l := Rat.mul_pos (gpos l) (epos l)
  have ha : 0 ≤ bestS l m k ∧ bestS l m k ≤ l.d ∧
      bestS l m k ≤ base l - tax l m * bestS l m k := by
    unfold bestS; split <;> grind
  have hb := Rat.mul_le_mul_of_nonneg_left ha.2.2 hk.1
  apply (imperfect_region l m k t 1 hk ht).mpr
  refine ⟨_,_,ha.1,?_,hu,edge_feasible l m (bestS l m k) ha.1 ha.2.1⟩
  unfold value edgeValue mixedGain at hu; grind

theorem full_bound (l : Law) (m : Timing) (k t : Rat) (hk : UnitI k) (ht : 0 ≤ t)
    (hu : Possible l m k t 1) : t ≤ value l m k := by
  obtain ⟨s,f,hs,hf,hk',hr⟩ := (imperfect_region l m k t 1 hk ht).mp hu
  obtain ⟨hd,hb⟩ := useful_ceiling l m s f hr
  have h0 : 0 ≤ 1-k := by have := hk.2; grind
  have hv := Rat.mul_le_mul_of_nonneg_left hb h0
  unfold mixedGain at hk'
  unfold value edgeValue bestS mixedGain
  split
  · rename_i hsw
    have h1 := (switch_test l m k).mp hsw
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 hs
    grind
  · rename_i hsw
    rw [switch_test] at hsw
    have h1 : 0 ≤ k - (1-k)*tax l m := by grind
    by_cases hle : s ≤ peak l m
    · have h2 := Rat.mul_le_mul_of_nonneg_left hle h1
      grind
    · have h2 : peak l m ≤ s := by grind
      have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt (tax_pos l m))
      have h4 : peak l m = base l - tax l m * peak l m := by
        have := (peak_info l m).2.2.2; grind
      have h5 : k*peak l m = k*(base l - tax l m * peak l m) := congrArg (fun x => k*x) h4
      grind

theorem imperfect_minimax (l : Law) (m : Timing) (k t : Rat) (hk : UnitI k) (ht : 0 ≤ t) :
    Possible l m k t 1 ↔ t ≤ value l m k :=
  ⟨full_bound l m k t hk ht, full_achieves l m k t hk ht⟩

theorem no_pilot_attains (l : Law) (m : Timing) (k : Rat) (hk : UnitI k) :
    ∃ P, NoPilot l m P ∧ ∀ b, Robust l (P b) k ((1-k)*base l) 1 := by
  have ok : FlagOK m true false := Or.inr (Or.inr rfl)
  refine ⟨_, NoPilot.tree (simple m true false) (simple_legal m _ _ ok) ?_, ?_⟩
  · intro b; cases m <;> cases b <;> rfl
  · intro b
    rw [simple_result l m _ _ ok]
    unfold Robust; rw [data_gain_S,data_gain_F]
    have h1 := Rat.mul_nonneg hk.1 (Rat.le_of_lt (Rat.mul_pos (gpos l) (epos l)))
    have h2 : l.e ≤ 1 := by have := l.a0; unfold Law.e; grind
    simp [mixedGain,valB,base,data,dataCost]
    split <;> grind

theorem pilot_helps_iff (l : Law) (m : Timing) (k : Rat) :
    (1-k)*base l < value l m k ↔ switch l m < k := by
  have hd := dpos l
  have hb : 0 < base l := Rat.mul_pos (gpos l) (epos l)
  have hp : 0 < 1 + tax l m := by have := tax_pos l m; grind
  have h1 := div_pos hb hp
  have h2 : 0 < peak l m := by unfold peak; rw [Rat.min_def]; split <;> grind
  unfold value bestS edgeValue mixedGain
  split
  · grind
  · rename_i hn
    have hn' := hn
    rw [switch_test] at hn'
    have h3 := Rat.mul_pos (show 0 < k - (1-k)*tax l m by grind) h2
    grind

theorem switch_gap (l : Law) :
    switch l .feedback < switch l .reserve ∧ switch l .reserve = switch l .batch := by
  have ht : tax l .feedback < tax l .reserve := by
    have h := Rat.mul_pos (gpos l) (div_pos (epos l) (dpos l))
    simp [tax]; grind
  have hq : 0 < 1 + tax l .reserve := by have := tax_pos l .reserve; grind
  constructor
  · have h2 : (1+tax l .reserve)*switch l .reserve = tax l .reserve :=
      inv_cancel _ _ hq
    have h3 : 0 < 1 - switch l .reserve := by
      apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt hq)
      grind
    have h4 := Rat.mul_lt_mul_of_pos_left ht h3
    have h5 : ¬switch l .reserve ≤ switch l .feedback := by
      rw [switch_test]
      grind
    grind
  · rfl

theorem switch_example :
    switch exampleLaw .feedback = 9/25 ∧ switch exampleLaw .reserve = 21/37 ∧
    value exampleLaw .feedback (1/2) = 9/200 ∧ value exampleLaw .reserve (1/2) = 9/256 ∧
    value exampleLaw .batch (1/2) = 9/256 := by decide +kernel

end SharedNoise
