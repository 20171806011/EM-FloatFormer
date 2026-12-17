import Energy
namespace AutonomousHorizon
set_option maxHeartbeats 3000000

def risk {n M : Nat} (f g : Fin M → Word n → Rat) (mass : Rat) :=
  (1-score f g*mass⁻¹)/2

theorem more_than_half {n M : Nat} (hn : 0 < n) (hM : 0 < M) (f g : Fin M → Word n → Rat)
    (h : ∀ s x, 0 ≤ f s x ∧ f s x ≤ 1)
    (hnorm : ∀ x, total (List.finRange M) (fun s => f s x) = 1)
    (hg : ∀ s u, -(7:Rat)/8 ≤ g s u ∧ g s u ≤ 7/8)
    (hgoal : score f g ≥ (5/8)*((freqs n).length:Rat)) :
    2*M > 2^n := by
  have hL := frequencies_card n
  have hN : 1 < 2^n := by
    cases n with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ]
      have := Nat.pow_pos (n:=k) (by decide : 0 < 2)
      omega
  have hpos : 0 < ((freqs n).length:Rat) := Rat.natCast_pos.mpr (by omega)
  have hc := Rat.mul_inv_cancel (M:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr hM))
  have hb := width_bound f g h hnorm (7/8) (by grind)
    (by intro s u; have ht := hg s u; grind) ((M:Rat)⁻¹) (by grind)
  apply Classical.byContradiction
  intro hbad
  have ht : 2*M ≤ (freqs n).length+1 := by omega
  have ht' : ((2*M:Nat):Rat) ≤ (((freqs n).length+1:Nat):Rat) := Rat.natCast_le_natCast.mpr ht
  rw [Rat.natCast_mul,Rat.natCast_add] at ht'
  have hu : (M:Rat)-1 ≤ ((freqs n).length:Rat)/2 := by grind
  have hg' := Rat.mul_le_mul_of_nonneg_right hu
    (Rat.mul_nonneg (Rat.le_of_lt hpos) (sq_nonneg (7/8)))
  have hsc : sq ((5/8)*((freqs n).length:Rat)) ≤ sq (score f g) := by
    have ha := Rat.mul_nonneg (by grind : 0 ≤ score f g-(5/8)*((freqs n).length:Rat))
      (by grind : 0 ≤ score f g+(5/8)*((freqs n).length:Rat))
    unfold sq
    grind
  have hls := Rat.mul_pos hpos hpos
  unfold sq at hb hg' hsc
  grind

theorem risk_implies_score {n M : Nat} (f g : Fin M → Word n → Rat)
    (hL : 0 < (freqs n).length)
    (h : risk f g ((freqs n).length:Rat) ≤ 3/16) :
    (5/8)*((freqs n).length:Rat) ≤ score f g := by
  have hn : 0 < ((freqs n).length:Rat) := Rat.natCast_pos.mpr hL
  have hc := Rat.mul_inv_cancel ((freqs n).length:Rat) (Rat.ne_of_gt hn)
  unfold risk at h
  have hh : (5:Rat)/8 ≤ score f g * ((freqs n).length:Rat)⁻¹ := by grind
  have hq := Rat.mul_le_mul_of_nonneg_right hh (Rat.le_of_lt hn)
  grind

def mixture {S : Type} [DecidableEq S] (ρ u : Rat) (y : S) (x : S) :=
  ρ*(if x=y then 1 else 0)+(1-ρ)*u

def advance {S : Type} (γ u : Rat) (prev : S → S) (f : S → Rat) (x : S) :=
  (1-γ)*f (prev x)+γ*u

theorem blend_step {S : Type} [DecidableEq S] (γ u ρ : Rat) (prev next : S → S)
    (h : ∀ x y, prev x = y ↔ x = next y) (x y : S) :
    advance γ u prev (mixture ρ u y) x = mixture ((1-γ)*ρ) u (next y) x := by
  unfold mixture advance
  by_cases hx : prev x = y
  · have hy := (h x y).mp hx
    simp only [hy,ite_true]; grind
  · have hy : x ≠ next y := fun he => hx ((h x y).mpr he)
    simp only [hx,hy,ite_false]; grind

def walk {S : Type} (f : S → S) : Nat → S → S
  | 0, x => x
  | k+1, x => f (walk f k x)

theorem all_blends {S : Type} [DecidableEq S] (γ u ρ : Rat) (prev next : S → S)
    (h : ∀ x y, prev x = y ↔ x = next y) (y : S) (t : Nat) :
    walk (advance γ u prev) t (mixture ρ u y) =
      mixture ((1-γ)^t*ρ) u (walk next t y) := by
  induction t with
  | zero => simp [walk]
  | succ t ih =>
    rw [walk,ih]
    funext x
    rw [blend_step _ _ _ _ _ h, walk,Rat.pow_succ]
    grind

theorem retention_rule (ρ g : Rat) (hρ : 0 < ρ) :
    (1-ρ*g)/2 = (1-ρ)/2 ↔ g=1 := by
  have hi := Rat.mul_inv_cancel ρ (Rat.ne_of_gt hρ)
  grind

def gf8step (x : Fin 8) : Fin 8 :=
  ⟨((2*x.val % 8) ^^^ (if x.val < 4 then 0 else 3)) % 8, Nat.mod_lt _ (by decide)⟩

def gf8row (x : Fin 8) (t : Fin 7) := ((walk gf8step t.val x).val % 2 == 1)

theorem gf8_cycle : ∀ x : Fin 8, walk gf8step 7 x = x := by decide +kernel

theorem gf8_rows : ∀ x y : Fin 8, (∀ t : Fin 7, gf8row x t = gf8row y t) → x=y := by
  decide +kernel

theorem gf8_freqs : ∀ x y : Fin 7, (∀ s : Fin 8, gf8row s x = gf8row s y) → x=y := by
  decide +kernel

theorem fin_inj_bound {m M : Nat} (c : Fin m → Fin M) (h : Function.Injective c) :
    m ≤ M := by
  have hs : (List.finRange m).map c ⊆ List.finRange M := fun y _ => List.mem_finRange y
  have hN := unique_map (List.finRange m) c (List.nodup_finRange m) (fun _ _ _ _ hh => h hh)
  simpa only [List.length_map,List.length_finRange] using hN.length_le_of_subset hs

theorem gf8_exact_floor {M : Nat} (code : Fin 8 → Fin M)
    (decode : Fin 7 → Fin M → Bool) (h : ∀ x t, decode t (code x) = gf8row x t) :
    8 ≤ M := by
  apply fin_inj_bound code
  intro x y hxy
  apply gf8_rows
  intro t
  rw [←h, ←h, hxy]

end AutonomousHorizon
