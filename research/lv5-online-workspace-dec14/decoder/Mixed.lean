import Tail
/-! A mixed lower bound: energy at the middle labels is shared across
    persistent masks. Counting expensive rows converts this to a finite gate. -/
namespace LateMask
set_option maxHeartbeats 3000000

theorem totNat_plus {X : Type} (l : List X) (f g : X → Nat) :
    totNat l (fun x => f x + g x) = totNat l f + totNat l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [totNat,ih]; omega

theorem totNat_mul {X : Type} (l : List X) (c : Nat) (f : X → Nat) :
    totNat l (fun x => c*f x) = c*totNat l f := by
  induction l with
  | nil => simp [totNat]
  | cons x l ih => simp only [totNat,ih,Nat.mul_add]

theorem totNat_const {X : Type} (l : List X) (c : Nat) :
    totNat l (fun _ => c) = l.length*c := by
  induction l with
  | nil => simp [totNat]
  | cons x l ih => rw [totNat,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem totNat_mono {X : Type} (l : List X) (f g : X → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    totNat l f ≤ totNat l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih => exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem totNat_swap {X Y : Type} (l : List X) (k : List Y) (f : X → Y → Nat) :
    totNat l (fun x => totNat k (f x)) = totNat k (fun y => totNat l (fun x => f x y)) := by
  induction l with
  | nil => simp only [totNat,totNat_const,Nat.mul_zero]
  | cons x l ih => simp only [totNat,ih,totNat_plus]

def cheap {a b : Nat} (J : Nat) : List (Marks a b) → Word a → Nat
  | [], _ => 0
  | r::rs, p => (if used r p ≤ J then 1 else 0) + cheap J rs p

def hot {a b : Nat} (J : Nat) (rs : List (Marks a b)) (p : Word a) :=
  decide (2*cheap J rs p < rs.length)

theorem column_price {a b : Nat} (J : Nat) (rs : List (Marks a b)) (p : Word a) :
    rs.length * (J+1) ≤ cheap J rs p * (J+1) + totNat rs (fun r => used r p) := by
  induction rs with
  | nil => simp [cheap,totNat]
  | cons r rs ih =>
    rw [List.length_cons,Nat.succ_mul,cheap,totNat,Nat.add_mul]
    split <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega

theorem hot_price {a b : Nat} (J : Nat) (rs : List (Marks a b)) (p : Word a) :
    (rs.length * (J+1)) * (if hot J rs p then 1 else 0) ≤
      2 * totNat rs (fun r => used r p) := by
  by_cases hh : hot J rs p = true
  · have hc : 2*cheap J rs p < rs.length := of_decide_eq_true hh
    have hp := Nat.mul_le_mul_right (J+1) (Nat.le_of_lt hc)
    rw [Nat.mul_assoc] at hp
    have h := column_price J rs p
    simp only [hh,ite_true,Nat.mul_one]; omega
  · simp [hh]

theorem hot_count {a b M : Nat} (J K : Nat) (κ : Rat) (hκ : 0 < κ)
    (rs : List (Marks a b)) (hl : 0 < rs.length) (hb : Budget κ M rs)
    (hk : 2*(M:Rat) ≤ sq κ * ((K*(J+1) : Nat):Rat)) :
    ((words a).filter (hot J rs)).length ≤ K := by
  have rowBound (r : Marks a b) (hr : r ∈ rs) : 2*charged r ≤ K*(J+1) := by
    have hpay := hb r hr
    have hm : sq κ * ((2*charged r : Nat) : Rat) ≤ sq κ * ((K*(J+1):Nat):Rat) := by
      rw [Rat.natCast_mul 2]
      grind
    exact Rat.natCast_le_natCast.mp (Rat.le_of_mul_le_mul_left hm (Rat.mul_pos hκ hκ))
  have h1 := totNat_mono (words a) _ _ (fun p _ => hot_price J rs p)
  rw [totNat_mul,sel_card,totNat_mul,
      totNat_swap (words a) rs (fun p r => used r p)] at h1
  have h2 := totNat_mono rs _ (fun _ => K*(J+1)) rowBound
  rw [totNat_const,totNat_mul] at h2
  have h3 := Nat.le_trans h1 h2
  apply Nat.le_of_mul_le_mul_left (b:=(K)) (a:=((words a).filter (hot J rs)).length) (c:=(rs.length*(J+1))) _ (Nat.mul_pos hl (Nat.succ_pos J))
  · rw [Nat.mul_assoc rs.length (J+1) K, Nat.mul_comm (J+1) K]
    exact h3

theorem carry_pos {a b : Nat} (d : Source b) (rs : List (Marks a b)) (p : Word a) :
    0 ≤ carry d rs p := by
  induction rs with
  | nil => rw [carry]; grind
  | cons r _ ih => exact Rat.mul_nonneg (mass_unit d (r p)).1 ih

theorem cheap_bound {a b : Nat} (d : Source b) (J : Nat) (u : Rat)
    (h : Cap d J u) (hu : 0 ≤ u) (rs : List (Marks a b)) (p : Word a) :
    carry d rs p ≤ u^cheap J rs p := by
  induction rs with
  | nil => rw [carry,cheap,Rat.pow_zero]; exact Rat.le_refl
  | cons r rs ih =>
    rw [carry,cheap]
    have hs := Rat.mul_le_mul_of_nonneg_left ih (mass_unit d (r p)).1
    split
    · next hj =>
      have h1 : massOf d (r p) ≤ u := h (r p) hj
      have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.pow_nonneg (n:=cheap J rs p) hu)
      rw [Nat.add_comm 1, Rat.pow_succ]
      grind
    · have h1 := (mass_unit d (r p)).2
      have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.pow_nonneg (n:=cheap J rs p) hu)
      rw [Nat.zero_add]
      grind

theorem pow_down (u : Rat) (h0 : 0 ≤ u) (h1 : u ≤ 1) (i j : Nat) (hij : i ≤ j) :
    u^j ≤ u^i := by
  induction hij with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    rw [Rat.pow_succ]
    have hh := Rat.mul_le_mul_of_nonneg_left h1 (Rat.pow_nonneg (n:=k) h0)
    grind

theorem pow_unit (u : Rat) (h0 : 0 ≤ u) (h1 : u ≤ 1) (i : Nat) : u^i ≤ 1 := by
  have := pow_down u h0 h1 0 i (Nat.zero_le _)
  rwa [Rat.pow_zero] at this

def mixed {a b M : Nat} {S : Type} (A : Source a) (d : Source b) (φ : Word a → Bool)
    (v : S → Word a → Rat) (l : List (Block b M S)) (init : Word a → S) :=
  total (words a) (fun p => A.mass p * project φ (future d v l) p (init p))

theorem mixed_bound {a b M : Nat} {S : Type} (A : Source a) (d : Source b)
    (φ : Word a → Bool) (v : S → Word a → Rat) (hv : ∀ s, Bounded (v s) 1)
    (l : List (Block b M S)) (hl : 0 < l.length) (init : Word a → S)
    (J K k : Nat) (κ u t : Rat) (hκ : 0 < κ) (h1 : κ ≤ 1)
    (hK : 2*(M:Rat) ≤ sq κ * ((K*(J+1) : Nat):Rat)) (hk : 2*k ≤ l.length+1)
    (hA : Cap A K t) (hd : Cap d J u) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    mixed A d φ v l init ≤ κ + (1-κ)*(u^k+(1-u^k)*t) := by
  obtain ⟨rs,he,hb,hs⟩ := repeated_support d κ (Rat.le_of_lt hκ) φ v hv l
  have hc : massOf A (hot J rs) ≤ t :=
    hA _ (hot_count J K κ hκ rs (by omega) hb hK)
  have hup := pow_unit u hu hu' k
  have hpp := Rat.mul_nonneg (by grind : 0 ≤ 1-κ) (by grind : 0 ≤ 1-u^k)
  have hw := Rat.mul_le_mul_of_nonneg_left hc hpp
  let g := fun p => project φ (future d v l) p (init p)
  have hpt (p : Word a) :
      -((κ+(1-κ)*u^k)+((1-κ)*(1-u^k))*flag (hot J rs p)) ≤ g p ∧
        g p ≤ (κ+(1-κ)*u^k)+((1-κ)*(1-u^k))*flag (hot J rs p) := by
    cases hh : hot J rs p with
    | false =>
      have hn : ¬(2*cheap J rs p < rs.length) := of_decide_eq_false hh
      have hcut := Rat.le_trans (cheap_bound d J u hd hu rs p)
        (pow_down u hu hu' k _ (by omega))
      have hm := Rat.mul_le_mul_of_nonneg_left hcut (by grind : 0 ≤ 1-κ)
      have hs' := hs p (init p)
      simp only [flag,Bool.false_eq_true,ite_false]
      unfold g; grind
    | true =>
      have hs' := corr_small φ p (future d v l (init p)) 1 (future_unit d v hv l _)
      simp only [flag,ite_true]
      unfold g project; grind
  have he' := (signed_sum A _ _ _ _ hpt).2
  change mixed A d φ v l init ≤ _ at he'
  grind

end LateMask
