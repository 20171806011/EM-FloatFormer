import Chain
/-!
 Counting the old mask certificate without listing 2^64 masks.
 The independent coordinate prior is Pr[1]=1/16.
-/
namespace LateMask
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def ones : {n : Nat} → Word n → Nat
  | _, .nil => 0
  | _, .cons b x => ones x + (if b then 1 else 0)

def bump : Nat → List Nat → List Nat
  | a, [] => [a]
  | a, b::l => (a+b) :: bump b l

def pascal : Nat → List Nat
  | 0 => [1]
  | n+1 => bump 0 (pascal n)

def value : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | b::l, f => b * f 0 + value l (fun j => f (j+1))

theorem value_bump (l : List Nat) (a : Nat) (f : Nat → Nat) :
    value (bump a l) f = a * f 0 + value l f + value l (fun j => f (j+1)) := by
  induction l generalizing a f with
  | nil => simp [value,bump]
  | cons b l ih => rw [bump, value, ih]; simp only [value,Nat.add_mul]; omega

def totNat {X : Type} : List X → (X → Nat) → Nat
  | [], _ => 0
  | x::xs, f => f x + totNat xs f

theorem totNat_append {X : Type} (l r : List X) (f : X → Nat) :
    totNat (l++r) f = totNat l f + totNat r f := by
  induction l with
  | nil => simp [totNat]
  | cons x l ih => simp only [List.cons_append,totNat,ih,Nat.add_assoc]

theorem totNat_map {X Y : Type} (l : List X) (u : X → Y) (f : Y → Nat) :
    totNat (l.map u) f = totNat l (fun x => f (u x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,totNat,ih]

theorem shell_total (n : Nat) (f : Nat → Nat) :
    totNat (words n) (fun x => f (ones x)) = value (pascal n) f := by
  induction n generalizing f with
  | zero => simp [words, ones, totNat, value, pascal]
  | succ n ih =>
    rw [words,totNat_append,totNat_map,totNat_map,pascal,value_bump]
    simp only [ones, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
    rw [ih, ih (fun j => f (j+1))]

theorem totNat_scaled {X : Type} (l : List X) (u : X → Nat) (t : Rat) :
    total l (fun x => (u x : Rat)*t) = (totNat l u : Rat)*t := by
  induction l with
  | nil => simp [total,totNat]
  | cons x l ih =>
    rw [total, totNat, ih, Rat.natCast_add]; grind

theorem sel_card {X : Type} (l : List X) (f : X → Bool) :
    totNat l (fun x => if f x then 1 else 0) = (l.filter f).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [totNat, ih]
    cases h : f x <;> simp [List.filter,h,Nat.add_comm]

theorem sel_dual {X : Type} (l : List X) (u : X → Nat) (f : X → Bool) (t : Nat) :
    totNat l (fun x => if f x then u x else 0) ≤
      totNat l (fun x => u x - t) + (l.filter f).length * t := by
  induction l with
  | nil => simp [totNat]
  | cons x l ih =>
    rw [totNat, totNat]
    cases h : f x <;> simp only [Bool.false_eq_true, ite_true, ite_false,
      List.filter_cons, h, List.length_cons, Nat.succ_mul] <;> omega

def num {n : Nat} (x : Word n) := 15^(n-ones x)
def den (n : Nat) := 16^n

theorem den_pos (n : Nat) : 0 < (den n : Rat) :=
  Rat.natCast_pos.mpr (Nat.pow_pos (by decide))

def source (n : Nat) (h : value (pascal n) (fun k => 15^(n-k)) = den n) : Source n where
  mass x := (num x : Rat)*(den n : Rat)⁻¹
  pos x := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (den_pos n)))
  norm := by
    have hs : totNat (words n) num = den n := (shell_total n (fun k => 15^(n-k))).trans h
    rw [totNat_scaled, hs]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (den_pos n))

theorem selected_mass {n : Nat} (h : value (pascal n) (fun k => 15^(n-k)) = den n)
    (keep : Word n → Bool) :
    total (words n) (fun x => flag (keep x)*(source n h).mass x) =
      (totNat (words n) (fun x => if keep x then num x else 0) : Rat)*(den n : Rat)⁻¹ := by
  rw [← totNat_scaled]
  apply congrArg (total (words n))
  funext x
  cases keep x <;> simp [source,flag]

theorem source_cap {n M : Nat} (h : value (pascal n) (fun k => 15^(n-k)) = den n)
    (t a b : Nat) (hb : 0 < b)
    (hu : (value (pascal n) (fun k => 15^(n-k)-t) + M*t)*b ≤ a*den n) :
    Cap (source n h) M ((a:Rat)/(b:Rat)) := by
  intro k hk
  rw [selected_mass]
  have hd := sel_dual (words n) num k t
  have ht := Nat.mul_le_mul_right t hk
  have he : totNat (words n) (fun x => num x-t) =
      value (pascal n) (fun j => 15^(n-j)-t) := shell_total n (fun j => 15^(n-j)-t)
  rw [he] at hd
  have hc : (totNat (words n) (fun x => if k x then num x else 0))*b ≤ a*den n :=
    Nat.le_trans (Nat.mul_le_mul_right b (Nat.le_trans hd (Nat.add_le_add_left ht _))) hu
  have hv := Rat.natCast_le_natCast.mpr hc
  rw [Rat.natCast_mul, Rat.natCast_mul] at hv
  have hb0 := Rat.natCast_pos.mpr hb
  have hd0 := den_pos n
  have hbi := Rat.mul_inv_cancel _ (Rat.ne_of_gt hb0)
  have hdi := Rat.mul_inv_cancel _ (Rat.ne_of_gt hd0)
  have hp := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right hv (Rat.le_of_lt (Rat.inv_pos.mpr hb0)))
    (Rat.le_of_lt (Rat.inv_pos.mpr hd0))
  rw [Rat.div_def]
  grind

theorem normal64 : value (pascal 64) (fun k => 15^(64-k)) = den 64 := by decide +kernel
theorem normal63 : value (pascal 63) (fun k => 15^(63-k)) = den 63 := by decide +kernel

theorem cap40 : Cap (source 64 normal64) (2^40) (1999/2000) := by
  have h := source_cap (M:=2^40) normal64 (15^52) 1999 2000 (by decide)
    (by decide +kernel)
  exact h

def pinKeep (x : Word 63) := decide (ones x ≤ 6)
def book := (words 63).filter pinKeep

theorem pin_count : book.length = 75611761 := by
  unfold book
  rw [← sel_card]
  have he : totNat (words 63) (fun x => if pinKeep x then 1 else 0) =
      value (pascal 63) (fun k => if k ≤ 6 then 1 else 0) := by
    simpa only [pinKeep, decide_eq_true_eq] using shell_total 63 (fun k => if k ≤ 6 then 1 else 0)
  rw [he]
  decide +kernel

theorem pin_mass :
    9/10 ≤ total (words 63) (fun x => flag (pinKeep x)*(source 63 normal63).mass x) := by
  rw [selected_mass]
  have he : totNat (words 63) (fun x => if pinKeep x then num x else 0) =
      value (pascal 63) (fun k => if k ≤ 6 then 15^(63-k) else 0) := by
    simpa only [pinKeep, num, decide_eq_true_eq] using
      shell_total 63 (fun k => if k ≤ 6 then 15^(63-k) else 0)
  rw [he]
  have h : 9 * den 63 ≤ 10 * value (pascal 63) (fun k => if k ≤ 6 then 15^(63-k) else 0) :=
    by decide +kernel
  have hc := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul,Rat.natCast_mul] at hc
  have hi := Rat.mul_inv_cancel _ (Rat.ne_of_gt (den_pos 63))
  have hp := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt (Rat.inv_pos.mpr (den_pos 63)))
  grind

end LateMask
