import Std

/-! After omitting the hidden coordinate j and cancelling its common prime
p_j, the sensor numerator is the sum over visible i of
(i-j) * delta_i * (the product of all remaining visible moduli except p_i).
This file works for lists of any finite length, including the empty list. -/
namespace M3MenuDigits

structure Term where
  modulus : Int
  slope : Int
  digit : Int
deriving DecidableEq

def modProduct : List Term → Int
  | [] => 1
  | a :: t => a.modulus * modProduct t

def projection : List Term → Int
  | [] => 0
  | a :: t => a.slope * a.digit * modProduct t + a.modulus * projection t

/-- Euclid's divisibility characterization is the only primality property used. -/
def primeSplits (p : Int) : Prop := ∀ (a b : Int), p ∣ a*b → p ∣ a ∨ p ∣ b

theorem small_dvd (p d : Int) (hp : 0 < p) (lo : -p < d) (hi : d < p)
    (hd : p ∣ d) : d = 0 := by
  obtain ⟨k,hk⟩ := hd
  by_cases h1 : 1 ≤ k
  · have h := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hp)
    simp at h
    omega
  · by_cases hn : k ≤ -1
    · have h := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt hp)
      simp at h
      omega
    · have h0 : k = 0 := by omega
      simp_all

theorem divisor_of_mem (t : List Term) (a : Term) (h : a ∈ t) :
    a.modulus ∣ modProduct t := by
  induction t with
  | nil => simp at h
  | cons b t ih =>
    rcases List.mem_cons.mp h with he | ht
    · subst b
      exact ⟨_, rfl⟩
    · obtain ⟨k,hk⟩ := ih ht
      refine ⟨b.modulus*k, ?_⟩
      simp only [modProduct, hk]
      grind

theorem product_avoids (t : List Term) (p : Int) (hp : 1 < p)
    (hprime : primeSplits p) (hn : ∀ b ∈ t, ¬ p ∣ b.modulus) :
    ¬ p ∣ modProduct t := by
  induction t with
  | nil =>
    exact fun h => by have := small_dvd p 1 (by omega) (by omega) hp h; omega
  | cons b t ih =>
    intro h
    rcases hprime _ _ h with hb | ht
    · exact hn _ (by simp) hb
    · exact ih (fun u hu => hn u (by simp [hu])) ht

/-- A projection divisible by a selected modulus forces the corresponding
visible signed digit to vanish.  The other digits need no size bound here. -/
theorem isolate (t : List Term) (a : Term) (ha : a ∈ t)
    (hnodup : t.Nodup) (hp : 1 < a.modulus) (hprime : primeSplits a.modulus)
    (hcop : ∀ b ∈ t, b ≠ a → ¬ a.modulus ∣ b.modulus)
    (hslo : -a.modulus < a.slope) (hshi : a.slope < a.modulus) (hs : a.slope ≠ 0)
    (hdlo : -a.modulus < a.digit) (hdhi : a.digit < a.modulus)
    (hz : a.modulus ∣ projection t) : a.digit = 0 := by
  induction t with
  | nil => simp at ha
  | cons b t ih =>
    obtain ⟨hbt,hnt⟩ := List.nodup_cons.mp hnodup
    rcases List.mem_cons.mp ha with hab | hat
    · subst b
      have htail : ¬ a.modulus ∣ modProduct t := product_avoids t a.modulus hp hprime
        (fun u hu => hcop u (by simp [hu]) (fun h => hbt (h ▸ hu)))
      have htotal : a.modulus ∣ a.slope*a.digit*modProduct t :=
        (Int.dvd_add_self_mul).mp hz
      rcases hprime _ _ htotal with hcoeff | hother
      · rcases hprime _ _ hcoeff with hsl | hdi
        · exact False.elim (hs (small_dvd _ _ (by omega) hslo hshi hsl))
        · exact small_dvd _ _ (by omega) hdlo hdhi hdi
      · exact False.elim (htail hother)
    · have hne : b ≠ a := fun h => hbt (h ▸ hat)
      have hhead := hcop b (by simp) hne
      have hprod := divisor_of_mem t a hat
      have hrest : a.modulus ∣ b.modulus * projection t := by
        apply (Int.dvd_add_right ?_).mp hz
        obtain ⟨k,hk⟩ := hprod
        refine ⟨b.slope*b.digit*k, ?_⟩
        rw [hk]
        grind
      rcases hprime _ _ hrest with hbad | ht
      · exact False.elim (hhead hbad)
      · exact ih hat hnt (fun u hu => hcop u (by simp [hu])) ht

/-- A nonzero visible difference gives at least one unit of integer separation
in the reduced numerator, uniformly in the number of query indices. -/
theorem unit_gap (t : List Term) (a : Term) (ha : a ∈ t)
    (hnodup : t.Nodup) (hp : 1 < a.modulus) (hprime : primeSplits a.modulus)
    (hcop : ∀ b ∈ t, b ≠ a → ¬ a.modulus ∣ b.modulus)
    (hslo : -a.modulus < a.slope) (hshi : a.slope < a.modulus) (hs : a.slope ≠ 0)
    (hdlo : -a.modulus < a.digit) (hdhi : a.digit < a.modulus) (hd : a.digit ≠ 0) :
    projection t ≤ -1 ∨ 1 ≤ projection t := by
  have hn : projection t ≠ 0 := by
    intro he
    have hz : a.modulus ∣ projection t := by rw [he]; exact ⟨0, by simp⟩
    exact hd (isolate t a ha hnodup hp hprime hcop hslo hshi hs hdlo hdhi hz)
  omega

#print axioms small_dvd
#print axioms divisor_of_mem
#print axioms product_avoids
#print axioms isolate
#print axioms unit_gap
end M3MenuDigits
