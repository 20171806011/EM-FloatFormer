import PairCacheLower
import PairCacheUpper

namespace M6.PairFrontier
open ThresholdLower

/-- A single arbitrary codebook covers all input records and both late questions.
Threshold and terminal output words share a w-bit format, not writable state. -/
def Feasible (D N w s T : Nat) : Prop :=
  ∃ encode : Fin D × Fin D → Fin N,
  ∃ decode : Fin N → Bool → Reader (2^s) (Fin (2^w)) (Fin (2^w)),
    ∀ x question, (read (decode (encode x) question) PairCacheUpper.comparator
      (PairCacheUpper.coordinate x question) T).val = (PairCacheUpper.coordinate x question).val

/-- Embed a finite-word reader in the natural-number reader of the converse. -/
private def widen {H w : Nat} (r : Reader H (Fin (2^w)) (Fin (2^w))) : Reader H Nat Nat :=
  ⟨r.initial, fun j q => (r.threshold j q).val,
   fun j q b => (r.branch j q b).map id Fin.val, fun q => (r.finish q).val⟩

private theorem widen_correct {H w D : Nat} (r : Reader H (Fin (2^w)) (Fin (2^w)))
    (x : Fin D) (T : Nat) :
    read (widen r) PairCacheLower.cmp x.val T = (read r PairCacheUpper.comparator x T).val := by
  have h : ∀ j, run (widen r) PairCacheLower.cmp x.val j =
      (run r PairCacheUpper.comparator x j).map id Fin.val := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [run, ih]
      cases run r PairCacheUpper.comparator x j <;> rfl
  simp only [ThresholdLower.read, h]
  cases run r PairCacheUpper.comparator x T <;> rfl

private def wrap {n : Nat} (hn : 0 < n) (v : Nat) : Fin n :=
  ⟨v % n, Nat.mod_lt _ hn⟩

private theorem wrap_val {n : Nat} (hn : 0 < n) (v : Nat) (hv : v < n) :
    (wrap hn v).val = v := Nat.mod_eq_of_lt hv

private theorem wrap_fin {n : Nat} (hn : 0 < n) (v : Fin n) : wrap hn v.val = v :=
  Fin.ext (wrap_val hn v.val v.isLt)

/-- Arbitrary numbers of source values and messages: both the global word
range and the product of two per-message capacities constrain feasibility. -/
theorem finite_lower (D N w s T : Nat) (hD : 0 < D) (hN : 0 < N)
    (feasible : Feasible D N w s T) :
    D ≤ 2^w ∧ D*D ≤ N * (Capacity.capacity s T * Capacity.capacity s T) := by
  obtain ⟨encode, decode, exact_read⟩ := feasible
  constructor
  · let top : Fin D := ⟨D-1, by omega⟩
    let x := (top, top)
    let r := read (decode (encode x) false) PairCacheUpper.comparator top T
    have value : r.val = D-1 := exact_read x false
    have in_word := r.isLt
    omega
  · let encN := fun p : Nat × Nat => (encode (wrap hD p.1, wrap hD p.2)).val
    let decN := fun z b => widen (decode (wrap hN z) b)
    apply PairCacheLower.pair_lower D N s T encN decN
    · intro a b _ _
      exact (encode (wrap hD a, wrap hD b)).isLt
    · intro a b ha hb
      let p := (wrap hD a, wrap hD b)
      have cors (question : Bool) := (widen_correct (decode (encode p) question)
        (PairCacheUpper.coordinate p question) T).trans (exact_read p question)
      have h0 := cors false
      have h1 := cors true
      change read (widen (decode (encode p) false)) _ (wrap hD a).val T = (wrap hD a).val at h0
      change read (widen (decode (encode p) true)) _ (wrap hD b).val T = (wrap hD b).val at h1
      rw [wrap_val hD a ha] at h0
      rw [wrap_val hD b hb] at h1
      change read (widen (decode (wrap hN (encode p).val) false)) _ a T = a ∧
        read (widen (decode (wrap hN (encode p).val) true)) _ b T = b
      rw [wrap_fin]
      exact ⟨h0,h1⟩

/-- Exact four-budget frontier on every rectangular tiling D=g*k, N=g²;
the converse quantifies over all encoders, not just tilings. -/
theorem exact (g k w s T : Nat) (hg : 0 < g) (hk : 0 < k) :
    Feasible (g*k) (g*g) w s T ↔ g*k ≤ 2^w ∧ k ≤ Capacity.capacity s T := by
  constructor
  · intro works
    obtain ⟨range, packing⟩ := finite_lower _ _ _ _ _ (Nat.mul_pos hg hk) (Nat.mul_pos hg hg) works
    refine ⟨range, Nat.mul_self_le_mul_self_iff.mp ?_⟩
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hg hg)
    calc
      (g*g)*(k*k) = (g*k)*(g*k) := by ac_rfl
      _ ≤ _ := packing
  · rintro ⟨range, fits⟩
    exact ⟨PairCacheUpper.encode hk, PairCacheUpper.decoder g k s T w,
      PairCacheUpper.shared_exact g k s T w hk fits range⟩

/-- For d-bit source coordinates and B=2b persistent bits, the least
latency is exactly that for the d-b bits left to the held comparison port. -/
theorem dyadic (d b w s T : Nat) (hb : b ≤ d) :
    Feasible (2^d) (2^(2*b)) w s T ↔ d ≤ w ∧ Capacity.ticks s (d-b) ≤ T := by
  have powers : 2^b * 2^(d-b) = 2^d := by
    rw [← Nat.pow_add, show b + (d-b) = d by omega]
  have messages : 2^b * 2^b = 2^(2*b) := by
    rw [← Nat.pow_add, show b+b = 2*b by omega]
  have h := exact (2^b) (2^(d-b)) w s T (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  rw [powers, messages, Nat.pow_le_pow_iff_right (by decide : 1 < 2), Capacity.inverse] at h
  exact h

#print axioms finite_lower
#print axioms exact
#print axioms dyadic

end M6.PairFrontier
