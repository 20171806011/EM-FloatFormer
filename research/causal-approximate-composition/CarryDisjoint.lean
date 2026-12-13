import CarrySpectrum

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {c ρ : ℝ} (a : Atomic c ρ)

def probeGain (A : Pair I) (C : Pair K) := fixed A C-fixed (mirror a.pos) C

theorem combined_bound {A : Pair I} {B : Pair J} {C : Pair K}
    (v : Shared A) (w : Shared B) (s : Shared C) {d : ℝ} (n : 0 ≤ d)
    (x : deficit A c+deficit B c ≤ d)
    (y : deficit (flipPair A) c+deficit (flipPair B) c ≤ d)
    (z : deficit A c+deficit B c+deficit (flipPair A) c+
      deficit (flipPair B) c ≤ (1+c)*d) :
    probeGain a A C + probeGain a B C ≤ d := by
  let D := fairTest A B
  have r : ContextBound (fun _ : Unit => D) (mirror a.pos) (d/2) := by
    apply (mirror_margin _ a.pos a.small
      (union_shared v w) (by linarith : 0 ≤ d/2)).mpr
    have ax : deficit D c = (1/2)*deficit A c+(1/2)*deficit B c :=
      union_tail (flipPair A) (flipPair B) _ _
    have ay : deficit (flipPair D) c =
        (1/2)*deficit (flipPair A) c+(1/2)*deficit (flipPair B) c :=
      union_tail A B _ _
    unfold D at ax ay
    rw [ax,ay]
    constructor
    · linarith only [x]
    constructor
    · linarith only [y]
    linarith only [z]
  have h : fixed C D ≤ fixed C (mirror a.pos) + d/2 := by
    simpa only [limit,end_step,fixed] using
      r K Bool C s (fun _ => ()) (fun _ => .stop) (fun _ => trivial)
  unfold D at h
  rw [fixed_swap,fixed_swap C (mirror a.pos),union_fixed] at h
  unfold probeGain
  linarith only [h]

theorem pair_incompatible {A B : Pair Bool} {C : Pair K}
    {x y u v w : ℝ} (l : DiagnosticXY c x y A) (r : DiagnosticXY c u v B)
    (s : Shared C) (k : x+u < w) (m : y+v < w) (n : x+u+y+v < (1+c)*w) :
    probeGain a A C + probeGain a B C < w := by
  let d := max (max (x+u) (y+v)) ((x+u+y+v)/(1+c))
  have p : 0 < 1+c := by linarith [a.pos]
  have l1 : x+u ≤ d := le_trans (le_max_left _ _) (le_max_left _ _)
  have l2 : y+v ≤ d := le_trans (le_max_right _ _) (le_max_left _ _)
  have l3 : x+u+y+v ≤ (1+c)*d := by
    rw [mul_comm,← div_le_iff₀ p]
    exact le_max_right _ _
  have nonneg : 0 ≤ x+u := by
    rw [← l.2.1,← r.2.1]
    exact add_nonneg (deficit_nonneg _ _) (deficit_nonneg _ _)
  have small : d < w := by
    rw [mul_comm] at n
    exact max_lt (max_lt k m) ((div_lt_iff₀ p).mpr n)
  refine lt_of_le_of_lt (combined_bound a l.1 r.1 s (nonneg.trans l1) ?_ ?_ ?_) small
  · rwa [l.2.1,r.2.1]
  · rwa [l.2.2,r.2.2]
  rwa [l.2.1,r.2.1,l.2.2,r.2.2]

end Carry

#print axioms Carry.combined_bound
#print axioms Carry.pair_incompatible
