import TwoIntegerCommands

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section PackedUpper

variable {J H I M K L : Type} [Fintype J] [Fintype H]
variable {x y q t r E δ : ℝ} {k n l : ℕ} {a : Facing J} {s : I → Bool}
variable {u v : Fin (n-1) → ℝ}

theorem uniform_deploy [Fintype M] [Fintype K] {c d : ℕ} (hn : 2≤n)
    (a : Facing J) (s : I → Bool) (hc : trueDepth n c) (hd : tuneDepth n d)
    (hm : initialNames n (k+1+c)≤Fintype.card M) (hk : n+1≤Fintype.card K) :
    packedPrice hn a s M K d k := by
  let l := 2*k+d
  have hl : 2*(n+1)≤Fintype.card (K × Bool) := by
    rw [Fintype.card_prod,Fintype.card_bool]
    omega
  have hh (w : SensorPack n l) :=
    firm_near a (by omega : 2≤Fintype.card K) (by omega : 4≤Fintype.card (K × Bool))
      ((lit_fit (pack_unit n l w)).mp
        (uniform_setting hn hc a s (pack_unit n l w) hm hk hl)) l
  choose Q hQ using hh
  exact ⟨Q,fun u hu w => (hQ _ _ _ (lit_near hn a s hu l) w).trans (tune_paid hd k)⟩

def packedNames (hn : 2≤n) (a : Facing J) (s : I → Bool) (K : Type) (d k : ℕ) :=
  sInf {m : ℕ | packedPrice hn a s (Fin m) K d k}

theorem packed_attained [Fintype K] {c d : ℕ} (hn : 2≤n)
    (a : Facing J) (s : I → Bool) (hc : trueDepth n c) (hd : tuneDepth n d)
    (hk : n+1≤Fintype.card K) (k : ℕ) :
    packedPrice hn a s (Fin (packedNames hn a s K d k)) K d k ∧
      packedNames hn a s K d k≤ initialNames n (k+1+c) := by
  have hh := uniform_deploy hn a s hc hd (Fintype.card_fin (initialNames n (k+1+c))).ge hk
  let S := {m : ℕ | packedPrice hn a s (Fin m) K d k}
  exact ⟨Nat.sInf_mem (s:=S) ⟨_,hh⟩,Nat.sInf_le (s:=S) hh⟩

theorem pack_required {hn : 2≤n} {d : ℕ} [Fintype M] [Fintype K]
    (hs : Function.Surjective s) (hk : Fintype.card K=n+1)
    (h : packedPrice hn a s M K d k) :
    streamSlope n*k<Fintype.card M+streamLoss n k := by
  obtain ⟨u,he⟩ := one_hard_setting hn
  exact fixed_bound he hs hk ((lit_fit he.1).mpr (finite_fits (pack_to_any h he.1)))

theorem packed_limit [Fintype K] {d : ℕ} (hn : 2≤n) (a : Facing J)
    (hs : Function.Surjective s) (hd : tuneDepth n d) (hk : Fintype.card K=n+1) :
    Tendsto (perUnit (packedNames hn a s K d) id) atTop (𝓝 (streamSlope n:ℝ)) := by
  obtain ⟨c,hc⟩ := depth_exists hn
  have hh := packed_attained hn a s hc hd hk.ge
  rw [tendsto_order]
  constructor
  · intro r hr
    refine stream_from_below hr (fun k => ?_)
    have he := pack_required hs hk (hh k).1
    rwa [Fintype.card_fin] at he
  intro r hr
  refine rate_from_above (q:=streamSlope n) (J:=initialNames n (1+c)) terminal_grows
    (by decide : 0<1) (by simpa using hr) (fun k => ?_)
  rw [one_mul,mul_one]
  apply (hh k).2.trans
  change initialNames n (k+1+c)≤streamSlope n*k+initialNames n (1+c)
  unfold initialNames
  exact le_of_eq (by ring)

end PackedUpper

end Feedback

#print axioms Feedback.uniform_deploy
#print axioms Feedback.packed_attained
#print axioms Feedback.pack_required
#print axioms Feedback.packed_limit
