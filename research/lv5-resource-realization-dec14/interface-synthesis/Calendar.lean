import Layers
/- Storage paths: a calendar is a cycle with a dummy zero-storage cut.
   Per-time read permission, meter and occupancy can all vary. -/
namespace Interface
set_option maxHeartbeats 2000000

inductive Port (I T : Type) where
  | pool (t : T)
  | gate (t : T)
  | ingress (i : I) (t : T)
  | egress (i : I) (t : T)
  deriving DecidableEq

inductive Wire (I T : Type) where
  | idle (t : T)
  | meter (t : T)
  | read (i : I) (t : T)
  | hold (i : I) (t : T)
  | keep (i : I) (t : T)
  | evict (i : I) (t : T)
  deriving DecidableEq

structure Calendar (I T : Type) where
  ids : List I
  once : ids.Nodup
  full : ∀ i, i ∈ ids
  start : T
  next : T → T
  prev : T → T
  pn : ∀ t, prev (next t) = t
  np : ∀ t, next (prev t) = t
  chain : ∀ f : T → Int, (∀ t, f (prev t) = f t) → ∀ t, f start = f t
  ports : List (Port I T)
  wires : List (Wire I T)
  pnd : ports.Nodup
  wnd : wires.Nodup
  pc : ∀ v, v ∈ ports
  wc : ∀ e, e ∈ wires

variable {I T : Type}

def fromPort : Wire I T → Port I T
  | .idle t => .pool t
  | .meter t => .pool t
  | .read _ t => .gate t
  | .hold i t => .ingress i t
  | .keep i t => .egress i t
  | .evict i t => .egress i t

def intoPort (C : Calendar I T) : Wire I T → Port I T
  | .idle t => .pool (C.next t)
  | .meter t => .gate t
  | .read i t => .ingress i t
  | .hold i t => .egress i t
  | .keep i t => .ingress i (C.next t)
  | .evict _ t => .pool (C.next t)

def wiring (C : Calendar I T) : Net (Port I T) (Wire I T) :=
  ⟨C.ports,C.wires,C.pnd,C.wnd,C.pc,C.wc,fromPort,intoPort C⟩

theorem next_prev (C : Calendar I T) (s t : T) : C.next s=t ↔ C.prev t=s := by
  constructor
  · intro h;rw [←h,C.pn]
  · intro h;rw [←h,C.np]

variable [DecidableEq I] [DecidableEq T]

theorem into_mark (C : Calendar I T) (i : I) (t : T) (e : Wire I T) :
    basis (intoPort C e) (.ingress i t) - basis (fromPort e) (.ingress i t) =
      basis (.read i t) e + basis (.keep i (C.prev t)) e - basis (.hold i t) e := by
  cases e <;> simp [basis,fromPort,intoPort,next_prev] <;> grind

theorem out_mark (C : Calendar I T) (i : I) (t : T) (e : Wire I T) :
    basis (intoPort C e) (.egress i t) - basis (fromPort e) (.egress i t) =
      basis (.hold i t) e - (basis (.keep i t) e + basis (.evict i t) e) := by
  cases e <;> simp [basis,fromPort,intoPort] <;> grind

theorem into_balance (C : Calendar I T) (F : Wire I T → Int) (i : I) (t : T) :
    net (wiring C) F (.ingress i t) =
      F (.read i t) + F (.keep i (C.prev t)) - F (.hold i t) := by
  unfold net
  change tally C.wires (fun e => F e * (basis (intoPort C e) (.ingress i t) -
    basis (fromPort e) (.ingress i t))) = _
  rw [←point_mass _ C.wnd F (.read i t) (C.wc _),
      ←point_mass _ C.wnd F (.keep i (C.prev t)) (C.wc _),
      ←point_mass _ C.wnd F (.hold i t) (C.wc _),←tally_add,←tally_sub]
  apply tally_eq;intro e _;rw [into_mark];grind

theorem out_balance (C : Calendar I T) (F : Wire I T → Int) (i : I) (t : T) :
    net (wiring C) F (.egress i t) =
      F (.hold i t) - (F (.keep i t) + F (.evict i t)) := by
  unfold net
  change tally C.wires (fun e => F e * (basis (intoPort C e) (.egress i t) -
    basis (fromPort e) (.egress i t))) = _
  rw [←point_mass _ C.wnd F (.hold i t) (C.wc _),
      ←point_mass _ C.wnd F (.keep i t) (C.wc _),
      ←point_mass _ C.wnd F (.evict i t) (C.wc _),←tally_add,←tally_sub]
  apply tally_eq;intro e _;rw [out_mark];grind

def bundle (C : Calendar I T) (pick : I → Wire I T) (e : Wire I T) :=
  tally C.ids (fun i => basis (pick i) e)

theorem gather (C : Calendar I T) (pick : I → Wire I T) (F : Wire I T → Int) :
    tally C.ids (fun i => F (pick i)) = tally C.wires (fun e => F e * bundle C pick e) := by
  have eq : (fun e => F e * bundle C pick e) =
      fun e => tally C.ids (fun i => F e * basis (pick i) e) := by
    funext e; unfold bundle;rw [tally_mul]
  rw [eq,tally_swap]; apply tally_eq
  intro i _; exact (point_mass _ C.wnd _ _ (C.wc _)).symm

omit [DecidableEq T] in
theorem mark_sum (C : Calendar I T) (i : I) : tally C.ids (fun j => basis j i) = 1 := by
  have hh := point_mass C.ids C.once (fun _ => 1) i (C.full i)
  rw [←hh]
  apply tally_eq; intro j _;simp [basis];grind

theorem gate_mark (C : Calendar I T) (t : T) (e : Wire I T) :
    basis (intoPort C e) (.gate t) - basis (fromPort e) (.gate t) =
      basis (.meter t) e - bundle C (fun i => .read i t) e := by
  cases e with
  | read i s =>
    by_cases h : t=s
    · subst s
      have he : (fun j => basis (Wire.read j t) (Wire.read i t)) =
          (fun j => basis j i) := by funext j; simp [basis]
      unfold bundle;rw [he,mark_sum]
      simp [basis,intoPort,fromPort]
    · unfold bundle; rw [tally_zero _ _ (by intro j _;simp [basis,h])]
      simp [basis,intoPort,fromPort,Ne.symm h]
  | _ =>
    unfold bundle;rw [tally_zero _ _ (by intro j _;simp [basis])]
    simp [basis,intoPort,fromPort] <;> grind

theorem pool_mark (C : Calendar I T) (t : T) (e : Wire I T) :
    basis (intoPort C e) (.pool t) - basis (fromPort e) (.pool t) =
      basis (.idle (C.prev t)) e + bundle C (fun i => .evict i (C.prev t)) e -
      (basis (.idle t) e + basis (.meter t) e) := by
  cases e with
  | evict i s =>
    by_cases h : C.prev t=s
    · subst s
      have he : (fun j => basis (Wire.evict j (C.prev t)) (Wire.evict i (C.prev t))) =
          (fun j => basis j i) := by funext j; simp [basis]
      unfold bundle;rw [he,mark_sum]
      simp [basis,intoPort,fromPort,C.np]
    · unfold bundle;rw [tally_zero _ _ (by intro j _;simp [basis,h])]
      simp [basis,intoPort,fromPort,next_prev,h]
  | _ =>
    unfold bundle;rw [tally_zero _ _ (by intro j _;simp [basis])]
    simp [basis,intoPort,fromPort,next_prev] <;> grind

theorem gate_balance (C : Calendar I T) (F : Wire I T → Int) (t : T) :
    net (wiring C) F (.gate t) =
      F (.meter t) - tally C.ids (fun i => F (.read i t)) := by
  unfold net
  change tally C.wires (fun e => F e * (basis (intoPort C e) (.gate t) -
    basis (fromPort e) (.gate t))) = _
  rw [gather C (fun i => .read i t) F,
      ←point_mass _ C.wnd F (.meter t) (C.wc _),←tally_sub]
  apply tally_eq; intro e _;rw [gate_mark];grind

theorem pool_balance (C : Calendar I T) (F : Wire I T → Int) (t : T) :
    net (wiring C) F (.pool t) =
      F (.idle (C.prev t)) + tally C.ids (fun i => F (.evict i (C.prev t))) -
      (F (.idle t) + F (.meter t)) := by
  unfold net
  change tally C.wires (fun e => F e * (basis (intoPort C e) (.pool t) -
    basis (fromPort e) (.pool t))) = _
  rw [gather C (fun i => .evict i (C.prev t)) F,
      ←point_mass _ C.wnd F (.idle (C.prev t)) (C.wc _),
      ←point_mass _ C.wnd F (.idle t) (C.wc _),
      ←point_mass _ C.wnd F (.meter t) (C.wc _),←tally_add,←tally_add,←tally_sub]
  apply tally_eq; intro e _;rw [pool_mark]; grind

end Interface
