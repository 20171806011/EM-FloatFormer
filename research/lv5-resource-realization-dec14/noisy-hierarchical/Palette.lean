import Std

namespace Noisy
set_option maxHeartbeats 4000000

def segment (s len : Nat) := (List.range len).map (fun x => s+x)
def paint (k : Nat) (x : Nat) := x%k
def present (xs : List Nat) (c : Nat → Nat) (k : Nat) : List Nat :=
  (List.range k).filter (fun j => xs.any (fun x => c x == j))

theorem in_segment (s n x : Nat) : x ∈ segment s n ↔ s ≤ x ∧ x < s+n := by
  simp only [segment,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨a,b,rfl⟩; omega
  · rintro ⟨a,b⟩; exact ⟨x-s,by omega,by omega⟩

theorem in_present (xs : List Nat) (c : Nat → Nat) (k j : Nat) :
    j ∈ present xs c k ↔ j < k ∧ ∃ x, x ∈ xs ∧ c x = j := by
  simp [present,List.mem_filter,List.any_eq_true]

theorem count_upper (xs : List Nat) (c : Nat → Nat) (k : Nat) :
    (present xs c k).length ≤ min k xs.length := by
  have a := List.length_filter_le (fun j => xs.any (fun x => c x == j)) (List.range k)
  rw [List.length_range] at a
  have h : (present xs c k).Nodup :=
    List.Pairwise.sublist List.filter_sublist List.nodup_range
  have l : present xs c k ⊆ xs.map c := by
    intro j m
    obtain ⟨_,x,hx,z⟩ := (in_present xs c k j).mp m
    exact List.mem_map.mpr ⟨x,hx,z⟩
  have b := h.length_le_of_subset l
  rw [List.length_map] at b
  unfold present at *
  omega

theorem map_injective_nodup {A B : Type} (f : A → B) (xs : List A) (h : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,hxs⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_, ih hxs (fun a ha b hb eq => inj a (by simp [ha]) b (by simp [hb]) eq)⟩
    intro hm
    obtain ⟨y,hy,hf⟩ := List.mem_map.mp hm
    have e := inj y (by simp [hy]) x (by simp) hf
    exact hn (e ▸ hy)

theorem mod_offset_injective (s k a b : Nat) (hk : 0 < k) (ha : a < k) (hb : b < k)
    (h : (s+a)%k=(s+b)%k) : a=b := by
  have h0 := Nat.mod_lt s hk
  rw [←Nat.mod_add_mod s k a,←Nat.mod_add_mod s k b] at h
  by_cases xa : s%k+a < k <;> by_cases xb : s%k+b < k
  · rw [Nat.mod_eq_of_lt xa,Nat.mod_eq_of_lt xb] at h; omega
  · rw [Nat.mod_eq_of_lt xa,Nat.mod_eq_sub_mod (show k ≤ s%k+b by omega),
        Nat.mod_eq_of_lt (show s%k+b-k<k by omega)] at h
    omega
  · rw [Nat.mod_eq_sub_mod (show k ≤ s%k+a by omega),
        Nat.mod_eq_of_lt (show s%k+a-k<k by omega),Nat.mod_eq_of_lt xb] at h
    omega
  · rw [Nat.mod_eq_sub_mod (show k ≤ s%k+a by omega),
        Nat.mod_eq_of_lt (show s%k+a-k<k by omega),
        Nat.mod_eq_sub_mod (show k ≤ s%k+b by omega),
        Nat.mod_eq_of_lt (show s%k+b-k<k by omega)] at h
    omega

theorem cyclic_all (s n k : Nat) (hk : 0 < k) :
    (present (segment s n) (paint k) k).length = min k n := by
  have up := count_upper (segment s n) (paint k) k
  have len : (segment s n).length = n := by simp [segment]
  rw [len] at up
  let f := fun a => (s+a)%k
  let L := (List.range (min k n)).map f
  have nd : L.Nodup := by
    apply map_injective_nodup _ _ List.nodup_range
    intro a ma b mb eq
    rw [List.mem_range] at ma mb
    exact mod_offset_injective s k a b hk (by omega) (by omega) eq
  have sub : L ⊆ present (segment s n) (paint k) k := by
    intro j hj
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hj
    rw [List.mem_range] at ma
    apply (in_present _ _ _ _).mpr
    exact ⟨Nat.mod_lt _ hk,s+a,(in_segment _ _ _).mpr (by omega),rfl⟩
  have lb := nd.length_le_of_subset sub
  have ll : L.length = min k n := by simp [L]
  rw [ll] at lb
  omega

def layer (xs : List Nat) (w : Nat → Nat) (t : Nat) :=
  xs.filter (fun x => t < w x)

def peak (xs : List Nat) (w c : Nat → Nat) (j : Nat) : Nat :=
  match xs with
  | [] => 0
  | x::xs => if c x = j then max (w x) (peak xs w c j) else peak xs w c j

def rowScore (xs : List Nat) (w c : Nat → Nat) (k : Nat) :=
  ((List.range k).map (peak xs w c)).sum

theorem peak_exceeds (xs : List Nat) (w c : Nat → Nat) (j t : Nat) :
    t < peak xs w c j ↔ ∃ x, x ∈ xs ∧ t < w x ∧ c x = j := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih =>
    rw [peak]
    by_cases h : c x = j
    · have mm : t < max (w x) (peak xs w c j) ↔ t < w x ∨ t < peak xs w c j := by omega
      simp only [h,ite_true,mm,ih,List.mem_cons]
      constructor
      · rintro (a|⟨y,b,d,g⟩)
        · exact ⟨x,Or.inl rfl,a,h⟩
        · exact ⟨y,Or.inr b,d,g⟩
      · rintro ⟨y,(eq|mem),a,b⟩
        · subst y; exact Or.inl a
        · exact Or.inr ⟨y,mem,a,b⟩
    · simp only [h,ite_false,ih,List.mem_cons]
      constructor
      · rintro ⟨y,m,a,b⟩
        exact ⟨y,Or.inr m,a,b⟩
      · rintro ⟨y,(eq|mem),a,b⟩
        · subst y; contradiction
        · exact ⟨y,mem,a,b⟩

theorem peak_cap (xs : List Nat) (w c : Nat → Nat) (j N : Nat) (h : ∀ x ∈ xs, w x ≤ N) :
    peak xs w c j ≤ N := by
  apply Classical.byContradiction; intro n
  obtain ⟨x,hx,k,_⟩ := (peak_exceeds xs w c j N).mp (by omega)
  exact (Nat.not_lt_of_ge (h x hx)) k

def tally {A : Type} (p : A → Bool) (l : List A) :=
  (l.map (fun a => if p a then 1 else 0)).sum

theorem tally_length {A : Type} (p : A → Bool) (l : List A) :
    tally p l = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold tally at ih
    cases h : p x <;> simp [tally,h] <;> omega

theorem tally_literal (N z : Nat) (hz : z ≤ N) :
    tally (fun t => t < z) (List.range N) = z := by
  induction N generalizing z with
  | zero => have h : z=0 := by omega
            simp [h,tally]
  | succ N ih =>
    rw [List.range_succ]
    simp only [tally,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
    by_cases h : z ≤ N
    · have a := ih z h
      unfold tally at a
      simpa [show ¬ N < z by omega] using a
    · have e : z=N+1 := by omega
      subst z
      have q : (List.range N).map (fun t => if decide (t<N+1) then 1 else 0) =
          (List.range N).map (fun t => if decide (t<N) then 1 else 0) := by
        apply List.map_congr_left
        intro t ht
        rw [List.mem_range] at ht
        simp [ht,show t<N+1 by omega]
      rw [q]
      have a := ih N (by omega)
      unfold tally at a
      simpa using a

theorem map_sum_add {A : Type} (l : List A) (f g : A → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem sum_swap {A B : Type} (u : List A) (v : List B) (f : A → B → Nat) :
    (u.map (fun x => (v.map (f x)).sum)).sum =
    (v.map (fun y => (u.map (fun x => f x y)).sum)).sum := by
  induction u with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction v with
    | nil => rfl
    | cons x v ih =>
      simp only [List.map_cons,List.sum_cons,Nat.zero_add]
      exact ih
  | cons a u ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (map_sum_add v _ _).symm

theorem layer_score (xs : List Nat) (w c : Nat → Nat) (k N : Nat) (cap : ∀ x ∈ xs, w x ≤ N) :
    rowScore xs w c k =
    ((List.range N).map (fun t => (present (layer xs w t) c k).length)).sum := by
  unfold rowScore
  have g : (List.range k).map (peak xs w c) =
      (List.range k).map (fun j => tally (fun t => t < peak xs w c j) (List.range N)) := by
    apply List.map_congr_left
    intro j _
    exact (tally_literal N _ (peak_cap xs w c j N cap)).symm
  rw [g]
  unfold tally
  rw [sum_swap]
  congr 1
  apply List.map_congr_left
  intro t _
  unfold present
  rw [←tally_length]
  unfold tally
  congr 1
  apply List.map_congr_left
  intro j _
  have q : ((layer xs w t).any (fun x => c x == j) = true) ↔ t < peak xs w c j := by
    rw [List.any_eq_true,peak_exceeds]
    simp only [layer,List.mem_filter,decide_eq_true_eq,beq_iff_eq]
    constructor
    · rintro ⟨x,⟨u,v⟩,b⟩; exact ⟨x,u,v,b⟩
    · rintro ⟨x,u,v,b⟩; exact ⟨x,⟨u,v⟩,b⟩
  by_cases h : t < peak xs w c j
  · simp [h,q.mpr h]
  · have n : ¬(layer xs w t).any (fun x => c x == j) = true := fun a => h (q.mp a)
    simp [h,n]

def envelope (xs : List Nat) (w : Nat → Nat) (k N : Nat) :=
  ((List.range N).map (fun t => min k (layer xs w t).length)).sum

theorem upper_row (xs : List Nat) (w c : Nat → Nat) (k N : Nat) (cap : ∀ x ∈ xs, w x ≤ N) :
    rowScore xs w c k ≤ envelope xs w k N := by
  rw [layer_score xs w c k N cap]
  unfold envelope
  induction (List.range N) with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (count_upper _ _ _) ih

theorem cyclic_exact (xs : List Nat) (w : Nat → Nat) (k N : Nat) (hk : 0<k)
    (cap : ∀ x ∈ xs, w x ≤ N)
    (shape : ∀ t<N, ∃ s n, layer xs w t = segment s n) :
    rowScore xs w (paint k) k = envelope xs w k N := by
  rw [layer_score xs w (paint k) k N cap]
  unfold envelope
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨s,n,h⟩ := shape t (List.mem_range.mp ht)
  rw [h,cyclic_all s n k hk]
  simp [segment]

end Noisy
