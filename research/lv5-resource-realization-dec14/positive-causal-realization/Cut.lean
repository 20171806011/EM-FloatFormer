import Atlas
/- One optional pulse. Normalizing each tail group can only remove
   terminal edge names, and makes its old-label charge explicit. -/
namespace CausalAtlas
set_option maxHeartbeats 1800000

variable {V E : Type}

structure Graph (V E : Type) where
  src : E → V
  dst : E → V

def cross (G : Graph V E) (P : V → Bool) (e : E) : Bool :=
  !(P (G.src e)) && P (G.dst e)

def visible (G : Graph V E) (P : V → Bool) (e : E) : Bool :=
  P (G.src e) || !(P (G.dst e))

theorem complement_edges (G : Graph V E) (P : V → Bool) (e : E) :
    visible G P e= !(cross G P e) := by
  unfold visible cross
  cases P (G.src e) <;> cases P (G.dst e) <;> decide

theorem visible_count (G : Graph V E) (P : V → Bool) (es : List E) :
    es.countP (visible G P) + es.countP (cross G P) = es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    cases he : cross G P e
    · have h := complement_edges G P e
      simp [he] at h
      simp [he,h]
      omega
    · have h := complement_edges G P e
      simp [he] at h
      simp [he,h]
      omega

theorem normalize_out (G : Graph V E) (P : V → Bool) (select : E → Bool)
    (hp : ∀ e, select e=true → P (G.dst e)=true) (e : E)
    (hv : visible G P e=true) :
    (P (G.src e) || !(select e))=true := by
  simp only [visible,Bool.or_eq_true,Bool.not_eq_true'] at hv ⊢
  rcases hv with a|b
  · exact Or.inl a
  · exact Or.inr (by
      cases he : select e
      · rfl
      · have hh := hp e he
        rw [hh] at b
        contradiction)

variable {L : Type}

def pulseTail (enc : V → Bool → L) (act : L → Bool) (v : V) :=
  act (enc v false) || act (enc v true)

def repsAt (enc : V → Bool → L) (act : L → Bool) (v : V) : List L :=
  if act (enc v false) then [enc v false]
  else if act (enc v true) then [enc v true]
  else [enc v false,enc v true]

def reps (enc : V → Bool → L) (act : L → Bool) : List V → List L
  | [] => []
  | v::vs => repsAt enc act v ++ reps enc act vs

theorem rep_image (enc : V → Bool → L) (act : L → Bool) (v : V) (l : L)
    (h : l∈repsAt enc act v) : ∃ b, enc v b=l := by
  unfold repsAt at h
  split at h
  · exact ⟨false,by simpa [eq_comm] using h⟩
  · split at h
    · exact ⟨true,by simpa [eq_comm] using h⟩
    · simp at h
      rcases h with e|e
      · exact ⟨false,e.symm⟩
      · exact ⟨true,e.symm⟩

theorem all_reps (enc : V → Bool → L) (act : L → Bool) (vs : List V) (l : L)
    (h : l∈reps enc act vs) : ∃ v ∈ vs, ∃ b, enc v b=l := by
  induction vs with
  | nil => simp [reps] at h
  | cons v vs ih =>
    rw [reps,List.mem_append] at h
    rcases h with e|e
    · exact ⟨v,by simp,rep_image enc act v l e⟩
    · obtain ⟨u,hu,hb⟩ := ih e
      exact ⟨u,by simp [hu],hb⟩

theorem reps_count (enc : V → Bool → L) (act : L → Bool) (vs : List V) :
    (reps enc act vs).length + vs.countP (pulseTail enc act) = 2*vs.length := by
  induction vs with
  | nil => simp [reps]
  | cons x xs ih =>
    by_cases a : act (enc x false) <;> by_cases b : act (enc x true) <;>
      simp [reps,repsAt,pulseTail,a,b] at * <;> omega

theorem reps_injective (enc : V → Bool → L) (act : L → Bool) (vs : List V)
    (hv : vs.Nodup)
    (tail_unique : ∀ v u a b, enc v a=enc u b → v=u)
    (skip_unique : ∀ v, act (enc v false)=false → act (enc v true)=false →
                         enc v false ≠ enc v true) :
    (reps enc act vs).Nodup := by
  induction vs with
  | nil => simp [reps]
  | cons v vs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hv
    have hv' : (repsAt enc act v).Nodup := by
      unfold repsAt
      by_cases a : act (enc v false) <;> by_cases b : act (enc v true) <;> simp [a,b]
      exact skip_unique _ (by cases he : act (enc v false) <;> simp_all)
                          (by cases he : act (enc v true) <;> simp_all)
    have hd : ∀ a ∈ repsAt enc act v, ∀ b ∈ reps enc act vs, a≠b := by
      intro l hp k hq hEq
      subst k
      obtain ⟨a,ha⟩ := rep_image enc act v l hp
      obtain ⟨u,hu,b,hb⟩ := all_reps enc act vs l hq
      have eq := tail_unique v u a b (ha.trans hb.symm)
      exact hn (eq.symm ▸ hu)
    rw [reps,List.nodup_append]
    exact ⟨hv',ih ht,hd⟩

theorem old_label_lower (enc : V → Bool → L) (act : L → Bool) (vs : List V)
    (labels : List L) (hv : vs.Nodup) (hl : ∀ l, l∈labels)
    (tail_unique : ∀ v u a b, enc v a=enc u b → v=u)
    (skip_unique : ∀ v, act (enc v false)=false → act (enc v true)=false →
                         enc v false ≠ enc v true) :
    2*vs.length≤labels.length + vs.countP (pulseTail enc act) := by
  have ha := reps_count enc act vs
  have hn := reps_injective enc act vs hv tail_unique skip_unique
  have hb := List.Nodup.length_le_of_subset hn (fun _ _ => hl _)
  omega

end CausalAtlas
