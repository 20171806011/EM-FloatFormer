import Net
/- A residual path is specified by bounded reachability.
   Visited endpoints are tracked so that the next adjustment uses an untouched edge. -/
namespace Interface
set_option maxHeartbeats 2000000
variable {V E : Type}

def step (G : Net V E) (l u f : E → Int) (x y : V) : Prop :=
  ∃ e, (G.src e = x ∧ G.dst e = y ∧ f e < u e) ∨
       (G.dst e = x ∧ G.src e = y ∧ l e < f e)

def path (G : Net V E) (l u f : E → Int) (s : V) : Nat → V → Prop
  | 0, v => s=v
  | n+1, v => path G l u f s n v ∨ ∃ x, path G l u f s n x ∧ step G l u f x v

def reach (G : Net V E) (l u f : E → Int) (s v : V) :=
  ∃ n, path G l u f s n v

theorem path_longer {G : Net V E} {l u f : E → Int} {s v : V}
    {n : Nat} (h : path G l u f s n v) : path G l u f s (n+1) v :=
  Or.inl h

theorem self_path (G : Net V E) (l u f : E → Int) (s : V) :
    reach G l u f s s := ⟨0,rfl⟩

theorem extend {G : Net V E} {l u f : E → Int} {s x y : V}
    (h : reach G l u f s x) (hs : step G l u f x y) : reach G l u f s y := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1,Or.inr ⟨x,hn,hs⟩⟩

variable [DecidableEq V] [DecidableEq E]

theorem path_lift (G : Net V E) (l u f : E → Int) (hf : bounds l u f)
    (s v : V) (n : Nat) (hp : path G l u f s n v) :
    ∃ g : E → Int, bounds l u g ∧
      (∀ y, net G g y = net G f y + basis v y - basis s y) ∧
      (∀ e, g e ≠ f e → path G l u f s n (G.src e) ∧ path G l u f s n (G.dst e)) := by
  induction n generalizing v with
  | zero =>
    have h : s=v := hp
    subst v;exact ⟨f,hf,by intro y;omega,by simp⟩
  | succ n ih =>
    by_cases hv : path G l u f s n v
    · obtain ⟨g,hg,hnet,huse⟩ := ih v hv
      exact ⟨g,hg,hnet,fun e he =>
        ⟨path_longer (huse e he).1,path_longer (huse e he).2⟩⟩
    have hv' := hp
    rw [path] at hp
    obtain ⟨x,hx,e,he⟩ := hp.resolve_left hv
    obtain ⟨g,hg,hnet,huse⟩ := ih x hx
    have hn : g e=f e := by
      apply Classical.byContradiction
      intro hne
      have := huse e hne
      rcases he with ⟨_,hh,_⟩|⟨_,hh,_⟩
      · exact hv (hh ▸ this.2)
      · exact hv (hh ▸ this.1)
    have hel : path G l u f s (n+1) (G.src e) ∧ path G l u f s (n+1) (G.dst e) := by
      rcases he with ⟨hs,hd,_⟩|⟨hd,hs,_⟩
      · rw [hs,hd];exact ⟨path_longer hx,hv'⟩
      · rw [hs,hd];exact ⟨hv',path_longer hx⟩
    have hsg : ∃ c : Int, (l e ≤ g e + c ∧ g e + c ≤ u e) ∧
        ∀ y, c * (basis (G.dst e) y - basis (G.src e) y) = basis v y - basis x y := by
      have hh := hf e
      rcases he with ⟨hs,hd,ha⟩|⟨hd,hs,ha⟩
      · refine ⟨1,by omega,?_⟩;intro y;rw [hs,hd];omega
      · refine ⟨-1,by omega,?_⟩;intro y;rw [hs,hd];omega
    obtain ⟨c,hc,hdelta⟩ := hsg
    refine ⟨fun j => g j + c * basis e j,?_,?_,?_⟩
    · intro j
      by_cases hj : e=j
      · subst j;simpa [basis] using hc
      · simpa [basis,hj] using hg j
    · intro y;rw [net_patch,hnet,hdelta];omega
    · intro j hj
      by_cases ht : e=j
      · exact ht ▸ hel
      · have hne : g j ≠ f j := by simpa [basis,ht] using hj
        exact ⟨path_longer (huse j hne).1,path_longer (huse j hne).2⟩

end Interface
