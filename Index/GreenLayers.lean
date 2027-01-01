module
public import Index.WordLayers
@[expose] public section
namespace Index

variable {Q : Type} [Fintype Q] {w : ℕ → Slice Q} {u : ℕ → Cohort Q}

def StableGreen (w : ℕ → Slice Q) (u : ℕ → Cohort Q) :=
  ¬ Often (fun i => lostGroup (w i) (u i) = true) ∧
    Often (fun i => greenGroup (w i) (u i) = true)

def childWord (w : ℕ → Slice Q) (u : ℕ → Cohort Q) (b : Bool) :=
  fun i => subLayer (w i) (u (i+1)) b

theorem green_hit (step : ∀ i, u (i+1) = moveGroup (w i) (u i))
    (ok : StableGreen w u) : ThreadHit w := by
  obtain ⟨n,nl⟩ := no_often ok.1
  let m := n+1
  have group : ∀ i ≥ n, (u (i+1)).1 = nextGroup (w i) (u i) := by
    intro i a
    rw [step]
    simp only [moveGroup,ite_eq_right (nl i a)]
  let E := fun (i : ℕ) (x y : Q) =>
    insideLayer (w i) (u i) x y ∧
    ((greenGroup (w i) (u i) = true ∨ (u (i+1)).2 y = true) →
      (u i).2 x = true ∨ (w i).2.2 x y = true)
  have prev : ∀ i ≥ n, ∀ y, (u (i+1)).1 y = true → ∃ x, (u i).1 x = true ∧ E i x y := by
    intro i a y h
    rw [group i a] at h
    by_cases p : greenGroup (w i) (u i) = true ∨ (u (i+1)).2 y = true
    · have e : nextCredit (w i) (u i) y = true := by
        by_cases g : greenGroup (w i) (u i) = true
        · simp only [greenGroup,Bool.and_eq_true,decide_eq_true_eq] at g
          exact g.2 y h
        · have z := p.resolve_left g
          simpa only [step i,moveGroup,ite_eq_right g] using z
      obtain ⟨x,r,b⟩ := (credit_iff _ _ _).mp e
      exact ⟨x,r.1,r,fun _ => b⟩
    · obtain ⟨x,r⟩ := (group_iff _ _ _).mp h
      exact ⟨x,r.1,r,fun c => (p c).elim⟩
  have ne : ∀ i, ∃ x, (u (m+i)).1 x = true := by
    intro i
    rw [show m+i = (n+i)+1 by unfold m; omega,group _ (by omega)]
    by_contra bad
    exact nl (n+i) (by omega) (decide_eq_true_iff.mpr (fun x e => bad ⟨x,e⟩))
  obtain ⟨g,_,path⟩ := finite_layers (fun i x => (u (m+i)).1 x = true)
    (fun i => E (m+i)) ne (fun i => prev (m+i) (by unfold m; omega))
  let f := fun i => g (i-m)
  have valid : ∀ i ≥ m, E i (f i) (f (i+1)) := by
    intro i h
    have p := path (i-m)
    rw [Nat.add_sub_of_le h] at p
    simpa only [f,show i+1-m = i-m+1 by omega] using p
  refine ⟨f,m,fun i h => (valid i h).1.2,?_⟩
  by_contra no
  obtain ⟨j,avoid⟩ := no_often no
  obtain ⟨k,r,green⟩ := ok.2 (max j m)
  have off : ∀ i ≥ k+1, (u i).2 (f i) ≠ true := by
    intro i h
    induction i,h using Nat.le_induction with
    | base => simp [step k,moveGroup,green]
    | succ i l ih =>
      intro e
      exact (valid i (by omega)).2 (Or.inr e) |>.elim ih (avoid i (by omega))
  obtain ⟨i,l,g'⟩ := ok.2 (k+1)
  exact ((valid i (by omega)).2 (Or.inl g')).elim (off i l) (avoid i (by omega))

theorem lift_child_hit (step : ∀ i, u (i+1) = moveGroup (w i) (u i))
    (b : Bool) (h : ThreadHit (childWord w u b)) : ThreadHit w := by
  obtain ⟨f,n,r,m⟩ := h
  refine ⟨f,n,fun i a => ⟨?_,(r i a).2⟩,m⟩
  apply sublayer_subset (w i) (u i) b
  rw [← step]
  exact (r i a).1

-- A surviving path is caught at the next reset. Once caught it cannot
-- leave. After the last green event, its next mark puts it in the
-- credited child permanently.
theorem split_hit (step : ∀ i, u (i+1) = moveGroup (w i) (u i)) (h : ThreadHit w) :
    ¬ Often (fun i => lostGroup (w i) (u i) = true) ∧
    (StableGreen w u ∨ ∃ b, ThreadHit (childWord w u b)) := by
  obtain ⟨f,n,r,marks⟩ := h
  have keep : ∀ k ≥ n, (u k).1 (f k) = true → ∀ i ≥ k, (u i).1 (f i) = true := by
    intro k l x i t
    induction i,t using Nat.le_induction with
    | base => exact x
    | succ i a ih =>
      rw [step]
      exact keep_group (x := f i) ⟨ih,r i (by omega)⟩
  have finite : ¬ Often (fun i => lostGroup (w i) (u i) = true) := by
    intro bad
    obtain ⟨k,a,l⟩ := bad n
    have enter : (u (k+1)).1 (f (k+1)) = true := by
      rw [step]; simp only [moveGroup,ite_eq_left l]; exact (r k a).1
    obtain ⟨i,y,z⟩ := bad (k+1)
    exact not_lost (s := w i) (u := u i) (x := f i) (y := f (i+1))
      ⟨keep _ (by omega) enter i y,r i (by omega)⟩ z
  refine ⟨finite,?_⟩
  by_cases g : Often (fun i => greenGroup (w i) (u i) = true)
  · exact Or.inl ⟨finite,g⟩
  right
  by_cases hit : ∃ k ≥ n, (u k).1 (f k) = true
  · obtain ⟨k,l,x⟩ := hit
    obtain ⟨j,no⟩ := no_often g
    obtain ⟨m,b,mark⟩ := marks (max j k)
    have credit : ∀ i ≥ m, (u (i+1)).2 (f (i+1)) = true := by
      intro i mi
      induction i,mi using Nat.le_induction with
      | base =>
        rw [step]
        exact keep_credit (x := f m) ⟨keep k l x m (by omega),r m (by omega)⟩
          (no m (by omega)) (Or.inr mark)
      | succ i a ih =>
        rw [step (i+1)]
        exact keep_credit (x := f (i+1))
          ⟨keep k l x _ (by omega),r (i+1) (by omega)⟩ (no _ (by omega)) (Or.inl ih)
    exact ⟨true,f,m,fun i a => ⟨credit i a,(r i (by omega)).2⟩,marks⟩
  · refine ⟨false,f,n,fun i a => ⟨?_,(r i a).2⟩,marks⟩
    have no : (u (i+1)).1 (f (i+1)) ≠ true := fun t => hit ⟨_,by omega,t⟩
    simp [childWord,subLayer,(r i a).1,no]

end Index
