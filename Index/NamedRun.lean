module
public import Index.NamedTree
@[expose] public section
namespace Index
variable {Q : Type} {w : BuchiWord Q} {p : SafraAddress}

def GreenAddress (w : BuchiWord Q) :=
  ∃ p, (∃ n, ∀ i ≥ n, alive w i p) ∧ Often (fun i => cleared w i p)

theorem descend_run {f : ℕ → Q} (steps : ∀ i, w.step i (f i) (f (i+1)))
    (marks : Often (fun i => w.mark i (f i) (f (i+1))))
    {n : ℕ} (stay : ∀ i ≥ n, growth w i p (f i))
    (ng : ¬ Often (fun i => cleared w i p)) :
    ∃ j k, n ≤ k ∧ ∀ i ≥ k, growth w i (j::p) (f i) := by
  classical
  obtain ⟨m,no⟩ := no_often ng
  obtain ⟨i,h,a⟩ := marks (max n m)
  obtain ⟨j,_,e⟩ := tree_child (j := i) (stay (i+1) (by omega)) (no i (by omega))
    (Or.inr ⟨rfl,_,stay i (by omega),steps i,a⟩)
  have ex : ∃ b, ∃ k ≥ max n m, growth w k (b::p) (f k) := ⟨j,_,by omega,e⟩
  obtain ⟨k,l,r⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,k,by omega,?_⟩
  intro u hu
  induction u,hu using Nat.le_induction with
  | base => exact r
  | succ u _ ih =>
    obtain ⟨b,v,g⟩ := tree_child (j := Nat.find ex) (stay (u+1) (by omega))
      (no u (by omega)) (Or.inl ⟨tree_age ih,_,ih,steps u⟩)
    have be := le_antisymm v (Nat.find_min' ex (m := b) ⟨_,by omega,g⟩)
    exact be ▸ g

variable [Fintype Q]
open scoped Classical

noncomputable def vertexSet (w : BuchiWord Q) (i : ℕ) (p : SafraAddress) :=
  Finset.univ.filter (growth w i p)

theorem proper_child {i j : ℕ} (h : alive w i p) :
    (vertexSet w i (j::p)).card < (vertexSet w i p).card := by
  apply Finset.card_lt_card
  constructor
  · intro x a
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,tree_parent (Finset.mem_filter.mp a).2⟩
  · obtain ⟨x,g,d⟩ := tree_private h
    intro b
    exact d ⟨j,(Finset.mem_filter.mp (b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩))).2⟩

theorem persistent_address (h : WordRun w) : GreenAddress w := by
  obtain ⟨f,z,step,marks⟩ := h
  have descend : ∀ (k : ℕ) (p : SafraAddress) (n : ℕ), (∀ i ≥ n, growth w i p (f i)) →
      (∀ i ≥ n, (vertexSet w i p).card ≤ k) → GreenAddress w := by
    intro k
    induction k with
    | zero =>
      intro p n r c
      have h : (vertexSet w n p).Nonempty :=
        ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,r n le_rfl⟩⟩
      exact (not_lt_of_ge (c n le_rfl) (Finset.card_pos.mpr h)).elim
    | succ k ih =>
      intro p n r c
      by_cases g : Often (fun i => cleared w i p)
      · exact ⟨p,⟨n,fun i a => ⟨_,r i a⟩⟩,g⟩
      obtain ⟨j,b,l,t⟩ := descend_run step marks r g
      apply ih (j::p) b t
      intro i u
      have d := proper_child (j := j) (w := w) (i := i) (p := p) ⟨_,r i (by omega)⟩
      have := c i (by omega)
      omega
  refine descend (Fintype.card Q) [] 0 ?_ (fun _ _ => Finset.card_le_univ _)
  intro i _
  induction i with
  | zero => exact ⟨rfl,z⟩
  | succ i ih => exact ⟨_,ih (Nat.zero_le _),step i⟩

omit [Fintype Q] in
theorem predecessor_label {y : Q} {i : ℕ} (h : alive w i p) (l : growth w (i+1) p y) :
    treeAdvance w i (growth w i) p y := by
  cases p with
  | nil => exact l
  | cons j p =>
    obtain ⟨x,a⟩ := h
    have := tree_age a
    rcases l.2.2.1 with ⟨_,r⟩|⟨e,_⟩
    · exact r
    · omega

theorem green_address_run (g : GreenAddress w) : WordRun w := by
  obtain ⟨p,⟨n,live⟩,greens⟩ := g
  let L := fun i => growth w i (if i < n then [] else p)
  let E := fun i x y => w.step i x y ∧ (n ≤ i →
    (cleared w i p ∨ carried w (i+1) p y) → carried w i p x ∨ w.mark i x y)
  have ne : ∀ i, ∃ x, L i x := by
    have root : ∀ i ≤ n, alive w i [] := by
      intro i a
      induction a using Nat.decreasingInduction with
      | self =>
        obtain ⟨x,l⟩ := live n le_rfl
        exact ⟨x,tree_root l⟩
      | of_succ j _ ih =>
        obtain ⟨y,⟨x,r,_⟩⟩ := ih
        exact ⟨x,r⟩
    intro i
    unfold L
    split
    · exact root i (by omega)
    · exact live i (by omega)
  have prev : ∀ i y, L (i+1) y → ∃ x, L i x ∧ E i x y := by
    intro i y a
    by_cases k : i < n
    · obtain ⟨x,r,s⟩ := tree_root a
      exact ⟨x,by simpa [L,k] using r,s,fun d => (Nat.not_le.mpr k d).elim⟩
    have b : growth w (i+1) p y := by simp only [L,ite_eq_right (by omega : ¬ i+1 < n)] at a; exact a
    simp only [L,ite_eq_right k]
    by_cases c : cleared w i p ∨ carried w (i+1) p y
    · have r : ∃ j, rawChild w i (growth w i) p j y := by
        rcases c with h|⟨j,h⟩
        · exact h _ b
        · exact ⟨j,h.2.2.1⟩
      obtain ⟨j,⟨_,x,t,s⟩|⟨_,x,t,s,m⟩⟩ := r
      · exact ⟨x,tree_parent t,s,fun _ _ => Or.inl ⟨j,t⟩⟩
      · exact ⟨x,t,s,fun _ _ => Or.inr m⟩
    obtain ⟨x,t,s⟩ := predecessor_label (live i (by omega)) b
    exact ⟨x,t,s,fun _ a => (c a).elim⟩
  obtain ⟨f,r,s⟩ := finite_layers L E ne prev
  refine ⟨f,(tree_root (r 0)).2,fun i => (s i).1,?_⟩
  by_contra bad
  obtain ⟨j,no⟩ := no_often bad
  obtain ⟨k,l,c⟩ := greens (max j n)
  have off : ∀ i ≥ k+1, ¬ carried w i p (f i) := by
    intro i a
    induction i,a using Nat.le_induction with
    | base => exact green_clears c
    | succ i _ ih =>
      exact fun v => ((s i).2 (by omega) (Or.inr v)).elim ih (no i (by omega))
  obtain ⟨i,a,v⟩ := greens (k+1)
  exact ((s i).2 (by omega) (Or.inl v)).elim (off i a) (no i (by omega))

end Index
