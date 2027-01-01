module
public import Index.WordLayers
public import Mathlib.Logic.Equiv.Fintype
@[expose] public section
namespace Index

-- Child indices are birth steps, in increasing age order (oldest first).
-- Addresses are stored with the newest component at the head.
abbrev SafraAddress := List ℕ
abbrev Labels (Q : Type) := SafraAddress → Q → Prop
structure BuchiWord (Q : Type) where
  start : Q
  step : ℕ → Q → Q → Prop
  mark : ℕ → Q → Q → Prop

variable {Q : Type} (w : BuchiWord Q)

def WordRun := ∃ f : ℕ → Q, f 0 = w.start ∧ (∀ i, w.step i (f i) (f (i+1))) ∧
  Often (fun i => w.mark i (f i) (f (i+1)))

def treeAdvance (i : ℕ) (s : Labels Q) (p : SafraAddress) (y : Q) :=
  ∃ x, s p x ∧ w.step i x y

-- The old children move before a youngest child is appended.
def rawChild (i : ℕ) (s : Labels Q) (p : SafraAddress) (j : ℕ) (y : Q) :=
  (j < i ∧ treeAdvance w i s (j::p) y) ∨
  (j = i ∧ ∃ x, s p x ∧ w.step i x y ∧ w.mark i x y)

def childrenCover (i : ℕ) (s : Labels Q) (p : SafraAddress) (a : Q → Prop) :=
  ∀ y, a y → ∃ j, rawChild w i s p j y

-- Inherited membership in a has already removed all conflicts at
-- ancestors. A state in any raw child survives in its oldest carrier
-- before a possible green clearing, so their union suffices for coverage.
def pruneTree (i : ℕ) (s : Labels Q) : Labels Q
  | [] => treeAdvance w i s []
  | j::p => fun y =>
    pruneTree i s p y ∧ ¬ childrenCover w i s p (pruneTree i s p) ∧
      rawChild w i s p j y ∧ ∀ k < j, ¬ rawChild w i s p k y

def growth : ℕ → Labels Q
  | 0 => fun p x => p = [] ∧ x = w.start
  | i+1 => pruneTree w i (growth i)

def alive (i : ℕ) (p : SafraAddress) := ∃ x, growth w i p x
def cleared (i : ℕ) (p : SafraAddress) := childrenCover w i (growth w i) p (growth w (i+1) p)
def carried (i : ℕ) (p : SafraAddress) (x : Q) := ∃ j, growth w i (j::p) x
def ownState (i : ℕ) (p : SafraAddress) (x : Q) := growth w i p x ∧ ¬ carried w i p x

variable {w} {p q : SafraAddress} {x y : Q} {j k i : ℕ}

theorem tree_parent (h : growth w i (j::p) x) : growth w i p x := by
  cases i
  · exact (List.cons_ne_nil _ _ h.1).elim
  · exact h.1

theorem tree_root (h : growth w i p x) : growth w i [] x := by
  induction p with
  | nil => exact h
  | cons j p ih => exact ih (tree_parent h)

theorem tree_age (h : growth w i (j::p) x) : j < i := by
  cases i with
  | zero => exact (List.cons_ne_nil _ _ h.1).elim
  | succ i =>
    rcases h.2.2.1 with ⟨a,_⟩|⟨a,_⟩ <;> omega

theorem tree_siblings (a : growth w i (j::p) x) (b : growth w i (k::p) x) : j = k := by
  cases i with
  | zero => exact (List.cons_ne_nil _ _ a.1).elim
  | succ i =>
    exact le_antisymm (le_of_not_gt (fun l => a.2.2.2 k l b.2.2.1))
      (le_of_not_gt (fun l => b.2.2.2 j l a.2.2.1))

theorem tree_child (h : growth w (i+1) p y) (n : ¬ cleared w i p)
    (r : rawChild w i (growth w i) p j y) : ∃ k ≤ j, growth w (i+1) (k::p) y := by
  classical
  have e : ∃ k, rawChild w i (growth w i) p k y := ⟨j,r⟩
  exact ⟨Nat.find e,Nat.find_min' e r,h,n,Nat.find_spec e,fun _ l => Nat.find_min e l⟩

theorem green_clears (c : cleared w i p) : ¬ carried w (i+1) p x :=
  fun ⟨_,r⟩ => r.2.1 c

theorem tree_private (a : alive w i p) : ∃ x, ownState w i p x := by
  cases i with
  | zero =>
    obtain ⟨x,h⟩ := a
    exact ⟨x,h,fun ⟨_,r⟩ => List.cons_ne_nil _ _ r.1⟩
  | succ i =>
    by_contra bad
    have c : cleared w i p := by
      intro y r
      by_contra n
      exact bad ⟨y,r,fun ⟨j,l⟩ => n ⟨j,l.2.2.1⟩⟩
    obtain ⟨x,h⟩ := a
    exact bad ⟨x,h,green_clears c⟩

theorem tree_prefix (r : SafraAddress) (h : growth w i (r.reverse ++ p) x) : growth w i p x := by
  induction r using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton r j ih =>
    simp only [List.reverse_append,List.reverse_singleton,List.cons_append] at h
    exact ih (tree_parent h)

theorem private_unique (a : ownState w i p x) (b : ownState w i q x) : p = q := by
  have key : ∀ r s z : SafraAddress, ownState w i (r.reverse ++ z) x →
      ownState w i (s.reverse ++ z) x → r = s := by
    intro r
    induction r with
    | nil =>
      rintro (_|⟨k,s⟩) z e f
      · rfl
      · simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at f
        exact (e.2 ⟨k,tree_prefix s f.1⟩).elim
    | cons j r ih =>
      rintro (_|⟨k,s⟩) z e f
      · simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at e
        exact (f.2 ⟨j,tree_prefix r e.1⟩).elim
      · simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at e f
        have eq := tree_siblings (tree_prefix r e.1) (tree_prefix s f.1)
        subst k
        rw [ih s _ e f]
  have e := key p.reverse q.reverse [] (by simpa using a) (by simpa using b)
  simpa using congrArg List.reverse e

end Index
