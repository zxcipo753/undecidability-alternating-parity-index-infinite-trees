module
public import Index.FrameAlphabet
@[expose] public section
namespace Index
open scoped Classical
set_option maxHeartbeats 1000000
variable {J K : Band} {A Q : Type}

-- R may be reachability or any coarser preorder. Each equivalence
-- class carries a single palette for the transitions internal to it.
structure Components (B : Test J A Q) (n : ℕ) where
  R : Q → Q → Prop
  refl : ∀ q, R q q
  trans : ∀ {p q r}, R p q → R q r → R p r
  colors : Q → List (Color J)
  same : ∀ {p q}, R p q → R q p → colors p = colors q
  sorted : ∀ q, (colors q).Pairwise (· < ·)
  bound : ∀ q, (colors q).length ≤ n
  support : ∀ q a (P S : Atom J Q → Prop),
    (∀ w, R q w.2.1 → (R w.2.1 q → w.2.2 ∈ colors q) → P w → S w) →
      B.delta q a P → B.delta q a S

variable {B : Test J A Q} {n : ℕ}

theorem final_component [Fintype Q] (C : Components B n)
    (p : ℕ → Q) (h : ∀ i, C.R (p i) (p (i+1))) :
    ∃ m, ∀ i ≥ m, C.R (p m) (p i) ∧ C.R (p i) (p m) := by
  have reach (i j : ℕ) (le : i ≤ j) : C.R (p i) (p j) := by
    induction j, le using Nat.le_induction with
    | base => exact C.refl _
    | succ k _ ih => exact C.trans ih (h k)
  obtain ⟨q,r⟩ := often_some (P := fun i y => p i = y) (fun i => ⟨i,le_rfl,_,rfl⟩)
  obtain ⟨m,_,e⟩ := r 0
  refine ⟨m,fun i u => ⟨reach m i u,?_⟩⟩
  obtain ⟨j,v,w⟩ := r i
  rw [e,← w]
  exact reach i j v

theorem component_maps (C : Components B n) (lt : n < K.width) :
    ∃ f : Q → Color J → Color K, (∀ q, Renames (C.colors q) (f q)) ∧
      ∀ p q, C.R p q → C.R q p → f p = f q := by
  let L := {l : List (Color J) // l.Pairwise (· < ·) ∧ l.length ≤ n}
  have fit (l : L) : ∃ g : Color J → Color K, Renames l.val g := by
    have b := l.property.2
    rcases start_parity J l.val K.lo with h|h
    · exact fit_rename _ l.property.1 _ h le_rfl (by omega)
    · exact fit_rename _ l.property.1 _ h (by omega) (by omega)
  choose g u using fit
  exact ⟨fun q => g ⟨C.colors q,C.sorted q,C.bound q⟩,fun q => u ⟨C.colors q,C.sorted q,C.bound q⟩,
    fun _ _ a b => congrArg g (Subtype.ext (C.same a b))⟩

def componentTest (B : Test J A Q) (f : Q → Color J → Color K) : Test K A Q where
  delta q a P := B.delta q a (fun w => P (w.1,w.2.1,f q w.2.2))
  mono _ _ _ _ h := B.mono _ _ _ _ (fun _ => h _)

theorem component_win [Fintype Q] (C : Components B n) {f : Q → Color J → Color K}
    (h : ∀ q, Renames (C.colors q) (f q))
    (s : ∀ p q, C.R p q → C.R q p → f p = f q)
    {b : Bool} {t : Tree A} {q : Q} (w : Win (run B t) b ([],q)) :
    Win (run (componentTest B f) t) b ([],q) := by
  obtain ⟨R,r⟩ := w
  let E := fun (x : Pos Q) c (y : Pos Q) => ∃ i : Color J, C.R x.2 y.2 ∧
    (C.R y.2 x.2 → i ∈ C.colors x.2) ∧ c = color K (f x.2 i) ∧ R.edge x (color J i) y
  refine ⟨⟨R.dom,E,?_,?_,?_⟩,r⟩
  · intro x d
    have e := R.play _ d
    cases b
    · intro a
      apply e
      apply C.support _ _ _ _ _ a
      exact fun z p k l u => l ⟨_,p,k,rfl,u⟩
    · exact C.support _ _ _ _ (fun z p k l => ⟨_,p,k,rfl,l⟩) e
  · rintro _ _ _ ⟨_,_,_,_,m⟩
    exact R.stay _ _ _ m
  · intro u c path
    choose k v g eq e using path
    obtain ⟨m,p⟩ := final_component C (fun i => (u i).2) v
    have a (i : ℕ) := p (m+i) (by omega)
    have mem (i) : k (m+i) ∈ C.colors (u m).2 := by
      rw [C.same (a i).1 (a i).2]
      exact g _ (C.trans (p (m+i+1) (by omega)).2 (a i).1)
    have same : (fun i => c (m+i)) = fun i => color K (f (u m).2 (k (m+i))) := by
      funext i
      rw [eq,s _ _ (a i).2 (a i).1]
    apply (good_tail m).mp
    rw [same]
    exact image_good (h _) _ mem ((good_tail m).mpr (R.parity _ _ e))

theorem component_compression [Fintype Q] (C : Components B n) (lt : n < K.width) :
    ∃ D : Test K A Q, (∀ q t, Accept D q t ↔ Accept B q t) ∧
      ∀ R, OrderedTest R B → OrderedTest R D := by
  obtain ⟨f,h,s⟩ := component_maps C lt
  exact ⟨componentTest B f,fun q t =>
    ⟨fun p => (determined (run_bound B t) ([],q)).resolve_right
      (fun w => excludes p (component_win C h s w)),component_win C h s⟩,
      fun _ k q a b r _ => k q a b r _⟩

theorem local_width_lower [Fintype Q] (R : A → A → Prop) (L : Tree A → Prop)
    (bad : ¬ OrderedLanguage R K L) (q : Q) (ord : OrderedTest R B)
    (ok : ∀ t, Accept B q t ↔ L t) (C : Components B n) : K.width ≤ n := by
  by_contra! lt
  obtain ⟨D,h,s⟩ := component_compression C lt
  exact bad ⟨Q,inferInstance,D,q,s R ord,fun t => (h q t).trans (ok t)⟩

end Index
