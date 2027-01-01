module
public import Index.Presentation
public import Index.Serial
@[expose] public section
namespace Index

variable {A X Q : Type} {J : Band}
abbrev Edges (X : Type) := Bool → X → X → Prop
def FullEdges (e : Edges X) := ∀ x d, ∃ y, e d x y
def Resolution (e : Edges X) (x : X) (t : Tree X) :=
  t [] = x ∧ ∀ u d, e d (t u) (t (d::u))

def realize (b : Bool) (e : Edges X) (d : Bool) (x : X) (P : X → Prop) :=
  if b then ∃ y, e d x y ∧ P y else ∀ y, e d x y → P y

def choiceGame (b : Bool) (e : Edges X) (l : X → A) (B : Test J A Q) : Arena (X × Q) where
  step z P := B.delta z.2 (l z.1) fun a =>
    realize b e a.1 z.1 (fun y => P (color J a.2.2) (y,a.2.1))
  mono _ _ _ m := B.mono _ _ _ _ fun _ => by
    unfold realize
    split
    · exact fun ⟨y,r,h⟩ => ⟨y,r,m _ _ h⟩
    · exact fun h y r => m _ _ (h y r)

theorem choice_bound (b : Bool) (e : Edges X) (l : X → A) (B : Test J A Q) :
    Bounded (choiceGame b e l B) (J.lo+J.width) := by
  intro u P S m
  apply B.mono
  intro z
  have h := m (color J z.2.2) (Nat.add_lt_add_left z.2.2.isLt _)
  unfold realize
  split
  · exact fun ⟨y,r,v⟩ => ⟨y,r,h _ v⟩
  · exact fun v y r => h _ (v y r)

variable {e : Edges X} {l : X → A} {B : Test J A Q} {x : X} {q : Q}

theorem choice_lift {t : Tree X} (r : Resolution e x t) (a : Accept B q (l ∘ t)) :
    Win (choiceGame true e l B) true (x,q) := by
  apply (determined (choice_bound _ _ _ _) _).resolve_right
  rintro ⟨S,h⟩
  let f := fun z : Pos Q => (t z.1,z.2)
  apply excludes a
  refine ⟨⟨S.dom ∘ f,fun u k v => S.edge (f u) k (f v),?_,
    fun _ _ _ w => S.stay _ _ _ w,fun p => S.parity (f ∘ p)⟩,?_⟩
  · intro u d v
    apply S.play _ d
    exact B.mono _ _ _ _ (fun z w => ⟨_,r.2 _ z.1,w⟩) v
  · simpa only [Function.comp_apply,f,r.1] using h

-- In a selected clause each direction needs only one state and color.
def LinearDirections (B : Test J A Q) :=
  ∀ q a P, B.delta q a P → ∃ f : Bool → Q × Color J,
    B.delta q a (fun z => P z ∧ f z.1 = z.2)

theorem choice_resolve (m : FullEdges e) (lin : LinearDirections B)
    (h : Win (choiceGame true e l B) true (x,q)) :
    ∃ t, Resolution e x t ∧ Accept B q (l ∘ t) := by
  classical
  obtain ⟨R,start⟩ := h
  have next : ∀ z : X × Q, ∃ f : Bool → X × Q, (∀ d, e d z.1 (f d).1) ∧
      (R.dom z → B.delta z.2 (l z.1) (fun a =>
        R.edge z (color J a.2.2) (f a.1) ∧ (f a.1).2 = a.2.1)) := by
    intro z
    by_cases v : R.dom z
    · let P := fun a : Atom J Q => ∃ y, e a.1 z.1 y ∧
        R.edge z (color J a.2.2) (y,a.2.1)
      obtain ⟨g,u⟩ := lin z.2 (l z.1) P (R.play _ v)
      have pick : ∀ d, ∃ y, e d z.1 y ∧ (P (d,g d) →
          R.edge z (color J (g d).2) (y,(g d).1)) := by
        intro d
        by_cases p : P (d,g d)
        · obtain ⟨y,a,b⟩ := p
          exact ⟨y,a,fun _ => b⟩
        obtain ⟨y,a⟩ := m z.1 d
        exact ⟨y,a,fun b => (p b).elim⟩
      choose y a b using pick
      refine ⟨fun d => (y d,(g d).1),a,fun _ => B.mono _ _ _ _ ?_ u⟩
      rintro ⟨d,t⟩ ⟨p,r⟩
      change g d = t at r
      subst t
      exact ⟨b d p,rfl⟩
    choose y a using m z.1
    exact ⟨fun d => (y d,q),a,fun p => (v p).elim⟩
  choose f follows legal using next
  let w := sprout (x,q) (fun _ => f)
  let D := fun v : Pos Q => R.dom (w v.1) ∧ (w v.1).2 = v.2
  let E := fun (v : Pos Q) k (u : Pos Q) =>
    R.edge (w v.1) k (w u.1) ∧ (w u.1).2 = u.2
  refine ⟨fun u => (w u).1,⟨rfl,fun _ _ => follows _ _⟩,
    ⟨D,E,?_,fun _ _ _ a => ⟨R.stay _ _ _ a.1,a.2⟩,
    fun p c path => R.parity (fun i => w (p i).1) c (fun i => (path i).1)⟩,start,rfl⟩
  rintro ⟨u,s⟩ ⟨a,h⟩
  change (w u).2 = s at h
  subst s
  exact legal _ a

theorem choices_exact (m : FullEdges e) (lin : LinearDirections B) :
    Win (choiceGame true e l B) true (x,q) ↔ ∃ t, Resolution e x t ∧ Accept B q (l ∘ t) :=
  ⟨choice_resolve m lin,fun ⟨_,r,a⟩ => choice_lift r a⟩

theorem choice_dual {b : Bool} (h : Win (choiceGame false e l B) b (x,q)) :
    Win (choiceGame true e l (dualTest B)) (!b) (x,q) := by
  obtain ⟨R,j⟩ := h
  let E := fun x k y => ∃ i, k = i+1 ∧ R.edge x i y
  refine ⟨⟨R.dom,E,?_,fun _ _ _ ⟨_,_,r⟩ => R.stay _ _ _ r,?_⟩,j⟩
  · intro u p
    have eq : ∀ z : Atom J Q, ∀ y, E u (color (up J) z.2.2) (y,z.2.1) ↔
        R.edge u (color J z.2.2) (y,z.2.1) := by
      intro z y
      have s : color (up J) z.2.2 = color J z.2.2+1 := by simp [color,up,Nat.add_right_comm]
      simp only [E,s,Nat.succ.injEq,exists_eq_left']
    have a := R.play _ p
    cases b
    · intro v
      apply a
      apply B.mono _ _ _ _ _ v
      exact fun z n y r t => n ⟨y,r,(eq z y).mpr t⟩
    · intro v
      apply v
      apply B.mono _ _ _ _ _ a
      exact fun z n ⟨y,r,t⟩ => t ((eq z y).mpr (n y r))
  · intro p c path
    choose k h r using path
    rw [funext h]
    exact shift_good (R.parity p k r)

theorem all_choices (m : FullEdges e) (lin : LinearDirections (dualTest B)) :
    Win (choiceGame false e l B) true (x,q) ↔ ∀ t, Resolution e x t → Accept B q (l ∘ t) := by
  constructor
  · intro h t r
    by_contra z
    exact excludes (choice_lift r ((negative_exact B q _).mpr z)) (choice_dual h)
  · intro h
    apply (determined (choice_bound _ _ _ _) _).resolve_right
    intro z
    obtain ⟨t,r,v⟩ := choice_resolve m lin (choice_dual z)
    exact (negative_exact B q _).mp v (h t r)

end Index
