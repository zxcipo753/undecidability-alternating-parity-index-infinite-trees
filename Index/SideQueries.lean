module
public import Index.SideProjection
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

variable {D I Y : Type} {o : List (Bit A D)}

abbrev Condition (A D : Type) :=
  ∀ {X : Type} (_ : Edges X) (_ : X), SignalsAt X A D → Prop

def detects (J : Band) (Z : Type) (o : List (Bit A D)) (P : Condition A D) :=
  ∃ t : Probe J Z, Ready Empty.elim (varyBit (· ≤ ·)) t ∧
    ∀ (X : Type) (M : LampFrame Z X) (x : X), FullEdges M.edge →
      (exclusiveBits (lit o M x) →
        (interp M t Empty.elim x ↔ P (reachableSide M.edge x) (sideRoot M.edge x) (lit o M x)))

theorem detects_and {P T : Condition A D} (h : detects J Z o P) (k : detects J Z o T) :
    detects J Z o (fun e x s => P e x s ∧ T e x s) := by
  obtain ⟨p,n,u⟩ := h
  obtain ⟨q,m,v⟩ := k
  exact ⟨.conj p q,⟨⟨n.1,m.1⟩,n.2,m.2⟩,fun X M x a b =>
    and_congr (u X M x a b) (v X M x a b)⟩

theorem all_nodes {x : X} (reach : ∀ y, ∃ u, endpoints e u x y) (l : X → A)
    (J : Band) (P : A → Prop) :
    Win (mixed e l (everywhere J P) (fun _ => false)) true (x,()) ↔ ∀ y, P (l y) := by
  constructor
  · rintro ⟨R,h⟩ y
    have dom : ∀ u z, endpoints e u x z → R.dom (z,()) := by
      intro u
      induction u with
      | nil => rintro z g; change z = x at g; exact g.symm ▸ h
      | cons d u ih =>
        rintro z ⟨w,g,a⟩
        have s : (mixed e l (everywhere J P) (fun _ => false)).step (w,()) (R.edge (w,())) :=
          R.play _ (ih w g)
        exact R.stay _ _ _ (s.2 d z a)
    obtain ⟨u,t⟩ := reach y
    exact (show (mixed e l (everywhere J P) (fun _ => false)).step (y,()) (R.edge (y,()))
      from R.play _ (dom _ _ t)).1
  · intro v
    exact ⟨⟨fun _ => True,fun _ k _ => k = color J (sink J true),
      fun z _ => ⟨v z.1,fun _ _ _ => rfl⟩,fun _ _ _ _ => trivial,
      fun _ _ t => constant_good true t⟩,trivial⟩

theorem some_nodes {x : X} (reach : ∀ y, ∃ u, endpoints e u x y) (l : X → A)
    (J : Band) (P : A → Prop) :
    Win (mixed e l (somewhere J P) (fun _ => true)) true (x,()) ↔ ∃ y, P (l y) := by
  let G := mixed e l (somewhere J P) (fun _ => true)
  constructor
  · intro h
    by_contra no
    apply excludes h
    refine ⟨⟨fun _ => True,fun _ k _ => k = color J (sink J false),?_,
      fun _ _ _ _ => trivial,fun _ _ t => constant_good false t⟩,trivial⟩
    rintro z _ (a|⟨_,_,_,d⟩)
    · exact no ⟨_,a⟩
    · exact d rfl
  · rintro ⟨y,h⟩
    obtain ⟨u,t⟩ := reach y
    have w : Win G true (y,()) :=
      (one_step (mixed_bound _ _ _ _) _).mpr (Or.inl h)
    clear h
    induction u generalizing y with
    | nil => change y = x at t; subst y; exact w
    | cons d u ih =>
      obtain ⟨z,a,g⟩ := t
      exact ih z a ((one_step (mixed_bound _ _ _ _) _).mpr (Or.inr ⟨d,y,g,w⟩))

def guess (j : Y → I) (B : Test J Y Q) : Test J (I → Prop) Q where
  delta q s P := ∃ y, s (j y) ∧ B.delta q y P
  mono _ _ _ _ h := fun ⟨y,a,v⟩ => ⟨y,a,B.mono _ _ _ _ h v⟩

theorem guess_positive (j : Y → I) (B : Test J Y Q) : OrderedTest grows (guess j B) :=
  fun _ _ _ m _ ⟨y,a,v⟩ => ⟨y,m _ a,v⟩

theorem guess_eq (e : Edges X) (s : X → I → Prop) (j : Y → I)
    (B : Test J Y Q) (b : Mode J Q) (l : X → Y)
    (v : ∀ y, s y (j (l y))) (u : ∀ z a t, s z (j a) → s z (j t) → a = t) :
    mixed e s (guess j B) b = mixed e l B b := by
  have eq : ∀ y q P, (guess j B).delta q (s y) P = B.delta q (l y) P := by
    intro y q P
    exact propext ⟨fun ⟨a,t,h⟩ => u y a _ t (v y) ▸ h,fun h => ⟨_,v y,h⟩⟩
  simp only [mixed,eq]

def readsTrack (j : Y → Bit A D) (B : Test J Y Q) (b : Mode J Q) (q : Q) : Condition A D :=
  fun e x s => ∃ l, (∀ z, s z (j (l z))) ∧ Win (mixed e l B b) true (x,q)

theorem track_query [Fintype A] [Fintype D] [Fintype Q] (Z : Type)
    (o : List (Bit A D)) (j : Y → Bit A D) (B : Test J Y Q) (b : Mode J Q) (q : Q)
    (un : ∀ {X : Type} (s : SignalsAt X A D), exclusiveBits s →
      ∀ z a t, s z (j a) → s z (j t) → a = t) :
    detects J Z o (readsTrack j B b q) := by
  let P := fun s : Bit A D → Prop => ∃ y, s (j y)
  obtain ⟨p,n,u⟩ := side_formula Z o (everywhere J P) () (fun _ => false)
    (fun _ _ _ h _ w => ⟨w.1.imp (fun _ => h _),w.2⟩)
  obtain ⟨t,m,v⟩ := side_formula Z o _ q b (guess_positive j B)
  refine ⟨.conj p t,⟨⟨n.1,m.1⟩,n.2,m.2⟩,fun X M x _ a => ?_⟩
  change (interp M p Empty.elim x ∧ interp M t Empty.elim x) ↔ _
  rw [u,v,all_nodes (reaches_side _ _)]
  constructor
  · rintro ⟨g,h⟩
    unfold P at g
    choose l k using g
    rw [guess_eq _ _ _ B b l k (un _ a)] at h
    exact ⟨l,k,h⟩
  · rintro ⟨l,k,h⟩
    exact ⟨fun y => ⟨_,k y⟩,by rw [guess_eq _ _ _ B b l k (un _ a)]; exact h⟩

def collision (s : Bit A D → Prop) :=
  (∃ a b, s (.inl a) ∧ s (.inl b) ∧ a ≠ b) ∨
    ∃ i a b, s (.inr (i,a)) ∧ s (.inr (i,b)) ∧ a ≠ b

theorem collision_iff (s : SignalsAt X A D) : (∃ y, collision (s y)) ↔ ¬ exclusiveBits s := by
  constructor
  · rintro ⟨y,⟨a,b,u,v,n⟩|⟨i,a,b,u,v,n⟩⟩ m
    · exact n (m.1 _ _ _ u v)
    · exact n (m.2 _ _ _ _ u v)
  · exact fun h => Classical.byContradiction (fun f => h
      ⟨fun y a b u v => Classical.byContradiction (fun n => f ⟨y,Or.inl ⟨a,b,u,v,n⟩⟩),
       fun i y a b u v => Classical.byContradiction (fun n => f ⟨y,Or.inr ⟨i,a,b,u,v,n⟩⟩)⟩)

theorem search_query [Fintype A] [Fintype D] (Z : Type) (J : Band) (o : List (Bit A D))
    (P : (Bit A D → Prop) → Prop) (h : ∀ s t, grows s t → P s → P t) :
    ∃ t : Probe J Z, Ready Empty.elim (varyBit (· ≤ ·)) t ∧
      ∀ (X : Type) (M : LampFrame Z X) (x : X),
        interp M t Empty.elim x ↔ ∃ y, P (lit o M x y) := by
  obtain ⟨p,n,v⟩ := side_formula Z o (somewhere J P) () (fun _ => true)
    (fun _ _ _ m _ => Or.imp (h _ _ m) id)
  exact ⟨p,n,fun X M x => (v X M x).trans (some_nodes (reaches_side _ _) _ _ _)⟩

theorem collision_query [Fintype A] [Fintype D] (Z : Type) (J : Band) (o : List (Bit A D)) :
    ∃ t : Probe J Z, Ready Empty.elim (varyBit (· ≤ ·)) t ∧
      ∀ (X : Type) (M : LampFrame Z X) (x : X),
        interp M t Empty.elim x ↔ ¬ exclusiveBits (lit o M x) := by
  have h : ∀ s t : Bit A D → Prop, grows s t → collision s → collision t := by
    rintro s t m (⟨a,b,u,v,w⟩|⟨i,a,b,u,v,w⟩)
    · exact Or.inl ⟨a,b,m _ u,m _ v,w⟩
    · exact Or.inr ⟨i,a,b,m _ u,m _ v,w⟩
  obtain ⟨p,n,v⟩ := search_query Z J o collision h
  exact ⟨p,n,fun X M x => (v X M x).trans (collision_iff _)⟩

end SerialProof
end Index
