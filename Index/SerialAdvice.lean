module
public import Index.SerialTrace
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Mark
set_option maxHeartbeats 1000000
variable {J : Band} {X A Q D : Type} {e : Edges X}

-- The modality belongs to an exit. Distinct target controls may carry
-- the same continuation with different modalities.
abbrev Mode (J : Band) (Q : Type) := Atom J Q → Bool

def mixed (e : Edges X) (l : X → A) (B : Test J A Q) (b : Mode J Q) : Arena (X × Q) where
  step z P := B.delta z.2 (l z.1) fun a =>
    realize (b a) e a.1 z.1 (fun y => P (color J a.2.2) (y,a.2.1))
  mono _ _ _ m := B.mono _ _ _ _ fun _ => by
    unfold realize
    split
    · exact fun ⟨y,r,h⟩ => ⟨y,r,m _ _ h⟩
    · exact fun h y r => m _ _ (h y r)

theorem mixed_bound (e : Edges X) (l : X → A) (B : Test J A Q) (b : Mode J Q) :
    Bounded (mixed e l B b) (J.lo+J.width) := by
  intro u P S m
  apply B.mono
  intro z
  have h := m (color J z.2.2) (Nat.add_lt_add_left z.2.2.isLt _)
  unfold realize
  split
  · exact fun ⟨y,r,v⟩ => ⟨y,r,h _ v⟩
  · exact fun v y r => h _ (v y r)

def active (w : X → Advice J Q) (z : X × Q) := (w z.1 z.2).1

def followAll (e : Edges X) (w : X → Advice J Q) (z : X × Q) (k : ℕ) (t : X × Q) :=
  active w z ∧ ∃ a : Atom J Q, (w z.1 z.2).2 a ∧ k = color J a.2.2 ∧
    e a.1 z.1 t.1 ∧ t.2 = a.2.1

def common (e : Edges X) (x : X) (l : X → A) (B : Test J A Q) (q : Q) (w : X → Advice J Q) :=
  active w (x,q) ∧
  (∀ z, active w z → B.delta z.2 (l z.1) (w z.1 z.2).2) ∧
  (∀ z k t, followAll e w z k t → active w t) ∧
  ∀ (p : ℕ → X × Q) c, (∀ i, followAll e w (p i) (c i) (p (i+1))) → Good true c

theorem common_sound (m : FullEdges e) (x : X) (l : X → A) (B : Test J A Q)
    (q : Q) (b : Mode J Q) (w : X → Advice J Q) (h : common e x l B q w) :
    Win (mixed e l B b) true (x,q) := by
  obtain ⟨start,ok,stay,par⟩ := h
  refine ⟨⟨active w,followAll e w,?_,stay,par⟩,start⟩
  intro z a
  apply B.mono _ _ _ _ _ (ok z a)
  intro t v
  have all : ∀ y, e t.1 z.1 y → followAll e w z (color J t.2.2) (y,t.2.1) :=
    fun _ r => ⟨a,t,v,rfl,r,rfl⟩
  unfold realize
  split
  · obtain ⟨y,r⟩ := m z.1 t.1
    exact ⟨y,r,all y r⟩
  · exact all

-- With boxes on all exits a winning region supplies a common table.
theorem universal_advice (m : FullEdges e) (x : X) (l : X → A) (B : Test J A Q) (q : Q) :
    Win (choiceGame false e l B) true (x,q) ↔ ∃ w, common e x l B q w := by
  constructor
  · rintro ⟨R,start⟩
    let w : X → Advice J Q := fun u s =>
      (R.dom (u,s),fun a => ∀ y, e a.1 u y → R.edge (u,s) (color J a.2.2) (y,a.2.1))
    have sub : ∀ z k t, followAll e w z k t → R.edge z k t := by
      rintro z _ ⟨y,r⟩ ⟨_,a,h,rfl,g,j⟩
      change r = a.2.1 at j
      subst r
      exact h y g
    exact ⟨w,start,fun z a => R.play z a,fun z k t d => R.stay z k t (sub z k t d),
      fun p c path => R.parity p c (fun i => sub _ _ _ (path i))⟩
  · rintro ⟨w,v⟩
    exact common_sound m x l B q (fun _ => false) w v

theorem functional_advice (a : Addr ≃ X)
    (edge : ∀ d u y, e d (a u) y ↔ y = a (d::u)) (l : X → A)
    (B : Test J A Q) (q : Q) (w : X → Advice J Q) :
    common e (a []) l B q w ↔ Verified B q (l ∘ a) (w ∘ a) := by
  let f := fun z : Pos Q => (a z.1,z.2)
  have onto : Function.Surjective f := fun z =>
    ⟨(a.symm z.1,z.2),by simp [f]⟩
  have step : ∀ u k v, followAll e w (f u) k (f v) ↔ Follow (w ∘ a) u k v := by
    rintro u k ⟨y,r⟩
    simp only [followAll,f,edge,a.injective.eq_iff,Follow,Prod.mk.injEq]
    rfl
  constructor
  · rintro ⟨s,v,g,t⟩
    exact ⟨s,fun z r => v (f z) r,fun z k y h => g _ _ _ ((step z k y).mpr h),
      fun p c path => t (f ∘ p) c (fun i => (step _ _ _).mpr (path i))⟩
  · rintro ⟨s,v,g,t⟩
    refine ⟨s,?_,?_,?_⟩
    · intro z
      obtain ⟨u,rfl⟩ := onto z
      exact v u
    · intro z k y
      obtain ⟨u,rfl⟩ := onto z
      obtain ⟨w,rfl⟩ := onto y
      exact fun h => g u k w ((step u k w).mp h)
    · intro p c
      choose b r using fun i => onto (p i)
      rw [show p = f ∘ b from funext (fun i => (r i).symm)]
      exact fun path => t b c (fun i => (step _ _ _).mp (path i))

theorem functional_mixed (a : Addr ≃ X)
    (edge : ∀ d u y, e d (a u) y ↔ y = a (d::u)) (l : X → A)
    (B : Test J A Q) (q : Q) (b : Mode J Q) :
    Win (mixed e l B b) true (a [],q) ↔ Accept B q (l ∘ a) := by
  have m : FullEdges e := by
    intro x d
    obtain ⟨u,rfl⟩ := a.surjective x
    exact ⟨_,(edge d u _).mpr rfl⟩
  have eq : mixed e l B b = choiceGame false e l B := by
    suffices (mixed e l B b).step = (choiceGame false e l B).step by
      cases h : mixed e l B b
      cases k : choiceGame false e l B
      simp only [h,k] at this
      congr
    funext ⟨x,r⟩ P
    obtain ⟨u,rfl⟩ := a.surjective x
    simp only [mixed,choiceGame]
    congr 1
    funext z
    cases h : b z <;> simp [realize,edge]
  rw [eq,universal_advice m,advice_exact]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,(functional_advice a edge _ _ _ w).mp h⟩
  · rintro ⟨w,h⟩
    exact ⟨w ∘ a.symm,(functional_advice a edge _ _ _ _).mpr (by
      simpa [Function.comp_assoc] using h)⟩

end SerialProof
end Index
