module
public import Index.Modal
@[expose] public section
namespace Index

-- D names the relations, A is the observable colour of a point.
-- A = Unit has no propositional information. A = Bool has one bit.
structure Frame (D A X : Type) where
  label : X → A
  edge : D → X → X → Prop

inductive Mu (J : Band) (D A : Type) : Type → Type 1 where
  | atom {V : Type} (p : A → Bool) : Mu J D A V
  | var {V : Type} (v : V) : Mu J D A V
  | conj {V : Type} (p q : Mu J D A V) : Mu J D A V
  | disj {V : Type} (p q : Mu J D A V) : Mu J D A V
  | dia {V : Type} (d : D) (p : Mu J D A V) : Mu J D A V
  | box {V : Type} (d : D) (p : Mu J D A V) : Mu J D A V
  | bind {V : Type} (c : Color J) (p : Mu J D A (Option V)) : Mu J D A V

variable {J : Band} {D A V X Y : Type}

def Mu.free : {V : Type} → Mu J D A V → V → Prop
  | _, .atom _, _ => False
  | _, .var v, w => v = w
  | _, .conj p q, w | _, .disj p q, w => p.free w ∨ q.free w
  | _, .dia _ p, w | _, .box _ p, w => p.free w
  | _, .bind _ p, w => p.free (some w)

def Mu.ranked : {V : Type} → Mu J D A V → (V → Color J) → Prop
  | _, .atom _, _ | _, .var _, _ => True
  | _, .conj p q, r | _, .disj p q, r => p.ranked r ∧ q.ranked r
  | _, .dia _ p, r | _, .box _ p, r => p.ranked r
  | _, .bind c p, r =>
    (∀ v, p.free (some v) → c ≤ r v) ∧ p.ranked (extendEnv r c)

abbrev Preds (X : Type) := X → Prop
abbrev Valuation (V X : Type) := V → Preds X

noncomputable def muFix (b : Bool) (f : Preds X →o Preds X) : Preds X :=
  if b then f.gfp else f.lfp

def bindMap (f : Valuation (Option V) X →o Preds X) (e : Valuation V X) : Preds X →o Preds X :=
  ⟨fun z => f (extendEnv e z),fun _ _ h => f.monotone
    (by intro i; cases i; exact h; exact le_rfl)⟩

theorem fix_monotone (b : Bool) {f g : Preds X →o Preds X} (le : f ≤ g) :
    muFix b f ≤ muFix b g := by
  cases b
  · exact OrderHom.lfp.monotone le
  · exact OrderHom.gfp.monotone le

noncomputable def interp (M : Frame D A X) :
    {V : Type} → Mu J D A V → Valuation V X →o Preds X
  | _, .atom p => ⟨fun _ x => p (M.label x),fun _ _ _ => le_rfl⟩
  | _, .var v => ⟨fun e => e v,fun _ _ h => h v⟩
  | _, .conj p q => ⟨fun e x => interp M p e x ∧ interp M q e x,
    fun _ _ h x a => ⟨(interp M p).monotone h x a.1,(interp M q).monotone h x a.2⟩⟩
  | _, .disj p q => ⟨fun e x => interp M p e x ∨ interp M q e x,
    fun _ _ h x => Or.imp ((interp M p).monotone h x) ((interp M q).monotone h x)⟩
  | _, .dia d p => ⟨fun e x => ∃ y, M.edge d x y ∧ interp M p e y,
    fun _ _ h _ t => Exists.imp (fun y a => ⟨a.1,(interp M p).monotone h y a.2⟩) t⟩
  | _, .box d p => ⟨fun e x => ∀ y, M.edge d x y → interp M p e y,
    fun _ _ h _ a y t => (interp M p).monotone h y (a y t)⟩
  | _, .bind c p => ⟨fun e => muFix (EvenP (color J c)) (bindMap (interp M p) e),
    fun _ _ h => fix_monotone _ (fun _ => (interp M p).monotone
      (by intro i; cases i; exact le_rfl; exact h _))⟩

def Related (r : X → Y → Prop) (p : Preds X) (q : Preds Y) :=
  ∀ x y, r x y → p x → q y

-- For a least fixed point pull back the universal implication.
-- For a greatest fixed point push forward the existential image.
theorem fix_transfer (b : Bool) (r : X → Y → Prop)
    (f : Preds X →o Preds X) (g : Preds Y →o Preds Y)
    (h : ∀ p q, Related r p q → Related r (f p) (g q)) :
    Related r (muFix b f) (muFix b g) := by
  cases b
  · let p := fun x => ∀ y, r x y → g.lfp y
    have pre : f p ≤ p := by
      intro x u y e
      exact g.map_lfp.le y (h p g.lfp (fun _ j t v => v j t) x y e u)
    exact fun x y e u => f.lfp_le pre x u y e
  · let q := fun y => ∃ x, r x y ∧ f.gfp x
    have post : q ≤ g q := by
      rintro y ⟨x,e,t⟩
      exact h f.gfp q (fun i _ v a => ⟨i,v,a⟩) x y e (f.map_gfp.ge x t)
    exact fun x y e u => g.le_gfp post y ⟨x,e,u⟩

structure Bisim (M : Frame D A X) (N : Frame D A Y) (r : X → Y → Prop) : Prop where
  labels : ∀ x y, r x y → M.label x = N.label y
  forth : ∀ x y, r x y → ∀ d u, M.edge d x u → ∃ v, N.edge d y v ∧ r u v
  back : ∀ x y, r x y → ∀ d v, N.edge d y v → ∃ u, M.edge d x u ∧ r u v

theorem bisim_forward {M : Frame D A X} {N : Frame D A Y} {r : X → Y → Prop}
    (b : Bisim M N r) (p : Mu J D A V) (e : Valuation V X) (z : Valuation V Y)
    (a : ∀ v, Related r (e v) (z v)) : Related r (interp M p e) (interp N p z) := by
  induction p with
  | atom f => exact fun x y t u => (congrArg f (b.labels x y t)).symm.trans u
  | var v => exact a v
  | conj p q i j =>
    exact fun x y t h => ⟨i e z a x y t h.1,j e z a x y t h.2⟩
  | disj p q i j =>
    exact fun x y t => Or.imp (i e z a x y t) (j e z a x y t)
  | dia d p i =>
    rintro x y t ⟨u,g,k⟩
    obtain ⟨v,l,n⟩ := b.forth x y t d u g
    exact ⟨v,l,i e z a u v n k⟩
  | box d p i =>
    intro x y t h v g
    obtain ⟨u,l,n⟩ := b.back x y t d v g
    exact i e z a u v n (h u l)
  | bind c p i =>
    apply fix_transfer _ r (bindMap (interp M p) e) (bindMap (interp N p) z)
    intro s t h
    apply i (extendEnv e s) (extendEnv z t)
    intro v
    cases v
    · exact h
    · exact a _

theorem bisim_closed {M : Frame D A X} {N : Frame D A Y} {r : X → Y → Prop}
    (b : Bisim M N r) (p : Mu J D A Empty) {x : X} {y : Y} (t : r x y) :
    interp M p Empty.elim x ↔ interp N p Empty.elim y := by
  have rev : Bisim N M (fun j i => r i j) :=
    ⟨fun i j h => (b.labels j i h).symm,fun i j => b.back j i,fun i j => b.forth j i⟩
  exact ⟨bisim_forward b p _ _ (fun v => v.elim) x y t,
    bisim_forward rev p _ _ (fun v => v.elim) y x t⟩

def serial (M : Frame D A X) := ∀ x d, ∃ y, M.edge d x y

theorem unlabelled_serial (M : Frame Unit Unit X) (N : Frame Unit Unit Y)
    (m : serial M) (n : serial N) (p : Mu J Unit Unit Empty) (x : X) (y : Y) :
    interp M p Empty.elim x ↔ interp N p Empty.elim y := by
  have b : Bisim M N (fun _ _ => True) := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,?_,?_⟩
    · intro _ j _ d _ _
      obtain ⟨k,h⟩ := n j d
      exact ⟨k,h,trivial⟩
    · intro i _ _ d _ _
      obtain ⟨k,h⟩ := m i d
      exact ⟨k,h,trivial⟩
  exact bisim_closed b p (x := x) (y := y) trivial

end Index
