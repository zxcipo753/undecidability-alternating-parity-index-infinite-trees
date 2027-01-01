module
public import Index.FiniteFrames
@[expose] public section
namespace Index

variable {J : Band} {A B V X : Type}

def mapFrame (f : B → A) (M : Frame Unit B X) : Frame Unit A X :=
  ⟨f ∘ M.label,M.edge⟩

def mapAtoms (f : B → A) : {V : Type} → Mu J Unit A V → Mu J Unit B V
  | _, .atom g => .atom (g ∘ f)
  | _, .var v => .var v
  | _, .conj p q => .conj (mapAtoms f p) (mapAtoms f q)
  | _, .disj p q => .disj (mapAtoms f p) (mapAtoms f q)
  | _, .dia d p => .dia d (mapAtoms f p)
  | _, .box d p => .box d (mapAtoms f p)
  | _, .bind c p => .bind c (mapAtoms f p)

theorem map_free (f : B → A) (p : Mu J Unit A V) (v : V) :
    (mapAtoms f p).free v ↔ p.free v := by
  induction p <;> simp_all [mapAtoms,Mu.free]

theorem map_rank (f : B → A) (p : Mu J Unit A V) (r : V → Color J) :
    (mapAtoms f p).ranked r ↔ p.ranked r := by
  induction p <;> simp_all [mapAtoms,Mu.ranked,map_free]

theorem map_interp (f : B → A) (p : Mu J Unit A V) (M : Frame Unit B X) :
    interp M (mapAtoms f p) = interp (mapFrame f M) p := by
  induction p with
  | atom | var => rfl
  | conj p q i j | disj p q i j =>
    apply OrderHom.ext
    funext e x
    simp only [mapAtoms,interp,OrderHom.coe_mk,i,j]
    rfl
  | dia d p i | box d p i =>
    apply OrderHom.ext
    funext e x
    simp only [mapAtoms,interp,OrderHom.coe_mk,i,mapFrame]
  | bind c p i =>
    apply OrderHom.ext
    funext e
    simp only [mapAtoms,interp,OrderHom.coe_mk,i]
    rfl

def FrameIncreasing (binary finiteOnly : Bool) (p : Mu J Unit Bool Empty) :=
  ∀ (X : Type) (M N : Frame Unit Bool X), InClass binary finiteOnly M → M.edge = N.edge →
    (∀ x, M.label x ≤ N.label x) → ∀ x, interp M p Empty.elim x → interp N p Empty.elim x

def firstBit (a : Bool × Bool) := a.1
def joinedBit (a : Bool × Bool) := a.1 || a.2

theorem monotone_substitution (binary finiteOnly : Bool) (p : Mu J Unit Bool Empty) :
    FrameImplies binary finiteOnly (mapAtoms firstBit p) (mapAtoms joinedBit p) ↔
      FrameIncreasing binary finiteOnly p := by
  constructor
  · intro h Y M N c e inc x
    let W : Frame Unit (Bool × Bool) Y := ⟨fun y => (M.label y,N.label y),M.edge⟩
    have eq : mapFrame joinedBit W = N := by
      have labels : joinedBit ∘ W.label = N.label := by
        funext y
        change (M.label y || N.label y) = N.label y
        exact (show ∀ a b : Bool, a ≤ b → (a || b) = b by decide) _ _ (inc y)
      exact (show (⟨joinedBit ∘ W.label,M.edge⟩ : Frame Unit Bool Y) = N by rw [labels,e])
    have t := h Y W ⟨c.1,c.2⟩ x
    rw [map_interp,map_interp,eq] at t
    exact t
  · intro h Y W c x
    rw [map_interp,map_interp]
    apply h Y (mapFrame firstBit W) (mapFrame joinedBit W) ⟨c.1,c.2⟩ rfl _ x
    intro y
    change (W.label y).1 ≤ ((W.label y).1 || (W.label y).2)
    exact (show ∀ a b : Bool, a ≤ (a || b) by decide) _ _

def decideIncreasing (binary : Bool) (p : Mu J Unit Bool Empty) (n : p.ranked Empty.elim) :=
  decideImplies (listPair listBool listBool) binary (mapAtoms firstBit p) (mapAtoms joinedBit p)
    ((map_rank _ _ _).mpr n) ((map_rank _ _ _).mpr n)

theorem decides_monotonicity (binary finiteOnly : Bool) (p : Mu J Unit Bool Empty)
    (n : p.ranked Empty.elim) :
    decideIncreasing binary p n = true ↔ FrameIncreasing binary finiteOnly p :=
  (decides_implication _ _ _ binary finiteOnly).trans (monotone_substitution _ _ p)

end Index
