module
public import Index.BinaryFrames
@[expose] public section
namespace Index
variable {J : Band} {A B D V X : Type}

def respects (R : A → A → Prop) (f : A → Bool) := ∀ a b, R a b → f a = true → f b = true

def Mu.positive (R : A → A → Prop) : {V : Type} → Mu J D A V → Prop
  | _, .atom p => respects R p
  | _, .var _ => True
  | _, .conj p q | _, .disj p q => p.positive R ∧ q.positive R
  | _, .dia _ p | _, .box _ p | _, .bind _ p => p.positive R

def Local.up (R : B → B → Prop) : Local B → Prop
  | .atom p => respects R p
  | .conj p q | .disj p q => p.up R ∧ q.up R
  | .dia p | .box p => p.up R

variable (R : B → B → Prop)

theorem local_positive (p : Local B) (h : p.up R) :
    (p.form (J := J) (V := V)).positive R := by
  induction p with
  | atom => exact h
  | conj _ _ i j | disj _ _ i j => exact ⟨i h.1,j h.2⟩
  | dia _ i | box _ i => exact i h

theorem height_constant (n : ℕ) :
    (heightTest n).up R ∧ (heightTest n).neg.up R := by
  induction n with
  | zero => exact ⟨fun _ _ _ => id,fun _ _ _ => id⟩
  | succ n i => exact ⟨⟨i.1,i.1⟩,i.2,i.2⟩

theorem live_constant (n : ℕ) : (liveTest n).up R ∧ (liveTest n).neg.up R := by
  induction n with
  | zero => exact ⟨fun _ _ _ => id,fun _ _ _ => id⟩
  | succ n i => exact i

theorem local_double (p : Local B) : p.neg.neg = p := by
  induction p <;> simp_all [Local.neg]

theorem select_positive_tag (d : Bool × A) (f : (Bool × A) → B → Bool)
    (m : ∀ z, respects R (f z)) (k : ℕ) (l : List (Bool × A)) :
    (selectTagTest d f k l).up R := by
  induction l generalizing k with
  | nil => exact m d
  | cons a l i => exact ⟨⟨(height_constant R k).1,m a⟩,(height_constant R k).2,i _⟩

theorem select_constant_tag (d : Bool × A) (f : (Bool × A) → Bool)
    (k : ℕ) (l : List (Bool × A)) :
    (selectTagTest d (fun z _ => f z) k l).neg.up R := by
  induction l generalizing k with
  | nil => exact fun _ _ _ => id
  | cons a l i =>
    have v : (Local.dia (heightTest k)).neg.neg.up R := by
      rw [local_double]
      exact (height_constant R k).1
    exact ⟨⟨(height_constant R k).2,fun _ _ _ => id⟩,v,i _⟩

theorem incoming_constant (L : Alphabet A) (d : Bool) :
    (incoming L d).up R ∧ (incoming L d).neg.up R :=
  ⟨⟨(live_constant R _).1,select_positive_tag R _ _ (fun _ _ _ _ => id) _ _⟩,
    (live_constant R _).2,select_constant_tag R _ (fun z => decide (z.1 = d)) _ _⟩

def varyBit (p q : A × B) := p.1 = q.1 ∧ R p.2 q.2

theorem translate_positive (L : Alphabet A) (p : Mu J Bool (A × B) V)
    (h : p.positive (varyBit R)) : (translate L p).positive R := by
  induction p with
  | atom f => exact local_positive R _ (select_positive_tag R _ _
      (fun z x y t => h (z.2,x) (z.2,y) ⟨rfl,t⟩) _ _)
  | var => trivial
  | conj _ _ i j | disj _ _ i j => exact ⟨i h.1,j h.2⟩
  | dia d _ i => exact ⟨local_positive R _ (incoming_constant R L d).1,i h⟩
  | box d _ i => exact ⟨local_positive R _ (incoming_constant R L d).2,i h⟩
  | bind _ _ i => exact i h

theorem unlabel_positive (L : Alphabet A) (p : Mu J Bool (A × B) Empty)
    (h : p.positive (varyBit R)) : (unlabel L p).positive R :=
  ⟨local_positive R _ (live_constant R _).1,
    translate_positive R L (serialGuard J)
      ⟨⟨fun _ _ _ => id,fun _ _ _ => id⟩,trivial,trivial⟩,
    translate_positive R L p h⟩

theorem positive_interp (M N : Frame D B X) (edges : M.edge = N.edge)
    (inc : ∀ x, R (M.label x) (N.label x)) (p : Mu J D B V)
    (h : p.positive R) (e : Valuation V X) : interp M p e ≤ interp N p e := by
  induction p with
  | atom f => exact fun x => h _ _ (inc x)
  | var => exact le_rfl
  | conj _ _ i j => exact fun x a => ⟨i h.1 e x a.1,j h.2 e x a.2⟩
  | disj _ _ i j => exact fun x => Or.imp (i h.1 e x) (j h.2 e x)
  | dia d p i => exact fun _ ⟨y,k,u⟩ => ⟨y,edges ▸ k,i h e y u⟩
  | box d p i => exact fun _ u y k => i h e y (u y (edges.symm ▸ k))
  | bind c p i => exact fix_monotone _ (fun w => i h (extendEnv e w))

theorem one_letter (L : Alphabet A) (p : Mu J Bool (A × Bool) Empty)
    (number : p.ranked Empty.elim) (pos : p.positive (varyBit (· ≤ ·))) :
    (unlabel L p).ranked Empty.elim ∧ (unlabel L p).positive (· ≤ ·) ∧
    (∀ (Y : Type) (M N : Frame Unit Bool Y), M.edge = N.edge →
      (∀ y, M.label y ≤ N.label y) → ∀ y, interp M (unlabel L p) Empty.elim y →
        interp N (unlabel L p) Empty.elim y) ∧
    ∀ t : Tree (A × Bool),
      let M := encodeFrame L (treeSystem t) false
      degreeTwo M ∧ (interp M (unlabel L p) Empty.elim (original L []) ↔
        interp (treeSystem t).frame p Empty.elim []) := by
  have yes := unlabel_positive (· ≤ ·) L p pos
  exact ⟨(unlabel_ranked L p).mpr number,yes,
    fun _ M N e h => positive_interp _ M N e h _ yes Empty.elim,
    fun t => ⟨encoded_degree _ _ _,binary_roundtrip L (treeSystem t) false p []⟩⟩

end Index
