module
public import Index.Comparison
@[expose] public section
namespace Index
open scoped Classical

variable {J K : Band} {Q R G : Type}

theorem truth_card (X : Type) [Fintype X] [Fintype (X → Prop)] : Fintype.card (X → Prop) = 2 ^ Fintype.card X :=
  (Fintype.card_congr (show (X → Prop) ≃ Set X from Equiv.refl _)).trans Fintype.card_set

variable [Fintype G]

-- The initial functional may inspect the entire vector. Nothing here
-- charges states for deciding whether the input word is legal.
noncomputable def predicateReader (B : Test K (Letter J) R) (p : (R → Prop) → Prop)
    (l h : Board J) : Reader G ((R → Prop) → Prop) where
  start := p
  next P a v := P (fun r => B.delta r (pad J) (fun z =>
    if z.1 then Accept B z.2.1 (blockSide l h (.inl (false,a))) else v z.2.1))
  final P := P (fun r => Accept B r (fun _ => (false,base J)))

theorem predicate_exact (B : Test K (Letter J) R) (p : (R → Prop) → Prop)
    (l h : Board J) (x : List G) :
    Reads (predicateReader B p l h) x ↔
      p (fun r => Accept B r (word l h (tagWord false x))) := by
  let F := predicateReader (G := G) B p l h
  suffices ∀ P, F.final (x.foldl F.next P) ↔
      P (fun r => Accept B r (word l h (tagWord false x))) from this F.start
  induction x with
  | nil => exact fun _ => Iff.rfl
  | cons a x ih =>
    intro P
    rw [List.foldl_cons,ih]
    apply iff_of_eq
    apply congrArg P
    funext r
    exact propext (join_exact B r (pad J) (word l h (tagWord false x))
      (blockSide l h (.inl (false,a)))).symm

theorem stable_invariant [Fintype Q] [Fintype R]
    {W S T : List G → Prop} {E : List G → List G → Prop}
    (len : ∀ x y, E x y → x.length = y.length)
    (subS : ∀ x, S x → W x) (subT : ∀ x, T x → W x)
    (H : Headers J (Letter J)) (B : Machine J Q) (q : Q) (C : Test K (Letter J) R) (c : R)
    (eq : ∀ t, Accept B q t ↔ Accept C c t)
    (e : Splits H (wordTree J (Legal W E)) (wordTree J (Tagged S)) (wordTree J (Tagged T)) B q) :
    ∃ (l h : Board J) (pred : (R → Prop) → Prop),
      let w := fun x => word l h (tagWord false (G := G) x)
      let A := fun x => pred (fun i => Accept C i (w x))
      Invariant W S T E A ∧
        ∀ x y, W x → W y → VectorLE C (w x) (w y) → (A x ↔ A y) := by
  obtain ⟨P,u,k,v,vn,s,t⟩ := two_components H B q C c eq e
  obtain ⟨l,h,lose,win,m⟩ := simultaneous (fun _ : Unit => B)
  let D := wordTree J (Legal W E)
  let f := fun z : List (Sym G) => word l h z
  let pred := fun a : R → Prop => ∃ x : Subtype D, P (.leaf x) ∧ ∀ i, Accept C i x.val → a i
  let A := fun z => pred (fun i => Accept C i (f z))
  have exactP : ∀ z (d : D (f z)), A z ↔ P (.leaf ⟨f z,d⟩) := by
    intro z d
    constructor
    · rintro ⟨x,p,le⟩
      exact v (.leaf x) _ (other_header H C H.leaf le) p
    · exact fun p => ⟨_,p,fun _ => id⟩
  have agree : ∀ x y, Legal W E x → Legal W E y → List.Forall₂ orderSym x y → (A x ↔ A y) := by
    intro x y a b d
    have dx : D (f x) := words_ok lose win a
    have dy : D (f y) := words_ok lose win b
    have step : termLE H B (D := D) (.leaf ⟨_,dx⟩) (.leaf ⟨_,dy⟩) :=
      header_mono H H.leaf (word_mono B (m ()) d)
    rw [exactP x dx,exactP y dy]
    exact ⟨u _ _ step,fun p => Classical.byContradiction (fun n => k _ _ step n p)⟩
  have sub : ∀ L : List G → Prop, (∀ x, L x → W x) → ∀ z, Tagged L z → D (f z) := by
    rintro L sub z ⟨i,x,a,rfl⟩
    exact words_ok lose win (Or.inl ⟨i,x,sub _ a,rfl⟩)
  have yes : ∀ z, Tagged S z → A z := by
    intro z a
    apply (exactP z (sub S subS z a)).mpr
    exact s _ (fun _ w => w.1 (words_ok lose win a))
  have no : ∀ z, Tagged T z → ¬ A z := by
    intro z a p
    exact t (.leaf ⟨_,sub T subT z a⟩) (fun _ w => w.2 (words_ok lose win a))
      ((exactP z _).mp p)
  refine ⟨l,h,pred,edges_identify len A agree yes no,?_⟩
  intro x y a b le
  have dx : D (f (tagWord false x)) := words_ok lose win (Or.inl ⟨_,_,a,rfl⟩)
  have dy : D (f (tagWord false y)) := words_ok lose win (Or.inl ⟨_,_,b,rfl⟩)
  have j : foreignLE H C (D := D) (.leaf ⟨_,dx⟩) (.leaf ⟨_,dy⟩) :=
    other_header H C H.leaf le
  change A (tagWord false x) ↔ A (tagWord false y)
  rw [exactP _ dx,exactP _ dy]
  exact ⟨v _ _ j,fun p => Classical.byContradiction (fun n => vn _ _ j n p)⟩

theorem bounded_invariant [Fintype Q] [Fintype R]
    {W S T : List G → Prop} {E : List G → List G → Prop}
    (len : ∀ x y, E x y → x.length = y.length)
    (subS : ∀ x, S x → W x) (subT : ∀ x, T x → W x)
    (H : Headers J (Letter J)) (B : Machine J Q) (q : Q) (C : Test K (Letter J) R) (c : R)
    (eq : ∀ t, Accept B q t ↔ Accept C c t)
    (e : Splits H (wordTree J (Legal W E)) (wordTree J (Tagged S)) (wordTree J (Tagged T)) B q) :
    ∃ F : Reader G ((R → Prop) → Prop), Invariant W S T E (Reads F) := by
  obtain ⟨l,h,pred,inv,_⟩ := stable_invariant len subS subT H B q C c eq e
  refine ⟨predicateReader C pred l h,?_⟩
  rw [show Reads (predicateReader (G := G) C pred l h) =
    fun x => pred (fun i => Accept C i (word l h (tagWord false x))) from
    funext (fun x => propext (predicate_exact C pred l h x))]
  exact inv

end Index
