module
public import Index.Terms
@[expose] public section
namespace Index
variable {A Q : Type} {J : Band} {D S T : Tree A → Prop}

def VectorLE (B : Test J A Q) (x y : Tree A) := ∀ q, Accept B q x → Accept B q y

def termLE (H : Headers J A) (B : Test J A Q) (x y : Term J D) :=
  VectorLE B (render H x) (render H y)

def headerFn (B : Test J A Q) (H : Headers J A) (a : A) (q : Q) : Positive Q where
  fn P := B.delta q a (fun z => if z.1 then Accept B z.2.1 (fun _ => H.pad) else P z.2.1)
  mono _ _ l := by
    apply B.mono
    intro z
    split
    · exact id
    · exact l _

theorem header_mono {B : Test J A Q} {x y : Tree A} (H : Headers J A) (a : A)
    (h : VectorLE B x y) : VectorLE B (header H a x) (header H a y) := by
  intro q
  unfold header
  rw [join_exact,join_exact]
  exact (headerFn B H a q).mono _ _ h

theorem call_mono (H : Headers J A) (B : Test J A Q) (b : Bool) (g : Board (up J))
    (s t : Tree (Term J D)) (h : ∀ u, termLE H B (s u) (t u)) :
    termLE H B (.call b g s) (.call b g t) := by
  apply header_mono
  intro q
  rw [← collapse_exact,← collapse_exact]
  apply increasing
  rintro ⟨u,r⟩ P
  exact collapse_mono B (termLayout H) (g u,render H (s u)) (g u,render H (t u))
    rfl rfl (h u) r (exits J u P)

def lifted (H : Headers J A) (B : Test J A Q) (P : Term J D → Prop) (a : A) : Positive Q where
  fn v := ∃ x, P x ∧ ∀ q, Accept B q (render H x) → (headerFn B H a q).fn v
  mono _ _ h := fun ⟨x,e,f⟩ => ⟨x,e,fun q m => (headerFn B H a q).mono _ _ h (f q m)⟩

theorem lifted_exact {H : Headers J A} {B : Test J A Q} {P : Term J D → Prop}
    (h : Upper (termLE H B) P) {a : A} {x : Term J D} {u : Tree A}
    (eq : render H x = header H a u) :
    (lifted H B P a).fn (fun q => Accept B q u) ↔ P x := by
  constructor
  · rintro ⟨y,p,e⟩
    apply h y x _ p
    intro q r
    rw [eq,header,join_exact]
    exact e q r
  · intro p
    refine ⟨x,p,fun q e => ?_⟩
    rw [eq,header,join_exact] at e
    exact e

theorem constant_pull [Fintype Q] (H : Headers J A) (B : Test J A Q)
    (b : Bool) (s : Term J D) (P : Term J D → Prop) (h : Upper (termLE H B) P) :
    Recognizes J (fun g => P (.call b g (fun _ => s))) := by
  let L := reindex (termLayout H) (fun k => (k,render H s))
  let M := rootTest (collapse B L) (lifted H B P (H.game b))
  refine ⟨Option Q,inferInstance,M,none,fun g => ?_⟩
  unfold M L
  rw [root_exact]
  simp only [collapse_exact,encode_reindex]
  exact lifted_exact h (x := .call b g (fun _ => s)) rfl

def Splits (H : Headers J A) (D S T : Tree A → Prop) (B : Test J A Q) (q : Q) :=
  ∀ (x : Term J D) b, Signed S T b x → (Accept B q (render H x) ↔ b = true)

def termSystem [Fintype Q] (H : Headers J A) (B : Test J A Q) (q : Q)
    (e : Splits H D S T B q) : Substitutions J (Term J D) where
  below := termLE H B
  refl _ _ := id
  trans _ _ _ l r i h := r i (l i h)
  sign := Signed S T
  apart x y p n := by
    rintro (l|l)
    · exact Bool.false_ne_true ((e y _ n).mp (l q ((e x _ p).mpr rfl)))
    · have m : termLE H B (.neg y) (.neg x) := header_mono H H.neg l
      exact Bool.false_ne_true ((e _ _ (neg_sign p)).mp (m q ((e _ _ (neg_sign n)).mpr rfl)))
  node := Term.call
  monotone := call_mono H B
  forced := fixed_sign
  marked := marked_sign
  constant_test := constant_pull H B

def Partition (J : Band) (D S T : Tree A → Prop) :=
  ∃ C : Bool → Tree A → Prop, (∀ i, Recognizes J (C i)) ∧
    (∀ x, S x → C true x) ∧ (∀ x, T x → C false x) ∧
    (∀ x, D x → (C true x ↔ ¬ C false x))

-- The extraction uses only correctness on the well-founded signed terms.
-- A separator may act arbitrarily elsewhere.
theorem extract_partition [Fintype Q] (H : Headers J A) (B : Test J A Q) (q : Q)
    (sub : ∀ x, S x ∨ T x → D x) (e : Splits H D S T B q) : Partition J D S T := by
  obtain ⟨P,h,k,s,t⟩ := components (termSystem H B q e)
  let Z := fun i : Bool => if i then P else fun x => ¬ P x
  let C := fun i => Accept (rootTest B (lifted H B (Z i) H.leaf)) none
  have good : ∀ i, Upper (termLE H B) (Z i) := by
    intro i; cases i
    · exact k
    · exact h
  have eq : ∀ i (x : Tree A) (d : D x), C i x ↔ Z i (.leaf ⟨x,d⟩) := by
    intro i x d
    unfold C
    rw [root_exact]
    exact lifted_exact (good i) (x := .leaf ⟨x,d⟩) rfl
  refine ⟨C,fun i => ⟨Option Q,inferInstance,rootTest B (lifted H B (Z i) H.leaf),none,
    fun _ => Iff.rfl⟩,?_,?_,?_⟩
  · intro x a
    apply (eq true x (sub x (Or.inl a))).mpr
    exact s _ (fun _ l => l.1 a)
  · intro x a
    apply (eq false x (sub x (Or.inr a))).mpr
    exact t _ (fun _ l => l.2 a)
  · intro x d
    rw [eq true _ d,eq false _ d]
    exact not_not.symm

end Index
