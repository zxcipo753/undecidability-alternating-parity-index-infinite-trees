module
public import Index.MachineCover
public import Index.Antichain
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section
namespace Index
namespace Compile
open scoped Classical

-- The marker order is now given by the input listings. The
-- independent argument can therefore use the actual generated sign
-- table, and its diagonal hypothesis uses only supported vertices.
variable {J K : Band} {Q G R : Type} [Listable G]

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

theorem common_prefix (C : Test K (Letter J) R) (l h : Board J)
    (x : List G) {y z : List G}
    (le : VectorLE C (word l h (tagWord false y)) (word l h (tagWord false z))) :
    VectorLE C (word l h (tagWord false (x ++ y))) (word l h (tagWord false (x ++ z))) := by
  induction x with
  | nil => exact le
  | cons a x ih =>
    intro q
    change Accept C q (joinAt _ _ _) → Accept C q (joinAt _ _ _)
    rw [join_exact,join_exact]
    apply C.mono
    intro r
    split
    · exact id
    · exact ih _

variable [Fintype R]

theorem cut_antichain (C : Test K (Letter J) R) (l h : Board J)
    (x y : List G) (a : G) (n : ℕ)
    (avoid : ∀ m < n,
      let t := fun i => word l h (tagWord false (field x a i y))
      ¬ VectorLE C (t m) (t n) ∧ ¬ VectorLE C (t n) (t m)) :
    n < (Fintype.card R).choose (Fintype.card R / 2) := by
  let rest := fun i : ℕ => List.replicate i a ++ y
  let tail := fun i => word l h (tagWord false (rest i))
  let vec := fun i : Fin (n+1) => Finset.univ.filter (fun r => Accept C r (tail i.val))
  have lift : ∀ i j : Fin (n+1), vec i ⊆ vec j → VectorLE C (tail i.val) (tail j.val) :=
    fun _ _ sub r hr => (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hr⟩))).2
  have strict : ∀ i j : Fin (n+1), i < j → ¬ vec i ⊆ vec j ∧ ¬ vec j ⊆ vec i := by
    intro i j lt
    let z := x ++ List.replicate (n-j.val) a
    have eq : ∀ k, z ++ rest k = field x a (n-j.val+k) y := by
      intro k
      simp only [z,rest,field,List.replicate_add,List.append_assoc]
    have large : n-j.val+j.val = n := by omega
    have bad := avoid (n-j.val+i.val) (by omega)
    constructor
    · intro sub
      have p := common_prefix C l h z (y := rest i.val) (z := rest j.val) (lift i j sub)
      rw [eq,eq,large] at p
      exact bad.1 p
    · intro sub
      have p := common_prefix C l h z (y := rest j.val) (z := rest i.val) (lift j i sub)
      rw [eq,eq,large] at p
      exact bad.2 p
  have sep : ∀ i j, vec i ⊆ vec j → i = j := by
    intro i j sub
    by_contra ne
    rcases lt_or_gt_of_ne ne with p|p
    · exact (strict i j p).1 sub
    · exact (strict j i p).2 sub
  have inj : Function.Injective vec := fun i j e => sep i j e.subset
  have anti : IsAntichain (· ⊆ ·) (↑(Finset.univ.image vec) : Set (Finset R)) := by
    intro s hs t ht ne sub
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact ne (congrArg vec (sep i j sub))
  have bound := anti.sperner
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at bound
  exact bound

variable [Listable Q]

theorem live_bound (M : MachineRule Q G) (H : Headers J (Letter J))
    (C : Test K (Letter J) R) (c : R)
    (test : Recognizes J (Accept C c))
    (sep : Separates (forcedTerms M H true) (forcedTerms M H false) (Accept C c))
    {n : ℕ} (live : computation M n ≠ none) :
    n < (Fintype.card R).choose (Fintype.card R / 2) := by
  obtain ⟨Y,fin,B,q,eq⟩ := test
  have split : Splits H (Domain J M) (Positives J M) (Negatives J M) B q := by
    intro x b s
    rw [eq]
    cases b
    · exact iff_of_false (sep.2 _ ⟨x,s,rfl⟩) Bool.false_ne_true
    · exact iff_of_true (sep.1 _ ⟨x,s,rfl⟩) rfl
  obtain ⟨l,h,pred,inv,stable⟩ :=
    stable_invariant (edge_length M) (start_vertex M) error_vertex H B q C c eq split
  let P := fun x : Text Q G => pred (fun i => Accept C i (word l h (tagWord false x)))
  obtain ⟨x,y,a,start,s,reach,probe⟩ := finite_witness live
  have closed : ∀ u v, Link Vertex (Edge M) u v → P u → P v :=
    fun u v e => (inv.2.2 u v e.1 e.2.1 e.2.2).mp
  have run : ∀ v, Relation.ReflTransGen (Link Vertex (Edge M)) start v → Vertex v ∧ P v := by
    intro v r
    induction r with
    | refl => exact ⟨start_vertex M _ s,inv.1 _ s⟩
    | tail _ e ih => exact ⟨e.2.1,closed _ _ e ih.2⟩
  obtain ⟨ok,yes⟩ := run _ reach
  apply cut_antichain C l h x y a
  intro m lt
  obtain ⟨check,first,step,err⟩ := probe m lt
  have no : ¬ P (field x a m y) := by
    intro r
    have all : ∀ j ≤ m, P (check j) := by
      intro j
      induction j with
      | zero => exact fun _ => closed _ _ first r
      | succ j ih => exact fun u => closed _ _ (step j u) (ih (by omega))
    exact inv.2.1 _ err (all m le_rfl)
  exact ⟨fun le => no ((stable _ _ first.1 ok le).mpr yes),
    fun le => no ((stable _ _ ok first.1 le).mp yes)⟩

theorem sections_prescribed {J K : Band} {Q G R : Type} [Listable Q] [Listable G] [Fintype R]
    (M : MachineRule Q G) (B : Test K (Letter J) R) (q : R) (a : Letter J)
    (test : Recognizes J (Accept B q))
    (diag : ∀ x, prescribed J M x → Accept B q (joinAt a x x))
    (miss : ∀ x y, forcedTerms M (tags J) false x → forcedTerms M (tags J) true y →
      ¬ Accept B q (joinAt a x y)) :
    let V := forcedTerms M (tags J)
    let L := fun x => ∃ y, V true y ∧ Accept B q (joinAt a x y)
    Recognizes J L ∧ Separates (V true) (V false) L ∧
      ∃ D : Test K (Letter J) (Option R), (∀ x, Accept D none x ↔ L x) ∧
        Fintype.card (Option R) = Fintype.card R + 1 := by
  obtain ⟨Y,f,C,c,e⟩ := test
  obtain ⟨D,d⟩ := section_bound B q a (forcedTerms M (tags J) true)
  obtain ⟨E,k⟩ := section_bound C c a (forcedTerms M (tags J) true)
  refine ⟨⟨_,inferInstance,E,none,fun x => ?_⟩,⟨?_,?_⟩,D,d,Fintype.card_option⟩
  · simp only [k,e]
  · exact fun x p => ⟨x,p,diag x (forced_sub J M true x p)⟩
  · exact fun x n ⟨y,p,r⟩ => miss x y n p r

theorem section_sperner (M : MachineRule Q G)
    (B : Test K (Letter J) R) (q : R) (a : Letter J)
    (test : Recognizes J (Accept B q))
    (diag : ∀ x, prescribed J M x → Accept B q (joinAt a x x))
    (miss : ∀ x y, forcedTerms M (tags J) false x → forcedTerms M (tags J) true y →
      ¬ Accept B q (joinAt a x y))
    {I : Band} {S : Type} [Fintype S] (C : Test I (Letter J) S) (c : S)
    (eq : ∀ x, Accept C c x ↔ ∃ y, forcedTerms M (tags J) true y ∧ Accept B q (joinAt a x y)) :
    computation M ((Fintype.card S).choose (Fintype.card S / 2)) = none := by
  obtain ⟨recog,sep,_⟩ := sections_prescribed M B q a test diag miss
  have same := funext (fun x => propext (eq x))
  rw [← same] at recog sep
  by_contra live
  exact Nat.lt_irrefl _ (live_bound M (tags J) C c recog sep live)

theorem effective_sections (M : MachineRule Q G)
    {D : Test K (Letter J) R} (st : Listing R) (b : BoolTable D) (q : R) (a : Letter J)
    (test : Recognizes J (Accept D q))
    (diag : ∀ x, prescribed J M x → Accept D q (joinAt a x x))
    (miss : ∀ x y, forcedTerms M (tags J) false x → forcedTerms M (tags J) true y →
      ¬ Accept D q (joinAt a x y)) :
    let V := forcedTerms M (tags J)
    let L := fun x => ∃ y, V true y ∧ Accept D q (joinAt a x y)
    let out := sectionPresentation (listPair listBool (listFin J.width)) st b (signedCode J M true) q a
    (∀ x, Accept out.test out.start x ↔ L x) ∧
      Recognizes J L ∧ Separates (V true) (V false) L ∧
      ∀ (I : Band) (S : Type) [Fintype S] (C : Test I (Letter J) S) (c : S),
        (∀ x, Accept C c x ↔ L x) →
        ∃ j < (Fintype.card S).choose (Fintype.card S / 2),
          ∃ x, computation M j = some x ∧ stepConfig M x = none := by
  intro V L out
  obtain ⟨recog,sep,_⟩ := sections_prescribed M D q a test diag miss
  exact ⟨out.spec,recog,sep,fun _ _ _ C c e =>
    stop_before M (section_sperner M D q a test diag miss C c e)⟩

theorem no_section_choice (J : Band) (b : ℕ × ℕ → ℕ) (hb : Computable b) :
    ¬ (∀ (n : ℕ) (Q G : Type) [Fintype Q] [Fintype G] (M : MachineRule Q G)
        (u : Naming Q) (v : Naming G), Fintype.card Q ≤ n → Fintype.card G ≤ n → Halts M →
       ∃ (_ : Listable Q) (_ : Listable G) (K : Band) (R : Type) (_ : Fintype R)
           (B : Test K (Letter J) R) (r : R) (a : Letter J),
        Fintype.card R ≤ b (description n M u v) ∧ Recognizes J (Accept B r) ∧
        (∀ x, prescribed J M x → Accept B r (joinAt a x x)) ∧
        ∀ x y, forcedTerms M (tags J) false x → forcedTerms M (tags J) true y →
          ¬ Accept B r (joinAt a x y)) := by
  intro chooseB
  have c : Computable (fun i => 2^(b i) : ℕ × ℕ → ℕ) :=
    pow_computable.comp hb
  obtain ⟨n,Q,G,f,g,M,u,v,q,s,halt,live⟩ := no_deadline _ c
  obtain ⟨h,k,K,R,fin,B,r,a,size,test,diag,miss⟩ := chooseB n Q G M u v q s halt
  obtain ⟨_,_,D,d,card⟩ := sections_prescribed M B r a test diag miss
  have dead := section_sperner M B r a test diag miss D none d
  apply live
  rw [card] at dead
  exact dead_stays dead ((Nat.choose_succ_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide) size))

end Compile
end Index
