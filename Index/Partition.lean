module
public import Index.Lower
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {Q G : Type}

def BelowWord (x : List G) (z : List (Sym G)) :=
  ∃ i, List.Forall₂ (ExtendsTag i) x z

theorem below_tag (i : Bool) (x y : List G) :
    BelowWord x (tagWord i y) ↔ x = y := by
  constructor
  · rintro ⟨j,h⟩
    induction y generalizing x with
    | nil => exact List.forall₂_nil_right_iff.mp h
    | cons b y ih =>
      obtain ⟨a,u,e,r,rfl⟩ := List.forall₂_cons_right_iff.mp h
      have eq : a = b := by
        rcases e with e|⟨_,_,e,_⟩
        · exact (Prod.mk.inj (Sum.inl.inj e)).2
        · contradiction
      exact congrArg₂ List.cons eq (ih u r)
  · rintro rfl
    refine ⟨i,?_⟩
    induction x with
    | nil => exact .nil
    | cons a x ih => exact .cons (Or.inl rfl) ih

theorem below_edge (x y z : List G) (l : y.length = z.length) :
    BelowWord x (edgeWord y z) ↔ x = y ∨ x = z := by
  have e : ∀ (i : Bool) (w : List G),
      List.Forall₂ (ExtendsTag i) w (edgeWord y z) ↔ w = if i then z else y := by
    intro i w
    induction y generalizing z w with
    | nil =>
      obtain rfl : z = [] := by simpa using l.symm
      simp [edgeWord]
    | cons a y ih =>
      cases z with
      | nil => simp at l
      | cons b z =>
        have smaller := fun u => ih z (by simpa using l) u
        change List.Forall₂ (ExtendsTag i) w (.inr (a,b)::edgeWord y z) ↔ _
        rw [List.forall₂_cons_right_iff]
        cases i <;> simp [ExtendsTag,orderSym,smaller]
  simp only [BelowWord,Bool.exists_bool,e,Bool.false_eq_true,ite_false,ite_true]

variable [Fintype G]

theorem upward_test [Fintype Q] (J : Band) (B : Reader G Q) :
    ∃ L : Board J → Prop, Recognizes J L ∧
      ∀ z t, Spine J z t → (L t ↔ ∃ x, BelowWord x z ∧ Reads B x) := by
  choose L h e using lower_language J B
  refine ⟨_,union_test (h false) (h true),fun z t p => ?_⟩
  rw [e false z t p,e true z t p]
  constructor
  · rintro (⟨x,r,k⟩|⟨x,r,k⟩)
    · exact ⟨x,⟨false,r⟩,k⟩
    · exact ⟨x,⟨true,r⟩,k⟩
  · rintro ⟨x,⟨i,r⟩,k⟩
    cases i
    · exact Or.inl ⟨x,r,k⟩
    · exact Or.inr ⟨x,r,k⟩

theorem upward_tag [Fintype Q] (J : Band) (B : Reader G Q) :
    ∃ L : Board J → Prop, Recognizes J L ∧
      ∀ i x t, Spine J (tagWord i x) t → (L t ↔ Reads B x) := by
  obtain ⟨L,h,e⟩ := upward_test J B
  exact ⟨L,h,fun i x t p => by simp [e _ t p,below_tag]⟩

def flipReader (B : Reader G Q) : Reader G Q :=
  {B with final := fun q => ¬ B.final q}

theorem upward_partition (J : Band)
    {W S T : List G → Prop} {E : List G → List G → Prop}
    (len : ∀ x y, E x y → x.length = y.length)
    (B : Reader G Q) (inv : Invariant W S T E (Reads B))
    (L K : Board J → Prop)
    (e : ∀ z t, Spine J z t → (L t ↔ ∃ x, BelowWord x z ∧ Reads B x))
    (f : ∀ z t, Spine J z t → (K t ↔ ∃ x, BelowWord x z ∧ Reads (flipReader B) x)) :
    (∀ t, wordTree J (Tagged S) t → L t) ∧
    (∀ t, wordTree J (Tagged T) t → K t) ∧
    ∀ t, wordTree J (Legal W E) t → (L t ↔ ¬ K t) := by
  refine ⟨?_,?_,?_⟩
  · intro t a
    obtain ⟨_,⟨i,x,r,rfl⟩,p⟩ := spine_of_tree a
    exact (e _ t p).mpr ⟨x,(below_tag _ _ _).mpr rfl,inv.1 x r⟩
  · intro t a
    obtain ⟨_,⟨i,x,r,rfl⟩,p⟩ := spine_of_tree a
    exact (f _ t p).mpr ⟨x,(below_tag _ _ _).mpr rfl,inv.2.1 x r⟩
  · intro t a
    obtain ⟨z,m,p⟩ := spine_of_tree a
    rw [e _ t p,f _ t p]
    change (∃ x, BelowWord x z ∧ Reads B x) ↔ ¬ ∃ x, BelowWord x z ∧ ¬ Reads B x
    rcases m with ⟨i,x,_,rfl⟩|⟨x,y,v,w,d,rfl⟩
    · simp [below_tag]
    · have l := d.elim (congrArg List.length) (len x y)
      have u := d.elim (fun eq => iff_of_eq (congrArg (Reads B) eq)) (inv.2.2 _ _ v w)
      simp only [fun a => below_edge a x y l]
      constructor
      · rintro ⟨a,rfl|rfl,k⟩ ⟨b,rfl|rfl,j⟩ <;> tauto
      · intro no
        exact ⟨x,Or.inl rfl,Classical.byContradiction (fun r => no ⟨x,Or.inl rfl,r⟩)⟩

theorem invariant_partition [Fintype Q] (J : Band)
    {W S T : List G → Prop} {E : List G → List G → Prop}
    (len : ∀ x y, E x y → x.length = y.length)
    (B : Reader G Q) (inv : Invariant W S T E (Reads B)) :
    Partition J (wordTree J (Legal W E)) (wordTree J (Tagged S)) (wordTree J (Tagged T)) := by
  obtain ⟨L,h,e⟩ := upward_test J B
  obtain ⟨K,g,f⟩ := upward_test J (flipReader B)
  obtain ⟨a,b,d⟩ := upward_partition J len B inv L K e f
  exact ⟨fun i => if i then L else K,by intro i; cases i; exact g; exact h,a,b,d⟩

variable [Fintype Q]

theorem partition_iff (J : Band) (M : MachineRule Q G) :
    Partition J (Domain J M) (Positives J M) (Negatives J M) ↔ Halts M := by
  refine ⟨partition_implies_halts M,fun h => ?_⟩
  obtain ⟨Y,fin,B,inv⟩ := (invariant_iff M).mp h
  exact invariant_partition J (edge_length M) B inv

-- The mode symbol alone distinguishes the two labelled lower sets.
noncomputable def firstMode (Q G : Type) (b : Bool) : Reader (Glyph Q G) (Option Bool) where
  start := none
  next s a := match s with
    | some t => some t
    | none => some (decide (a = .inr (.inl b)))
  final s := s = some true

omit [Fintype G] [Fintype Q] in
theorem mode_exact (b d : Bool) (x : Text Q G) :
    Reads (firstMode Q G b) (.inr (.inl d)::x) ↔ d = b := by
  have keep : ∀ t, x.foldl (firstMode Q G b).next (some t) = some t := by
    intro t
    induction x with
    | nil => rfl
    | cons a x ih => exact ih
  unfold Reads
  rw [List.foldl_cons]
  change x.foldl (firstMode Q G b).next
    (some (decide ((Sum.inr (Sum.inl d) : Glyph Q G) = .inr (.inl b)))) = some true ↔ _
  simp [keep]

theorem mode_separator (J : Band) (M : MachineRule Q G) (b : Bool) :
    ∃ L, Recognizes J L ∧ (∀ t, Positives J M t → (L t ↔ false = b)) ∧
      (∀ t, Negatives J M t → (L t ↔ true = b)) := by
  obtain ⟨L,h,e⟩ := upward_tag J (firstMode Q G b)
  refine ⟨L,h,?_,?_⟩
  · intro t a
    obtain ⟨_,⟨i,_,⟨l,x,y,_,rfl⟩,rfl⟩,p⟩ := spine_of_tree a
    exact (e i _ _ p).trans (mode_exact _ _ _)
  · intro t a
    obtain ⟨_,⟨i,_,⟨c,l,j,x,k,y,u,v,_,_,rfl⟩,rfl⟩,p⟩ := spine_of_tree a
    exact (e i _ _ p).trans (mode_exact _ _ _)

theorem valid_promise (J : Band) (M : MachineRule Q G) :
    (∀ t, Positives J M t ∨ Negatives J M t → Domain J M t) ∧
    (∀ t, Positives J M t → ¬ Negatives J M t) ∧
    (∃ L, Recognizes J L ∧ Separates (Positives J M) (Negatives J M) L) ∧
    (∃ L, Recognizes J L ∧ Separates (Negatives J M) (Positives J M) L) := by
  obtain ⟨L,h,s,t⟩ := mode_separator J M false
  obtain ⟨K,g,u,v⟩ := mode_separator J M true
  have a : Separates (Positives J M) (Negatives J M) L :=
    ⟨fun x p => (s x p).mpr rfl,fun x n r => Bool.false_ne_true ((t x n).mp r).symm⟩
  refine ⟨?_,fun x p n => a.2 x n (a.1 x p),⟨L,h,a⟩,K,g,fun x n => (v x n).mpr rfl,
    fun x p r => Bool.false_ne_true ((u x p).mp r)⟩
  rintro _ (⟨z,w,⟨i,x,p,rfl⟩,d,rfl⟩|⟨z,w,⟨i,x,p,rfl⟩,d,rfl⟩)
  · exact ⟨_,w,Or.inl ⟨i,x,start_vertex M _ p,rfl⟩,d,rfl⟩
  · exact ⟨_,w,Or.inl ⟨i,x,error_vertex _ p,rfl⟩,d,rfl⟩

end Index
