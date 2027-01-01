module
public import Index.WordTest
@[expose] public section
namespace Index
open scoped Classical

variable {A B I X Y : Type}

def Cat (L R : List A → Prop) (w : List A) :=
  ∃ x y, w = x ++ y ∧ L x ∧ R y

def splitAtWord (L : List A → Prop) (D : Reader A Y) (w : List A) (r : Y) :=
  ∃ x y, w = x ++ y ∧ L x ∧ y.foldl D.next D.start = r

theorem split_snoc (L : List A → Prop) (D : Reader A Y) (w : List A) (a : A) (r : Y) :
    splitAtWord L D (w ++ [a]) r ↔
    (L (w ++ [a]) ∧ D.start = r) ∨ ∃ s, splitAtWord L D w s ∧ D.next s a = r := by
  constructor
  · rintro ⟨x,y,e,h,b⟩
    cases y using List.reverseRecOn with
    | nil => simp only [List.append_nil] at e; exact Or.inl ⟨e.symm ▸ h,b⟩
    | append_singleton y d =>
      rw [← List.append_assoc] at e
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp e
      rw [List.foldl_append] at b
      exact Or.inr ⟨_,⟨x,y,rfl,h,rfl⟩,b⟩
  · rintro (⟨h,rfl⟩|⟨_,⟨x,y,rfl,h,rfl⟩,rfl⟩)
    · exact ⟨_,[],(List.append_nil _).symm,h,rfl⟩
    · exact ⟨x,y++[a],List.append_assoc _ _ _,h,by rw [List.foldl_append]; rfl⟩

theorem word_cat {L R : List A → Prop} (l : WordRegular L) (r : WordRegular R) :
    WordRegular (Cat L R) := by
  obtain ⟨X,fx,C,c⟩ := l
  obtain ⟨Y,fy,D,d⟩ := r
  let T : Reader A (X × (Y → Prop)) := {
    start := (C.start,fun y => C.final C.start ∧ D.start = y)
    next := fun z a => (C.next z.1 a,fun y => (C.final (C.next z.1 a) ∧ D.start = y) ∨
      ∃ s, z.2 s ∧ D.next s a = y)
    final := fun z => ∃ y, z.2 y ∧ D.final y }
  have aux : ∀ w, List.foldl T.next T.start w =
      (w.foldl C.next C.start,splitAtWord L D w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine Prod.ext rfl ?_
      funext y
      change (C.final C.start ∧ D.start = y) = _
      rw [show C.final C.start = L [] from propext (c [])]
      simp [splitAtWord]
    | append_singleton w a ih =>
      rw [List.foldl_append,ih,List.foldl_append]
      refine Prod.ext rfl ?_
      funext y
      apply propext
      dsimp only [Prod.snd]
      rw [split_snoc,← c]
      simp only [T,Reads,List.foldl_append,List.foldl_cons,List.foldl_nil]
  refine ⟨_,inferInstance,T,fun w => ?_⟩
  rw [Reads,aux]
  constructor
  · rintro ⟨_,⟨x,y,rfl,h,rfl⟩,m⟩
    exact ⟨x,y,rfl,h,(d _).mp m⟩
  · rintro ⟨x,y,rfl,h,m⟩
    exact ⟨_,⟨x,y,rfl,h,rfl⟩,(d _).mpr m⟩

theorem word_exists [Fintype I] {L : I → List A → Prop} (h : ∀ i, WordRegular (L i)) :
    WordRegular (fun w => ∃ i, L i w) := by
  unfold WordRegular at h
  choose X fin B ok using h
  let T : Reader A (∀ i, X i) := {
    start := fun i => (B i).start
    next := fun f a i => (B i).next (f i) a
    final := fun f => ∃ i, (B i).final (f i) }
  refine ⟨_,inferInstance,T,fun w => ?_⟩
  have aux : ∀ f i, (w.foldl T.next f) i = w.foldl (B i).next (f i) := by
    induction w with
    | nil => exact fun _ _ => rfl
    | cons a w ih => exact fun f i => ih (T.next f a) i
  exact exists_congr (fun i => by rw [← ok]; exact iff_of_eq (congrArg (B i).final (aux T.start i)))

theorem word_empty (A : Type) : WordRegular (fun _ : List A => False) :=
  ⟨Unit,inferInstance,⟨(),fun _ _ => (),fun _ => False⟩,fun _ => Iff.rfl⟩

-- Continuation form records the exact choices made in each factor.
-- Quantifying over relabellings allows images without an extra construction.
abbrev Generator (A : Type) := (List A → Prop) → Prop
def Builds (F : Generator A) :=
  ∀ (B : Type) (f : A → B), ∃ L, WordRegular L ∧
    ∀ P : List B → Prop, F (fun x => P (x.map f)) ↔ ∃ x, L x ∧ P x

variable {F H : Generator A}

theorem build_eq (r : Builds F) (e : ∀ P, F P ↔ H P) : Builds H := by
  intro B f
  obtain ⟨L,h,m⟩ := r B f
  exact ⟨L,h,fun P => (e _).symm.trans (m P)⟩

theorem build_map (r : Builds F) (f : A → B) : Builds (fun P => F (fun x => P (x.map f))) := by
  intro X g
  obtain ⟨L,h,e⟩ := r X (g ∘ f)
  exact ⟨L,h,fun P => by simp only [List.map_map]; exact e P⟩

theorem build_cat (l : Builds F) (r : Builds H) :
    Builds (fun P => F (fun x => H (fun y => P (x ++ y)))) := by
  intro B f
  obtain ⟨L,h,m⟩ := l B f
  obtain ⟨R,k,n⟩ := r B f
  refine ⟨_,word_cat h k,fun P => ?_⟩
  have nn := fun x => n (fun y => P (x ++ y))
  simp only [List.map_append,nn]
  have eq := m (fun x => ∃ y, R y ∧ P (x ++ y))
  rw [eq]
  exact ⟨fun ⟨x,a,y,b,c⟩ => ⟨_,⟨x,y,rfl,a,b⟩,c⟩,
    fun ⟨_,⟨x,y,rfl,a,b⟩,c⟩ => ⟨x,a,y,b,c⟩⟩

theorem build_union [Fintype I] {L : I → Generator A} (h : ∀ i, Builds (L i)) :
    Builds (fun P => ∃ i, L i P) := by
  intro B f
  choose R k n using fun i => h i B f
  refine ⟨_,word_exists k,fun P => ?_⟩
  simp only [n]
  exact ⟨fun ⟨i,x,a,b⟩ => ⟨x,⟨i,a⟩,b⟩,fun ⟨x,⟨i,a⟩,b⟩ => ⟨i,x,a,b⟩⟩

theorem build_or (l : Builds F) (r : Builds H) : Builds (fun P => F P ∨ H P) := by
  have u : ∀ i : Bool, Builds (if i then H else F) := by
    intro i; cases i; exact l; exact r
  exact build_eq (build_union u) (by intro P; simp)

theorem build_when (p : Prop) (r : Builds F) : Builds (fun P => p ∧ F P) := by
  by_cases e : p
  · exact build_eq r (by intro P; simp [e])
  · exact fun B _ => ⟨_,word_empty B,by intro P; simp [e]⟩

theorem language_of {L : List A → Prop} (r : Builds F) (e : ∀ w, F (fun x => w = x) ↔ L w) :
    WordRegular L := by
  obtain ⟨S,h,m⟩ := r A id
  have eq : L = S := by
    funext w
    apply propext
    simpa [e] using m (fun x => w = x)
  rwa [eq]

end Index
