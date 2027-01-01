module
public import Index.Family
@[expose] public section
namespace Index
open scoped Classical

variable {J : Band} {A Q I : Type}

def subtree (t : Tree A) (u : Addr) : Tree A := fun v => t (v ++ u)

theorem subtree_exact (B : Test J A Q) (t : Tree A) (u : Addr) (q : Q) :
    Win (run B t) true (u,q) ↔ Accept B q (subtree t u) := by
  let f : Pos Q → Pos Q := fun z => (z.1 ++ u,z.2)
  have inj : Function.Injective f := by
    rintro ⟨v,r⟩ ⟨w,s⟩
    simp [f]
  exact embed (run_bound B (subtree t u)) f inj (fun _ _ => Iff.rfl) ([],q)

def joinAt (a : A) (x y : Tree A) : Tree A := fun u =>
  match u.reverse with
  | [] => a
  | i::w => if i then y w.reverse else x w.reverse

theorem join_children (a : A) (x y : Tree A) (i : Bool) :
    subtree (joinAt a x y) [i] = if i then y else x := by
  funext u
  cases i <;> simp [subtree,joinAt]

theorem join_exact (B : Test J A Q) (q : Q) (a : A) (x y : Tree A) :
    Accept B q (joinAt a x y) ↔
      B.delta q a (fun z => if z.1 then Accept B z.2.1 y else Accept B z.2.1 x) := by
  unfold Accept
  rw [one_step (run_bound _ _)]
  change B.delta q a (exits J [] (fun _ => Win (run B (joinAt a x y)) true)) ↔ _
  apply iff_of_eq
  apply congrArg
  funext z
  change Win (run B (joinAt a x y)) true ([z.1],z.2.1) = _
  rw [propext (subtree_exact B (joinAt a x y) [z.1] z.2.1),join_children]
  cases z.1 <;> rfl

def rootTest (B : Test J A Q) (F : Positive Q) : Test J A (Option Q) where
  delta q a P :=
    let v := fun r => B.delta r a (fun x => P (x.1,some x.2.1,x.2.2))
    match q with
    | none => F.fn v
    | some r => v r
  mono q a P S h := by
    cases q
    · exact F.mono _ _ (fun _ => B.mono _ _ _ _ (fun _ => h _))
    · exact B.mono _ _ _ _ (fun _ => h _)

theorem root_exact (B : Test J A Q) (F : Positive Q) (t : Tree A) :
    Accept (rootTest B F) none t ↔ F.fn (fun q => Accept B q t) := by
  have e : ∀ q, Accept (rootTest B F) (some q) t ↔ Accept B q t := by
    intro q
    exact embed (run_bound B t) (fun z => (z.1,some z.2))
      (by rintro ⟨u,r⟩ ⟨v,s⟩; simp) (fun _ _ => Iff.rfl) ([],q)
  unfold Accept
  rw [one_step (run_bound _ _)]
  simp only [run,rootTest]
  apply iff_of_eq
  apply congrArg F.fn
  funext q
  apply propext
  change _ ↔ Accept B q t
  rw [← e]
  exact (one_step (run_bound (rootTest B F) t) ([],some q)).symm

def sectionFn (B : Test J A Q) (q : Q) (a : A) (V : Tree A → Prop) : Positive Q where
  fn P := ∃ y, V y ∧ B.delta q a (fun z => if z.1 then Accept B z.2.1 y else P z.2.1)
  mono P S h := by
    rintro ⟨y,l,e⟩
    refine ⟨y,l,B.mono _ _ _ _ ?_ e⟩
    intro z
    split
    · exact id
    · exact h _

-- State bound for the independent right section. This construction is
-- semantic: the finite table still needs the realized vectors on V.
theorem section_bound (B : Test J A Q) (q : Q) (a : A) (V : Tree A → Prop) :
    ∃ C : Test J A (Option Q), ∀ x, Accept C none x ↔ ∃ y, V y ∧ Accept B q (joinAt a x y) := by
  refine ⟨rootTest B (sectionFn B q a V),fun x => ?_⟩
  simp only [root_exact,sectionFn,join_exact]

def Separates {X : Type} (P N K : X → Prop) := (∀ x, P x → K x) ∧ ∀ x, N x → ¬ K x

theorem independent [Fintype Q] (B : Test J A Q) (q : Q) (a : A) (P N U : Tree A → Prop)
    (sub : ∀ x, P x → U x) (diag : ∀ x, U x → Accept B q (joinAt a x x))
    (miss : ∀ x y, N x → P y → ¬ Accept B q (joinAt a x y)) :
    let K := fun x => ∃ y, P y ∧ Accept B q (joinAt a x y)
    Recognizes J K ∧ Separates P N K := by
  obtain ⟨C,h⟩ := section_bound B q a P
  exact ⟨⟨_,inferInstance,C,none,h⟩,fun x p => ⟨x,p,diag x (sub _ p)⟩,
    fun x n ⟨y,p,e⟩ => miss x y n p e⟩

def Covers {X : Type} (U : X → Prop) (V Y : Bool → X → Prop) :=
  (∀ x, U x ↔ ∃ i, Y i x) ∧ ∀ i x, V i x → Y i x ∧ ¬ Y (!i) x

def Feasible (J : Band) (U : Tree A → Prop) (V : Bool → Tree A → Prop) :=
  ∃ Y, (∀ i, Recognizes J (Y i)) ∧ Covers U V Y

theorem swapped {X : Type} (U : X → Prop) (V Y : Bool → X → Prop)
    (sub : ∀ i x, V i x → U x) :
    Covers U V Y ↔ ((∀ x, U x ↔ ∃ i, Y (!i) x) ∧ ∀ i x, V i x → ¬ Y (!i) x) := by
  simp only [Covers,Bool.exists_bool,Bool.not_false,Bool.not_true,Bool.forall_bool] at *
  constructor
  · rintro ⟨w,h,l⟩
    exact ⟨fun x => (w x).trans or_comm,fun x p => (h x p).2,fun x p => (l x p).2⟩
  · rintro ⟨w,h,l⟩
    exact ⟨fun x => (w x).trans or_comm,
      fun x p => ⟨((w x).mp (sub.1 x p)).resolve_left (h x p),h x p⟩,
      fun x p => ⟨((w x).mp (sub.2 x p)).resolve_right (l x p),l x p⟩⟩

theorem inter {L K : Tree A → Prop} (h : Recognizes J L) (k : Recognizes J K) :
    Recognizes J (fun t => L t ∧ K t) := by
  let F : Positive Bool := ⟨fun P => P false ∧ P true,fun _ _ m e => ⟨m _ e.1,m _ e.2⟩⟩
  exact positive_closure (L := fun i : Bool => if i then K else L)
    (by intro i; cases i; exact h; exact k) F

-- A single common lower observation, even for empty or overlapping test families.
theorem triple [Fintype I] {U : Tree A → Prop} {V : Bool → Tree A → Prop}
    (sub : ∀ i x, V i x → U x) (test : Recognizes J U) (no : ¬ Feasible J U V)
    (w : I → Tree A → Prop) (hw : ∀ i, Recognizes J (w i)) :
    ∃ u, U u ∧ ∀ i, ∃ t, V i t ∧ ∀ j, w j u → w j t := by
  by_contra bad
  let F : Bool → Positive I := fun i => {
    fn := fun P => ∀ t, V (!i) t → ¬ ∀ j, P j → w j t
    mono := fun _ _ m e t l r => e t l (fun j h => r j (m j h)) }
  let Y := fun i x => U x ∧ (F i).fn (fun j => w j x)
  apply no
  refine ⟨Y,fun i => inter test (positive_closure hw (F i)),?_⟩
  apply (swapped _ _ _ sub).mpr
  constructor
  · intro x
    constructor
    · intro u
      by_contra n
      apply bad
      refine ⟨x,u,fun i => ?_⟩
      by_contra l
      exact n ⟨i,u,fun t e m => l ⟨t,by simpa using e,m⟩⟩
    · exact fun ⟨_,e⟩ => e.1
  · intro i x v y
    exact y.2 x (by simpa using v) (fun _ => id)

end Index
