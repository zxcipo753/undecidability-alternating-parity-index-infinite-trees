module
public import Index.OrderedPrediction
public import Index.DisplayedTerms
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
variable {X Y : Type} {J : Band}

abbrev Panel (X : Type) := Bool × (Sym X → Prop)
def stopPanel (X : Type) : Tree (Panel X) := fun _ => (false,fun _ => False)
def showWord : Display X → Tree (Panel X)
  | [] => stopPanel X
  | S::d => joinAt (true,S) (showWord d) (stopPanel X)

def scan (J : Band) (i : Bool) (R : Reader X Y) : Test J (Panel X) Y where
  delta q s P := if s.1 then ∃ a, s.2 (.inl (i,a)) ∧ P (false,R.next q a,sink J false)
    else R.final q
  mono _ _ _ _ h := by
    split
    · exact fun ⟨a,k,b⟩ => ⟨a,k,h _ b⟩
    · exact id

theorem scan_order (J : Band) (i : Bool) (R : Reader X Y) :
    OrderedTest bitInclusion (scan J i R) := by
  rintro q ⟨a,S⟩ ⟨b,T⟩ ⟨e,h⟩ P
  change a = b at e
  subst b
  cases a
  · exact id
  · exact fun ⟨z,w,p⟩ => ⟨z,h _ w,p⟩

theorem scan_exact (J : Band) (i : Bool) (R : Reader X Y) (d : Display X) (q : Y) :
    Accept (scan J i R) q (showWord d) ↔
      ∃ x, List.Forall₂ (fun a S => S (.inl (i,a))) x d ∧ R.final (x.foldl R.next q) := by
  induction d generalizing q with
  | nil =>
    unfold Accept
    rw [one_step (run_bound _ _)]
    change R.final q ↔ _
    simp
  | cons S d ih =>
    rw [showWord,join_exact]
    change (∃ a, S (.inl (i,a)) ∧ Accept (scan J i R) (R.next q a) (showWord d)) ↔ _
    simp only [ih,List.forall₂_cons_right_iff]
    constructor
    · rintro ⟨a,h,x,u,v⟩
      exact ⟨a::x,⟨a,x,h,u,rfl⟩,v⟩
    · rintro ⟨_,⟨a,x,h,u,rfl⟩,v⟩
      exact ⟨a,h,x,u,v⟩

theorem ordered_reader [Fintype Y] (J : Band) (R : Reader X Y) :
    ∃ L, OrderedLanguage bitInclusion J L ∧
      ∀ d : Display X, L (showWord d) ↔ ∃ x, SupportsLower x d ∧ Reads R x := by
  have h : ∀ i, OrderedLanguage bitInclusion J (Accept (scan J i R) R.start) :=
    fun i => ⟨Y,inferInstance,_,_,scan_order J i R,fun _ => Iff.rfl⟩
  refine ⟨_,ordered_or (h false) (h true),fun d => ?_⟩
  rw [scan_exact,scan_exact]
  constructor
  · rintro (⟨x,u,v⟩|⟨x,u,v⟩)
    · exact ⟨x,⟨false,u⟩,v⟩
    · exact ⟨x,⟨true,u⟩,v⟩
  · rintro ⟨x,⟨i,u⟩,v⟩
    cases i
    · exact .inl ⟨x,u,v⟩
    · exact .inr ⟨x,u,v⟩

def unscan (B : Test J (Panel X) Y) (q : Y) : Reader X ((Y → Prop) → Prop) where
  start v := v q
  next P a v := P (fun r => B.delta r (true,fun b => orderSym b (.inl (false,a))) (fun z =>
    if z.1 then Accept B z.2.1 (stopPanel X) else v z.2.1))
  final P := P (fun r => Accept B r (stopPanel X))

theorem unscan_exact (B : Test J (Panel X) Y) (q : Y) (x : List X) :
    Reads (unscan B q) x ↔ Accept B q (showWord (principal (tagWord false x))) := by
  let R := unscan B q
  suffices ∀ P, R.final (x.foldl R.next P) ↔
      P (fun r => Accept B r (showWord (principal (tagWord false x)))) from this R.start
  induction x with
  | nil => exact fun _ => Iff.rfl
  | cons a x ih =>
    intro P
    rw [List.foldl_cons,ih]
    apply iff_of_eq
    apply congrArg P
    funext r
    exact propext (join_exact B r (true,fun b => orderSym b (.inl (false,a)))
      (showWord (principal (tagWord false x))) (stopPanel X)).symm

theorem show_mono {B : Test J (Panel X) Y} (h : OrderedTest bitInclusion B)
    {x y : List (Sym X)} (m : List.Forall₂ orderSym x y) (q : Y) :
    Accept B q (showWord (principal x)) → Accept B q (showWord (principal y)) := by
  induction m generalizing q with
  | nil => exact id
  | @cons x y xs ys e _ ih =>
    have inc : ∀ a, orderSym a x → orderSym a y := by
      intro a p
      rcases p with rfl|⟨i,j,rfl,zz⟩
      · exact e
      · rcases e with rfl|⟨_,_,_,z|z⟩
        · exact Or.inr ⟨_,_,rfl,zz⟩
        · contradiction
        · contradiction
    simp only [principal,List.map_cons,showWord,join_exact]
    intro p
    apply B.mono _ _ _ _ _ (h q (true,fun a => orderSym a x)
      (true,fun a => orderSym a y) ⟨rfl,inc⟩ _ p)
    intro z
    split
    · exact id
    · exact ih _

end Cost
end Index
