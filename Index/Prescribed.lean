module
public import Index.Validity
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {X : Bool → Type} {Y : Bool × Bool → Type}
  (B : ∀ i, Machine J (X i)) (p : ∀ i, X i)
  (C : ∀ i, Test J (Marked J) (Y i)) (q : ∀ i, Y i)

-- For an enlarged leaf, both bits can succeed. Choose a successful
-- marking everywhere before running the indicated marked game.
theorem eval_chosen (g : Board (up J)) (t : Tree (Board J)) (d : Tree Bool)
    (e : ∀ u, Accept (evalTest B p C q) (.inl (d u)) (t u)) (k : Bool × Bool)
    (win : Accept (C k) (q k) (withMarks g d)) :
    Accept (evalTest B p C q) (evalState X ⟨k,q k⟩)
      (encode (termLayout (tags J)) (fun u => (g u,t u))) := by
  rw [← collapse_exact]
  let f := fun z : Pos (Y k) => (z.1,evalState X (Y := Y) ⟨k,z.2⟩)
  have inj : Function.Injective f := by
    rintro ⟨u,x⟩ ⟨w,y⟩
    simp [f,evalState]
  refine transport f inj ?_ win
  rintro ⟨u,y⟩ P h
  refine ⟨d u,e u,?_⟩
  change (C k).delta y (g u,d u) (fun z =>
    P (color J (max z.2.2 (base J))) (z.1::u,evalState X ⟨k,z.2.1⟩))
  have bot : ∀ c : Color J, max c (base J) = c :=
    fun c => max_eq_left (show (base J).val ≤ c.val from Nat.zero_le _)
  simp only [bot]
  exact h

theorem eval_coverage {E : Board J → Prop}
    (leaf : ∀ t, E t → ∃ i, Accept (B i) (p i) t)
    (game : ∀ k g d, Accept (C k) (q k) (withMarks g d) ↔ (result k.1 g d ↔ k.2 = true))
    (x : Term J E) :
    ∃ i, Accept (evalTest B p C q) (.inl i) (render (tags J) x) := by
  induction x with
  | leaf t =>
    obtain ⟨i,r⟩ := leaf t.val t.property
    exact ⟨i,(eval_leaf B p C q i _).mpr r⟩
  | neg y ih =>
    obtain ⟨i,r⟩ := ih
    refine ⟨!i,?_⟩
    rwa [render,eval_neg,Bool.not_not]
  | call b g f ih =>
    choose d e using ih
    let i := decide (result b g d)
    refine ⟨i,?_⟩
    rw [render,eval_game]
    exact eval_chosen B p C q g _ d e (b,i) ((game _ _ _).mpr decide_eq_true_iff.symm)

theorem forms_inclusion {D E : Board J → Prop} (sub : ∀ t, D t → E t) (x : Term J D) :
    Forms J E (render (tags J) x) := by
  induction x with
  | leaf t => exact ⟨.leaf ⟨_,sub t.val t.property⟩,rfl⟩
  | neg y ih =>
    obtain ⟨z,h⟩ := ih
    exact ⟨.neg z,by rw [render,render,h]⟩
  | call b g f ih =>
    unfold Forms at ih
    choose s e using ih
    exact ⟨.call b g s,by simp only [render,e]⟩

variable {Q G : Type} [Fintype Q] [Fintype G]

def prescribed (J : Band) (M : MachineRule Q G) := Forms J (enlargedLeaf J M)

theorem prescribed_test (width : 3 ≤ J.width) (M : MachineRule Q G) :
    Recognizes J (prescribed J M) := forms_test width (enlarged_test J M)

theorem forced_sub (J : Band) (M : MachineRule Q G) (i : Bool) (t : Board J) :
    forcedTerms M (tags J) i t → prescribed J M t := by
  rintro ⟨x,_,rfl⟩
  exact forms_inclusion (enlarged_sub J M) x

theorem prescribed_iff (width : 3 ≤ J.width) (M : MachineRule Q G) :
    Feasible J (prescribed J M) (forcedTerms M (tags J)) ↔ Halts M := by
  refine ⟨cover_implies_halts M (tags J),fun h => ?_⟩
  obtain ⟨L,r,cov,leaves⟩ := enlarged_bits J M h
  unfold Recognizes at r
  choose X fin B p e using r
  choose Y fy C q z using fun k : Bool × Bool => marked_tests width k.1 k.2
  let F := evalTest B p C q
  have bits : ∀ x : Term J (Domain J M), ∃ i, Values (Positives J M) (Negatives J M) x i ∧
      ∀ j, Accept F (.inl j) (render (tags J) x) ↔ j = i := by
    apply actual_bits B p C q _ z
    intro t v
    obtain ⟨i,s,a,w⟩ := leaves t v
    exact ⟨i,s,a,fun j => (e j t).trans (w j)⟩
  have yes : ∀ t, enlargedLeaf J M t → ∃ i, Accept (B i) (p i) t := by
    intro t l
    obtain ⟨i,u⟩ := cov t l
    exact ⟨i,(e i _).mpr u⟩
  let P := fun i t => prescribed J M t ∧ Accept F (.inl i) t
  refine ⟨P,fun i => inter (prescribed_test width M)
    ⟨_,inferInstance,F,.inl i,fun _ => Iff.rfl⟩,?_,?_⟩
  · intro t
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨i,m⟩ := eval_coverage B p C q yes z x
      exact ⟨i,⟨x,rfl⟩,m⟩
    · exact fun ⟨_,w⟩ => w.1
  · rintro i _ ⟨x,s,rfl⟩
    obtain ⟨j,v,a⟩ := bits x
    have eq := s j v
    subst j
    refine ⟨⟨forms_inclusion (enlarged_sub J M) x,(a _).mpr rfl⟩,fun u => ?_⟩
    have imp := (a _).mp u.2
    cases i <;> contradiction

theorem binary_from_signed (width : 3 ≤ J.width) (M : MachineRule Q G)
    (regular : ∀ i, Regular (forcedTerms M (tags J) i)) :
    ∃ L : Tree Bool → Prop, Recognizes (larger J) L ∧ (Recognizes J L ↔ Halts M) := by
  obtain ⟨L,t,h⟩ := binary_cover width (prescribed_test width M) regular
    (forced_sub J M) (forced_disjoint J M)
  exact ⟨L,t,h.trans (prescribed_iff width M)⟩

theorem minimum_from_signed (width : 3 ≤ J.width) (M : MachineRule Q G)
    (regular : ∀ i, Regular (forcedTerms M (tags J) i)) :
    ∃ L : Tree Bool → Prop, Recognizes (larger J) L ∧
      (Minimum L J.width ↔ Halts M) ∧ (Minimum L (J.width+1) ↔ ¬ Halts M) := by
  obtain ⟨L,t,x,y⟩ := cover_gap width (prescribed_test width M) regular
    (forced_sub J M) (forced_disjoint J M)
  exact ⟨L,t,x.trans (prescribed_iff width M),y.trans (not_congr (prescribed_iff width M))⟩

end Index
