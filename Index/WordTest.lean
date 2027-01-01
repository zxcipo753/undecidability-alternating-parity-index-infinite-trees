module
public import Index.Sides
@[expose] public section
namespace Index
open scoped Classical
variable {J K : Band} {Q G : Type} {S : Sym G → Type}
  (B : Reader (Sym G) Q) (C : ∀ z, Test K (Letter J) (S z)) (q : ∀ z, S z)

def spineTest : Test K (Letter J) (Option Q ⊕ Sigma S) where
  delta r a P := match r with
    | .inl none => a = (false,base J) ∧ ∀ i, P (i,.inl none,sink K true)
    | .inl (some p) =>
      (B.final p ∧ a = (false,base J) ∧ ∀ i, P (i,.inl none,sink K true)) ∨
      (a = pad J ∧ ∃ z, P (true,.inr ⟨z,q z⟩,base K) ∧
        P (false,.inl (some (B.next p z)),sink K false))
    | .inr y => (C y.1).delta y.2 a (fun z => P (z.1,.inr ⟨y.1,z.2.1⟩,z.2.2))
  mono r _ _ _ h := by
    rcases r with (_|p)|y
    · exact fun e => ⟨e.1,fun i => h _ (e.2 i)⟩
    · rintro (⟨e,k,f⟩|⟨e,z,u,v⟩)
      · exact Or.inl ⟨e,k,fun i => h _ (f i)⟩
      · exact Or.inr ⟨e,z,h _ u,h _ v⟩
    · exact (C y.1).mono _ _ _ _ (fun _ => h _)

theorem stop_exact (t : Board J) :
    Accept (spineTest B C q) (.inl none) t ↔ t = fun _ => (false,base J) := by
  let D := everywhere K (fun a : Letter J => a = (false,base J))
  let f := fun z : Pos Unit => (z.1,(Sum.inl none : Option Q ⊕ Sigma S))
  have inj : Function.Injective f := by rintro ⟨u,⟨⟩⟩ ⟨v,⟨⟩⟩; simp [f]
  exact (embed (H := run (spineTest B C q) t) (run_bound D t) f inj
    (fun _ _ => Iff.rfl) ([],())).trans ((all_exact _ _ _).trans
      ⟨fun h => funext h,fun h u => congrFun h u⟩)

variable [Fintype G] (ok : ∀ z t, Accept (C z) (q z) t ↔ ExactSide J z t)

include ok in
theorem spine_query (z : Sym G) (t : Board J) :
    Accept (spineTest B C q) (.inr ⟨z,q z⟩) t ↔ ExactSide J z t := by
  let f : Pos (S z) → Pos (Option Q ⊕ Sigma S) := fun x => (x.1,.inr ⟨z,x.2⟩)
  have inj : Function.Injective f := by rintro ⟨x,v⟩ ⟨y,w⟩; simp [f]
  exact (embed (H := run (spineTest B C q) t) (run_bound (C z) t)
    f inj (fun _ _ => Iff.rfl) ([],q z)).trans (ok z t)

include ok in
theorem spine_exact (p : Q) (t : Board J) :
    Accept (spineTest B C q) (.inl (some p)) t ↔
      ∃ z, Spine J z t ∧ B.final (z.foldl B.next p) := by
  let T := spineTest B C q
  constructor
  · rintro ⟨R,h⟩
    by_contra n
    let D := fun (x : Pos Q) => R.dom (x.1,.inl (some x.2)) ∧
      ¬ ∃ z, Spine J z (subtree t x.1) ∧ B.final (z.foldl B.next x.2)
    let E := fun (x : Subtype D) k (y : Subtype D) => k = color K (sink K false) ∧
      R.edge (x.val.1,.inl (some x.val.2)) k (y.val.1,.inl (some y.val.2))
    have step : ∀ x, ∃ k y, E x k y := by
      rintro ⟨⟨u,r⟩,m,bad⟩
      change ¬ ∃ z, Spine J z (subtree t u) ∧ B.final (z.foldl B.next r) at bad
      have l : (run T t).step (u,.inl (some r)) (R.edge (u,.inl (some r))) := R.play _ m
      rcases l with ⟨yes,e,f⟩|⟨head,a,b,c⟩
      · have w : Win (run T t) true (u,.inl none) := by
          apply (one_step (run_bound T t) _).mpr
          exact ⟨e,fun i => ⟨R,R.stay _ _ _ (f i)⟩⟩
        have eq := (stop_exact B C q _).mp ((subtree_exact T t u _).mp w)
        rw [eq] at bad
        exact False.elim (bad ⟨[],.stop,yes⟩)
      · obtain ⟨g,k,side⟩ := (spine_query B C q ok a _).mp ((subtree_exact T t (true::u) _).mp
          ⟨R,R.stay _ _ _ b⟩)
        refine ⟨_,⟨(false::u,B.next r a),R.stay _ _ _ c,?_⟩,rfl,c⟩
        rintro ⟨x,w,v⟩
        have eq : subtree t u = joinAt (pad J) (subtree t (false::u))
            (hub (pad J) g Finset.univ.toList) := by
          have z := (join_rebuild (subtree t u)).symm
          rw [descend_twice,descend_twice] at z
          change subtree t u = joinAt (t u) (subtree t (false::u)) (subtree t (true::u)) at z
          rw [head,side] at z
          exact z
        rw [eq] at bad
        exact bad ⟨a::x,.cons g k w,v⟩
    have init : D ([],p) := by
      refine ⟨h,?_⟩
      change ¬ ∃ z, Spine J z (subtree t []) ∧ B.final (z.foldl B.next p)
      rwa [show subtree t [] = t by funext w; simp [subtree]]
    obtain ⟨u,c,_,path⟩ := chain E ⟨_,init⟩ step
    exact Bool.false_ne_true (good_unique (constant_good false (fun j => (path j).1))
      (R.parity (fun j => ((u j).val.1,.inl (some (u j).val.2))) c (fun j => (path j).2)))
  · rintro ⟨z,r,s⟩
    induction r generalizing p with
    | stop =>
      rw [fork_exact]
      exact Or.inl ⟨s,rfl,fun _ => (stop_exact B C q _).mpr rfl⟩
    | @cons a x t g b _ ih =>
      rw [join_exact]
      exact Or.inr ⟨rfl,a,(spine_query B C q ok _ _).mpr ⟨g,b,rfl⟩,ih _ s⟩

def WordRegular {A : Type} (L : List A → Prop) :=
  ∃ (X : Type) (_ : Fintype X) (B : Reader A X), ∀ x, Reads B x ↔ L x

theorem word_tree_regular (J : Band) {L : List (Sym G) → Prop} (h : WordRegular L) :
    Recognizes (larger J) (wordTree J L) := by
  obtain ⟨Q,fin,B,e⟩ := h
  have sides := side_exact_test (G := G) J
  unfold Recognizes at sides
  choose S fs C q ok using sides
  refine ⟨_,inferInstance,spineTest B C q,.inl (some B.start),fun t => ?_⟩
  rw [spine_exact B C q ok]
  constructor
  · rintro ⟨z,p,m⟩
    exact tree_of_spine p ((e _).mp m)
  · intro w
    obtain ⟨z,l,p⟩ := spine_of_tree w
    exact ⟨z,p,(e _).mpr l⟩

end Index
