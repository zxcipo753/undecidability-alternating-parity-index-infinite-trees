module
public import Index.Signed
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {A Q G : Type} [Fintype G]

theorem fork_exact (B : Test J A Q) (p : Q) (t : Tree A) :
    Accept B p t ↔ B.delta p (t []) (fun z => Accept B z.2.1 (subtree t [z.1])) := by
  unfold Accept
  rw [one_step (run_bound _ _)]
  apply iff_of_eq
  apply congrArg (B.delta p (t []))
  funext z
  exact propext (subtree_exact B t [z.1] z.2.1)

theorem descend_twice (t : Tree A) (u v : Addr) :
    subtree (subtree t u) v = subtree t (v ++ u) := by
  funext w
  simp [subtree]

inductive FitsSpine (i : Bool) : List G → Board J → Prop where
  | stop {t : Board J} (endBit : (t []).1 = false) : FitsSpine i [] t
  | cons {a : G} {x : List G} {t : Board J} (more : (t []).1 = true)
      (bit : W (probe (.inl (i,a) : Sym G) Finset.univ.toList (subtree t [true])))
      (next : FitsSpine i x (subtree t [false])) : FitsSpine i (a::x) t

variable {S : G → Type} (B : Reader G Q) (C : ∀ a, Machine J (S a)) (q : ∀ a, S a) (i : Bool)
    (e : ∀ a t, Accept (C a) (q a) t ↔ W (probe (.inl (i,a) : Sym G) Finset.univ.toList t))

include e in
theorem query_lower (a : G) (t : Board J) :
    Accept (lowerTest B C q) (.inr ⟨a,q a⟩) t ↔
      W (probe (.inl (i,a) : Sym G) Finset.univ.toList t) := by
  let f : Pos (S a) → Pos (Q ⊕ Sigma S) := fun x => (x.1,.inr ⟨a,x.2⟩)
  have inj : Function.Injective f := by rintro ⟨x,v⟩ ⟨y,w⟩; simp [f]
  exact (embed (H := run (lowerTest B C q) t) (run_bound (C a) t)
    f inj (fun _ _ => Iff.rfl) ([],q a)).trans (e a t)

include e in
theorem search_all (p : Q) (t : Board J) :
    Accept (lowerTest B C q) (.inl p) t ↔
      ∃ x, FitsSpine i x t ∧ B.final (x.foldl B.next p) := by
  let T := lowerTest B C q
  constructor
  · rintro ⟨R,h⟩
    by_contra n
    let D := fun (z : Pos Q) => R.dom (z.1,.inl z.2) ∧
      ¬ ∃ x, FitsSpine i x (subtree t z.1) ∧ B.final (x.foldl B.next z.2)
    let E := fun (x : Subtype D) k (y : Subtype D) => k = color J (sink J false) ∧
      R.edge (x.val.1,.inl x.val.2) k (y.val.1,.inl y.val.2)
    have step : ∀ x, ∃ k y, E x k y := by
      rintro ⟨⟨u,r⟩,m,bad⟩
      have l := R.play _ m
      change (if (t u).1 then ∃ a,
        R.edge (u,.inl r) (color J (base J)) (true::u,.inr ⟨a,q a⟩) ∧
        R.edge (u,.inl r) (color J (sink J false)) (false::u,.inl (B.next r a))
        else B.final r) at l
      cases z : (t u).1 with
      | false =>
        rw [z,ite_eq_right Bool.false_ne_true] at l
        exact False.elim (bad ⟨[],.stop z,l⟩)
      | true =>
        rw [z,ite_eq_left rfl] at l
        obtain ⟨a,b,c⟩ := l
        have bit := (query_lower B C q i e a _).mp ((subtree_exact T t (true::u) _).mp
          ⟨R,R.stay _ _ _ b⟩)
        refine ⟨_,⟨(false::u,B.next r a),R.stay _ _ _ c,?_⟩,rfl,c⟩
        rintro ⟨x,g,k⟩
        exact bad ⟨a::x,.cons z (by rw [descend_twice]; exact bit)
          (by rw [descend_twice]; exact g),k⟩
    have init : D ([],p) := ⟨h,by change ¬ ∃ x, FitsSpine i x (subtree t []) ∧ B.final (x.foldl B.next p); rw [show subtree t [] = t by funext w; simp [subtree]]; exact n⟩
    obtain ⟨u,c,_,path⟩ := chain E ⟨_,init⟩ step
    exact Bool.false_ne_true (good_unique (constant_good false (fun j => (path j).1))
      (R.parity (fun j => ((u j).val.1,.inl (u j).val.2)) c (fun j => (path j).2)))
  · rintro ⟨x,r,s⟩
    induction r generalizing p with
    | stop h =>
      rw [fork_exact]
      simp only [lowerTest,h,Bool.false_eq_true,ite_false]
      exact s
    | @cons a x t more bit _ ih =>
      rw [fork_exact]
      simp only [lowerTest,more,ite_true]
      exact ⟨a,(query_lower B C q i e a _).mpr bit,ih _ s⟩

def Above (P : List G → Prop) (t : Board J) :=
  ∃ i x, FitsSpine i x t ∧ P x

theorem above_test [Fintype Q] (J : Band) : Recognizes J (Above (J := J) (Reads B)) := by
  have each : ∀ k, Recognizes J (fun t : Board J => ∃ x, FitsSpine k x t ∧ Reads B x) := by
    intro k
    have a := fun x : G => probe_test J (.inl (k,x) : Sym G) Finset.univ.toList
    unfold Recognizes at a
    choose S fin C q h using a
    exact ⟨_,inferInstance,lowerTest B C q,.inl B.start,search_all B C q k h B.start⟩
  exact iff_language (union_test (each false) (each true)) (fun t => by simp only [Above,Bool.exists_bool])

theorem above_exact {z : List (Sym G)} {t : Board J} (p : Spine J z t) :
    Above (Reads B) t ↔ ∃ x, BelowWord x z ∧ Reads B x := by
  have same : ∀ k, (∃ x, FitsSpine k x t ∧ Reads B x) ↔
      ∃ x, List.Forall₂ (ExtendsTag k) x z ∧ Reads B x := by
    intro k
    have a := fun x : G => probe_test J (.inl (k,x) : Sym G) Finset.univ.toList
    unfold Recognizes at a
    choose S fin C q h using a
    exact (search_all B C q k h B.start t).symm.trans (lower_exact B C q k h p B.start)
  unfold Above
  simp only [same,BelowWord]
  exact ⟨fun ⟨k,x,r,u⟩ => ⟨x,⟨k,r⟩,u⟩,fun ⟨x,⟨k,r⟩,u⟩ => ⟨k,x,r,u⟩⟩

end Index
