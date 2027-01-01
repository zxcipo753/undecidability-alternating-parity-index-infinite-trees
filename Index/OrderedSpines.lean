module
public import Index.WordPlans
@[expose] public section
namespace Index
namespace Compile
open scoped Classical
variable {A G Q : Type} {J K : Band}

-- Use a duplicate-free, computable list for the marker positions.
def places (A : Type) [Listable A] : List A :=
  letI := (listing A).eq
  (listing A).states.dedup

theorem mem_places [Listable A] (a : A) : a ∈ places A := by
  let _ := (listing A).eq
  simp [places,(listing A).all]

theorem clean_places [Listable A] : (places A).Nodup := by
  let _ := (listing A).eq
  exact List.nodup_dedup _

variable [Listable G]
inductive Spine (J : Band) : List (Sym G) → Board J → Prop where
  | stop : Spine J [] (fun _ => (false,base J))
  | cons {z : Sym G} {zs : List (Sym G)} {t : Board J} (g : Sym G → Board J)
      (bits : ∀ a, W (g a) ↔ orderSym a z) (tail : Spine J zs t) :
      Spine J (z::zs) (joinAt (pad J) t (hub (pad J) g (places (Sym G))))

def wordTree (J : Band) (L : List (Sym G) → Prop) (t : Board J) :=
  ∃ z, L z ∧ Spine J z t

noncomputable def blockSide (l h : Board J) (z : Sym G) :=
  hub (pad J) (fun a => if orderSym a z then h else l) (places (Sym G))

noncomputable def word (l h : Board J) (z : List (Sym G)) :=
  z.foldr (fun a t => joinAt (pad J) t (blockSide l h a)) (fun _ => (false,base J))
theorem words_ok {l h : Board J} (lose : ¬ W l) (win : W h) {L : List (Sym G) → Prop}
    {z : List (Sym G)} (hz : L z) : wordTree J L (word l h z) := by
  refine ⟨z,hz,?_⟩
  clear hz L
  induction z with
  | nil => exact .stop
  | cons z zs ih =>
    apply Spine.cons _ _ ih
    intro a
    split <;> simp_all

theorem word_mono {l h : Board J} (B : Machine J Q) (pair : VectorLE B l h)
    {x y : List (Sym G)} (m : List.Forall₂ orderSym x y) :
    VectorLE B (word l h x) (word l h y) := by
  induction m with
  | nil => exact fun _ => id
  | @cons x y xs ys e _ ih =>
    have inc : ∀ a, orderSym a x → orderSym a y := by
      intro a p
      rcases p with rfl|⟨i,j,rfl,zz⟩
      · exact e
      · rcases e with rfl|⟨_,_,_,z|z⟩
        · exact Or.inr ⟨_,_,rfl,zz⟩
        · contradiction
        · contradiction
    have r : VectorLE B (blockSide l h x) (blockSide l h y) := by
      apply hub_mono
      intro a q
      by_cases u : orderSym a x
      · simp [u,inc a u]
      · simp only [ite_eq_right u]
        split
        · exact pair q
        · exact id
    intro q
    change Accept B q (joinAt _ (word l h xs) (blockSide l h x)) →
      Accept B q (joinAt _ (word l h ys) (blockSide l h y))
    rw [join_exact,join_exact]
    apply B.mono
    intro z
    split
    · exact r _
    · exact ih _



noncomputable def forwardReader (B : Machine J Q) (q : Q) (l h : Board J) :
    Reader G ((Q → Prop) → Prop) where
  start v := v q
  next P a v := P (fun r => B.delta r (pad J) (fun z =>
    if z.1 then Accept B z.2.1 (blockSide l h (.inl (false,a))) else v z.2.1))
  final P := P (fun r => Accept B r (fun _ => (false,base J)))

theorem forward_exact (B : Machine J Q) (q : Q) (l h : Board J) (x : List G) :
    Reads (forwardReader B q l h) x ↔ Accept B q (word l h (tagWord false x)) := by
  let R := forwardReader (G := G) B q l h
  suffices ∀ P, R.final (x.foldl R.next P) ↔
      P (fun r => Accept B r (word l h (tagWord false x))) from this R.start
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

theorem extract_invariant [Fintype G] {W S T : List G → Prop} {R : List G → List G → Prop}
    (len : ∀ x y, R x y → x.length = y.length) (legalT : ∀ x, T x → W x)
    (part : Partition J (wordTree J (Legal W R)) (wordTree J (Tagged S)) (wordTree J (Tagged T))) :
    ∃ (Y : Type) (_ : Fintype Y) (B : Reader G Y), Invariant W S T R (Reads B) := by
  classical
  obtain ⟨C,h,s,t,d⟩ := part
  unfold Recognizes at h
  choose Y fin B q e using h
  obtain ⟨l,u,lose,win,pair⟩ := simultaneous B
  let P := fun z : List (Sym G) => C true (word l u z)
  have agree : ∀ x y, Legal W R x → Legal W R y → List.Forall₂ orderSym x y → (P x ↔ P y) := by
    intro x y a b m
    have inc : ∀ i, C i (word l u x) → C i (word l u y) :=
      fun i p => (e i _).mp (word_mono (B i) (pair i) m (q i) ((e i _).mpr p))
    exact ⟨inc true,fun p => (d _ (words_ok lose win a)).mpr
      (fun r => (d _ (words_ok lose win b)).mp p (inc false r))⟩
  have labels : ∀ z, Tagged T z → ¬ P z := by
    intro z lz
    have v := t _ (words_ok lose win lz)
    have sub : Legal W R z := by
      obtain ⟨i,x,p,rfl⟩ := lz
      exact Or.inl ⟨i,x,legalT _ p,rfl⟩
    exact fun w => (d _ (words_ok lose win sub)).mp w v
  have inv := edges_identify len P agree (S := S) (fun _ a => s _ (words_ok lose win a)) labels
  let F := forwardReader (G := G) (B true) (q true) l u
  have eq : Reads F = fun x => P (tagWord false x) := by
    funext x
    exact propext ((forward_exact _ _ _ _ _).trans (e true _))
  exact ⟨_,inferInstance,F,eq.symm ▸ inv⟩
variable {S : G → Type}
inductive FitsSpine (i : Bool) : List G → Board J → Prop where
  | stop {t : Board J} (endBit : (t []).1 = false) : FitsSpine i [] t
  | cons {a : G} {x : List G} {t : Board J} (more : (t []).1 = true)
      (bit : W (probe (.inl (i,a) : Sym G) (places (Sym G)) (subtree t [true])))
      (next : FitsSpine i x (subtree t [false])) : FitsSpine i (a::x) t

variable {S : G → Type} (B : Reader G Q) (C : ∀ a, Machine J (S a)) (q : ∀ a, S a) (i : Bool)
    (e : ∀ a t, Accept (C a) (q a) t ↔ W (probe (.inl (i,a) : Sym G) (places (Sym G)) t))

include e in
theorem query_lower (a : G) (t : Board J) :
    Accept (lowerTest B C q) (.inr ⟨a,q a⟩) t ↔
      W (probe (.inl (i,a) : Sym G) (places (Sym G)) t) := by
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

theorem above_test [Fintype G] [Fintype Q] (J : Band) : Recognizes J (Above (J := J) (Reads B)) := by
  have each : ∀ k, Recognizes J (fun t : Board J => ∃ x, FitsSpine k x t ∧ Reads B x) := by
    intro k
    have a := fun x : G => probe_test J (.inl (k,x) : Sym G) (places (Sym G))
    unfold Recognizes at a
    choose S fin C q h using a
    exact ⟨_,inferInstance,lowerTest B C q,.inl B.start,search_all B C q k h B.start⟩
  exact iff_language (union_test (each false) (each true)) (fun t => by simp only [Above,Bool.exists_bool])

theorem above_exact (B : Reader G Q) {z : List (Sym G)} {t : Board J} (p : Spine J z t) :
    Above (Reads B) t ↔ ∃ x, BelowWord x z ∧ Reads B x := by
  have same : ∀ i x, FitsSpine i x t ↔ List.Forall₂ (ExtendsTag i) x z := by
    intro i x
    induction p generalizing x with
    | stop =>
      constructor
      · intro e
        cases e with
        | stop => exact .nil
        | cons h _ _ => contradiction
      · intro e; cases e; exact .stop rfl
    | @cons a z t g bits _ ih =>
      constructor
      · intro e
        cases e with
        | stop h => contradiction
        | cons _ b w =>
          rw [join_children,ite_eq_left rfl,probe_hub _ _ _ _ (mem_places _)] at b
          rw [join_children,ite_eq_right Bool.false_ne_true] at w
          exact .cons ((bits _).mp b) ((ih _).mp w)
      · intro e
        cases e with
        | cons b w =>
          apply FitsSpine.cons rfl
          · rw [join_children,ite_eq_left rfl,probe_hub _ _ _ _ (mem_places _)]
            exact (bits _).mpr b
          · rw [join_children,ite_eq_right Bool.false_ne_true]
            exact (ih _).mpr w
  unfold Above BelowWord
  simp only [same]
  exact ⟨fun ⟨i,x,u,v⟩ => ⟨x,⟨i,u⟩,v⟩,fun ⟨x,⟨i,u⟩,v⟩ => ⟨i,x,u,v⟩⟩

end Compile
end Index
