module
public import Index.Invariant
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {Q G : Type} [Fintype G]

inductive Spine (J : Band) : List (Sym G) → Board J → Prop where
  | stop : Spine J [] (fun _ => (false,base J))
  | cons {z : Sym G} {zs : List (Sym G)} {t : Board J} (g : Sym G → Board J)
      (bits : ∀ a, W (g a) ↔ orderSym a z) (tail : Spine J zs t) :
      Spine J (z::zs) (joinAt (pad J) t (hub (pad J) g Finset.univ.toList))

theorem spine_of_tree {L : List (Sym G) → Prop} {t : Board J} (h : wordTree J L t) :
    ∃ z, L z ∧ Spine J z t := by
  obtain ⟨z,g,l,b,rfl⟩ := h
  refine ⟨z,l,?_⟩
  clear l
  induction z generalizing g with
  | nil => exact .stop
  | cons x z ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.foldr_cons,List.foldr_map]
    exact .cons (g 0) (b 0 (by simp)) (ih (fun i => g (i+1)) (fun i p => b (i+1)
      (by simpa using p)))

variable {S : G → Type}

def lowerTest (B : Reader G Q) (C : ∀ a, Machine J (S a)) (q : ∀ a, S a) :
    Machine J (Q ⊕ Sigma S) where
  delta r s P := match r with
    | .inl p => if s.1 then ∃ a, P (true,.inr ⟨a,q a⟩,base J) ∧
        P (false,.inl (B.next p a),sink J false) else B.final p
    | .inr y => (C y.1).delta y.2 s (fun w => P (w.1,.inr ⟨y.1,w.2.1⟩,w.2.2))
  mono r s _ _ m := by
    cases r with
    | inl p =>
      cases s.1 <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      · exact id
      · exact fun ⟨a,u,v⟩ => ⟨a,m _ u,m _ v⟩
    | inr y => exact (C y.1).mono _ _ _ _ (fun _ => m _)

def ExtendsTag (i : Bool) (a : G) (z : Sym G) := orderSym (.inl (i,a)) z

theorem lower_exact (B : Reader G Q) (C : ∀ a, Machine J (S a)) (q : ∀ a, S a) (i : Bool)
    (e : ∀ a t, Accept (C a) (q a) t ↔
      W (probe (.inl (i,a) : Sym G) Finset.univ.toList t))
    {z : List (Sym G)} {t : Board J} (h : Spine J z t) (p : Q) :
    Accept (lowerTest B C q) (.inl p) t ↔
      ∃ x, List.Forall₂ (ExtendsTag i) x z ∧ B.final (x.foldl B.next p) := by
  induction h generalizing p with
  | stop =>
    unfold Accept
    rw [one_step (run_bound _ _)]
    change B.final p ↔ _
    simp
  | @cons z zs t g bits tail ih =>
    let u := hub (pad J) g Finset.univ.toList
    have query : ∀ a, Accept (lowerTest B C q) (.inr ⟨a,q a⟩) u ↔ ExtendsTag i a z := by
      intro a
      let f : Pos (S a) → Pos (Q ⊕ Sigma S) := fun x => (x.1,.inr ⟨a,x.2⟩)
      have inj : Function.Injective f := by rintro ⟨x,v⟩ ⟨y,w⟩; simp [f]
      refine (embed (H := run (lowerTest B C q) u) (run_bound (C a) u)
        f inj (fun _ _ => Iff.rfl) ([],q a)).trans ((e a u).trans ?_)
      unfold u
      rw [probe_hub _ _ _ _ (by simp)]
      exact bits _
    rw [join_exact]
    change (∃ a, Accept (lowerTest B C q) (.inr ⟨a,q a⟩) u ∧
      Accept (lowerTest B C q) (.inl (B.next p a)) t) ↔ _
    simp only [query,ih,List.forall₂_cons_right_iff]
    constructor
    · rintro ⟨a,m,x,n,v⟩
      exact ⟨a::x,⟨a,x,m,n,rfl⟩,v⟩
    · rintro ⟨_,⟨a,x,m,n,rfl⟩,v⟩
      exact ⟨a,m,x,n,v⟩

theorem lower_language [Fintype Q] (J : Band) (B : Reader G Q) (i : Bool) :
    ∃ L : Board J → Prop, Recognizes J L ∧
    ∀ z t, Spine J z t → (L t ↔ ∃ x, List.Forall₂ (ExtendsTag i) x z ∧ Reads B x) := by
  have tests := fun a : G => probe_test J (.inl (i,a) : Sym G) Finset.univ.toList
  unfold Recognizes at tests
  choose S fin C q e using tests
  let T := lowerTest B C q
  exact ⟨Accept T (.inl B.start),⟨_,inferInstance,T,_,fun _ => Iff.rfl⟩,
    fun _ _ h => lower_exact B C q i e h B.start⟩

end Index
