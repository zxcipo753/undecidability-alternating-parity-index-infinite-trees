module
public import Index.InkGrammar
public import Index.Promise
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 800000
variable {J K G : Band} {X Y Q A : Type}

variable {Z : Type} (B : Reader Y Z) (R : Y → (Sym X → Prop) → Prop)

def spine (J K : Band) : Test J (Ink K X) (Option Z) where
  delta r a P := match r with
    | none => a = .inl (pad K) ∧ ∀ i, P (i,none,sink J true)
    | some q =>
      (B.final q ∧ a = .inl (pad K) ∧ ∀ i, P (i,none,sink J true)) ∨
      (∃ S b, a = .inr S ∧ R b S ∧ P (true,none,sink J true) ∧
        P (false,some (B.next q b),sink J false))
  mono r _ _ _ h := by
    cases r
    · exact fun e => ⟨e.1,fun i => h _ (e.2 i)⟩
    · exact Or.imp (fun e => ⟨e.1,e.2.1,fun i => h _ (e.2.2 i)⟩)
        (fun ⟨S,b,l,m,u,v⟩ => ⟨S,b,l,m,h _ u,h _ v⟩)

theorem spine_white (J : Band) (t : Page K X) :
    Accept (spine B R J K) none t ↔ t = white K X := by
  let D := everywhere J (fun a : Ink K X => a = .inl (pad K))
  let f := fun z : Pos Unit => (z.1,(none : Option Z))
  have inj : Function.Injective f := by rintro ⟨u,⟨⟩⟩ ⟨v,⟨⟩⟩; simp [f]
  exact (embed (H := run (spine B R J K) t) (run_bound D t) f inj
    (fun _ _ => Iff.rfl) ([],())).trans ((all_exact _ _ _).trans
      ⟨fun h => funext h,fun h u => congrFun h u⟩)

theorem spine_correct (J : Band) (q : Z) (t : Page K X) :
    Accept (spine B R J K) (some q) t ↔
      prints K (fun d => ∃ x, List.Forall₂ R x d ∧ B.final (x.foldl B.next q)) t := by
  let T := spine B R J K
  let L := fun r => prints K (fun d => ∃ x, List.Forall₂ R x d ∧ B.final (x.foldl B.next r))
  constructor
  · rintro ⟨F,h⟩
    by_contra n
    let D := fun x : Pos Z => F.dom (x.1,some x.2) ∧ ¬ L x.2 (subtree t x.1)
    let E := fun (x : Subtype D) k (y : Subtype D) => k = color J (sink J false) ∧
      F.edge (x.val.1,some x.val.2) k (y.val.1,some y.val.2)
    have step : ∀ x, ∃ k y, E x k y := by
      rintro ⟨⟨u,r⟩,m,bad⟩
      have l : (run T t).step (u,some r) (F.edge (u,some r)) := F.play _ m
      rcases l with ⟨yes,e,f⟩|⟨S,a,head,g,b,c⟩
      · have w : Win (run T t) true (u,none) :=
          (one_step (run_bound T t) _).mpr ⟨e,fun i => ⟨F,F.stay _ _ _ (f i)⟩⟩
        have eq := (spine_white B R J _).mp ((subtree_exact T t u _).mp w)
        exact False.elim (bad ⟨[],⟨[],.nil,yes⟩,eq.symm⟩)
      · have side := (spine_white B R J _).mp ((subtree_exact T t (true::u) _).mp
          ⟨F,F.stay _ _ _ b⟩)
        refine ⟨_,⟨(false::u,B.next r a),F.stay _ _ _ c,?_⟩,rfl,c⟩
        rintro ⟨d,⟨x,w,v⟩,z⟩
        refine bad ⟨S::d,⟨a::x,.cons g w,v⟩,?_⟩
        have j := join_rebuild (subtree t u)
        rw [descend_twice,descend_twice] at j
        change joinAt (t u) (subtree t (false::u)) (subtree t (true::u)) = subtree t u at j
        rw [head,side,← z] at j
        exact j
    have init : D ([],q) := by
      refine ⟨h,?_⟩
      change ¬ L q (subtree t [])
      rw [show subtree t [] = t by funext w; simp [subtree]]
      exact n
    obtain ⟨u,c,_,path⟩ := chain E ⟨_,init⟩ step
    exact Bool.false_ne_true (good_unique (constant_good false (fun j => (path j).1))
      (F.parity (fun j => ((u j).val.1,some (u j).val.2)) c (fun j => (path j).2)))
  · rintro ⟨d,⟨x,h,l⟩,rfl⟩
    induction h generalizing q with
    | nil =>
      rw [fork_exact]
      exact Or.inl ⟨l,rfl,fun _ => (spine_white B R J _).mpr rfl⟩
    | @cons a S x d h _ ih =>
      rw [printWord,join_exact]
      exact Or.inr ⟨S,a,rfl,h,(spine_white B R J _).mpr rfl,ih _ l⟩

theorem print_exact [Fintype Z] (J K : Band) (B : Reader (Sym X) Z) :
    Recognizes J (prints K (fun d => ∃ z, Reads B z ∧ d = principal z)) := by
  let rel := fun (a : Sym X) S => S = fun b => orderSym b a
  refine ⟨_,inferInstance,spine B rel J K,some B.start,fun t =>
    (spine_correct B rel J _ t).trans (exists_congr fun d => and_congr (exists_congr fun z => ?_) Iff.rfl)⟩
  have e : List.Forall₂ rel z d ↔ d = principal z := by
    induction z generalizing d with
    | nil => simp [principal]
    | cons a z ih =>
      simp only [List.forall₂_cons_left_iff,ih]
      simp [principal,rel]
  rw [e,and_comm]
  rfl

theorem print_order [Fintype Z] (J K : Band) (B : Reader X Z) :
    OrderedLanguage below J (prints K (fun d => ∃ x, SupportsLower x d ∧ Reads B x)) := by
  let rel := fun i a (S : Sym X → Prop) => S (.inl (i,a))
  let L := fun i => prints K (fun d => ∃ x, List.Forall₂ (rel i) x d ∧ Reads B x)
  have ok (i : Bool) : OrderedLanguage below J (L i) := by
    refine ⟨_,inferInstance,spine B (rel i) J K,some B.start,?_,spine_correct _ _ _ _⟩
    rintro r (a|a) (b|b) h P
    · change a = b at h
      subst b
      exact id
    · exact False.elim h
    · exact False.elim h
    · cases r with
      | none => exact fun p => False.elim (by cases p.1)
      | some q =>
        rintro (⟨_,z,_⟩|⟨S,x,z,m,u,v⟩)
        · contradiction
        · obtain rfl := Sum.inr.inj z
          exact Or.inr ⟨_,x,rfl,h _ m,u,v⟩
  apply ordered_iff (ordered_or (ok false) (ok true))
  intro t
  constructor
  · rintro (⟨d,⟨x,l,r⟩,e⟩|⟨d,⟨x,l,r⟩,e⟩)
    · exact ⟨d,⟨x,⟨false,l⟩,r⟩,e⟩
    · exact ⟨d,⟨x,⟨true,l⟩,r⟩,e⟩
  · rintro ⟨d,⟨x,⟨(_|_),l⟩,r⟩,e⟩
    · exact Or.inl ⟨d,⟨x,l,r⟩,e⟩
    · exact Or.inr ⟨d,⟨x,l,r⟩,e⟩

end Cost
end Index
