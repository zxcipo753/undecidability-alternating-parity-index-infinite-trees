module
public import Index.Enlarged
@[expose] public section
namespace Index
open scoped Classical
variable {J K : Band} {Q A : Type}

def Forms (J : Band) (D : Board J → Prop) (t : Board J) :=
  ∃ x : Term J D, render (tags J) x = t

theorem join_rebuild (t : Tree A) :
    joinAt (t []) (subtree t [false]) (subtree t [true]) = t := by
  funext u
  rw [← List.reverse_reverse u]
  generalize u.reverse = w
  cases w with
  | nil => rfl
  | cons d w => cases d <;> simp [joinAt,subtree]

theorem rebuild_game (t : Board J)
    (s : Tree (Board J)) (mid : ∀ u, t (false::slot u) = pad J)
    (side : ∀ u, subtree t (true::slot u) = s u) :
    encode (termLayout (tags J)) (fun u => (skeleton t u,s u)) = t := by
  let x := encode (termLayout (tags J)) (fun u => (skeleton t u,s u))
  suffices ∀ w u, x (List.reverse w ++ slot u) = t (List.reverse w ++ slot u) by
    funext z
    simpa [slot] using this z.reverse []
  intro w
  induction w using List.twoStepInduction with
  | nil => exact fun u => encode_head _ _ _
  | singleton d =>
    intro u
    cases d
    · exact (encode_mid _ _ u).trans (mid u).symm
    · exact congrFun ((encode_side (termLayout (tags J)) (fun u => (skeleton t u,s u)) u).trans
        (side u).symm) []
  | cons_cons d i w ih _ =>
    intro u
    cases d
    · simpa [slot] using ih (i::u)
    · have e := congrFun ((encode_side (termLayout (tags J)) (fun u => (skeleton t u,s u)) u).trans
        (side u).symm) (i::w).reverse
      simpa [subtree] using e

abbrev GrammarState (Q : Type) := Bool ⊕ (Bool ⊕ Q)
def topQ : GrammarState Q := .inl false
def gameQ : GrammarState Q := .inl true
def midQ : GrammarState Q := .inr (.inl false)
def padQ : GrammarState Q := .inr (.inl true)

def grammar (a : Pair K true) (B : Test K (Letter J) Q) (p : Q) :
    Test K (Letter J) (GrammarState Q) where
  delta r x P := match r with
    | .inl false =>
      P (true,padQ,a.low) ∧
      ((x = (tags J).leaf ∧ P (false,.inr (.inr p),a.low)) ∨
       (x = (tags J).neg ∧ P (false,topQ,a.high)) ∨
       ∃ b, x = (tags J).game b ∧ P (false,gameQ,a.low))
    | .inl true => P (true,topQ,a.high) ∧ P (false,midQ,a.low)
    | .inr (.inl false) => x = pad J ∧ ∀ i, P (i,gameQ,a.low)
    | .inr (.inl true) => x = pad J ∧ ∀ i, P (i,padQ,a.low)
    | .inr (.inr q) => B.delta q x (fun z => P (z.1,.inr (.inr z.2.1),z.2.2))
  mono r x _ _ h := by
    rcases r with (_|_) | ((_|_)|q)
    · rintro ⟨k,⟨u,e⟩|⟨u,e⟩|⟨b,u,e⟩⟩
      · exact ⟨h _ k,Or.inl ⟨u,h _ e⟩⟩
      · exact ⟨h _ k,Or.inr (Or.inl ⟨u,h _ e⟩)⟩
      · exact ⟨h _ k,Or.inr (Or.inr ⟨b,u,h _ e⟩)⟩
    · exact fun e => ⟨h _ e.1,h _ e.2⟩
    · exact fun e => ⟨e.1,fun i => h _ (e.2 i)⟩
    · exact fun e => ⟨e.1,fun i => h _ (e.2 i)⟩
    · exact B.mono _ _ _ _ (fun _ => h _)

variable (a : Pair K true) (B : Test K (Letter J) Q) (p : Q)

theorem grammar_leaf (t : Board J) :
    Accept (grammar a B p) (.inr (.inr p)) t ↔ Accept B p t :=
  embed (run_bound B t) (fun x => (x.1,Sum.inr (Sum.inr x.2)))
    (by rintro ⟨u,v⟩ ⟨y,z⟩; simp) (fun _ _ => Iff.rfl) ([],p)

theorem grammar_pad (t : Board J) :
    Accept (grammar a B p) padQ t ↔ t = fun _ => pad J := by
  constructor
  · rintro ⟨R,h⟩
    have d : ∀ u, R.dom (u,padQ) := by
      intro u
      induction u with
      | nil => exact h
      | cons i u ih =>
        have m : (run (grammar a B p) t).step (u,padQ) (R.edge (u,padQ)) := R.play _ ih
        exact R.stay _ _ _ (m.2 i)
    funext u
    have m : (run (grammar a B p) t).step (u,padQ) (R.edge (u,padQ)) := R.play _ (d u)
    exact m.1
  · rintro rfl
    refine ⟨⟨fun x => x.2 = padQ,fun _ k z => k = color K a.low ∧ z.2 = padQ,
      ?_,fun _ _ _ e => e.2,?_⟩,rfl⟩
    · rintro ⟨u,r⟩ m
      change r = padQ at m
      subst r
      exact ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩
    · intro u c path
      exact ⟨_,⟨⟨0,fun i _ => (path i).1.le⟩,fun i => ⟨i,le_rfl,(path i).1⟩⟩,a.sign⟩

theorem grammar_game (g : Board (up J)) (s : Tree (Board J))
    (ok : ∀ u, Accept (grammar a B p) topQ (s u)) :
    Accept (grammar a B p) gameQ (encode (termLayout (tags J)) (fun u => (g u,s u))) := by
  rw [← collapse_exact]
  let T := collapse (grammar a B p) (termLayout (tags J))
  let t := fun u => (g u,s u)
  change Win (run T t) true ([],gameQ)
  refine ⟨⟨fun x => x.2 = gameQ,fun _ k z => k = color K a.low ∧ z.2 = gameQ,
    ?_,fun _ _ _ e => e.2,?_⟩,rfl⟩
  · rintro ⟨u,r⟩ m
    change r = gameQ at m
    subst r
    exact ⟨ok u,rfl,fun _ => ⟨congrArg (color K) (max_self a.low),rfl⟩⟩
  · intro u c path
    exact ⟨_,⟨⟨0,fun i _ => (path i).1.le⟩,fun i => ⟨i,le_rfl,(path i).1⟩⟩,a.sign⟩

theorem grammar_intro {D : Board J → Prop} (ok : ∀ t, Accept B p t ↔ D t) (x : Term J D) :
    Accept (grammar a B p) topQ (render (tags J) x) := by
  have padOK := (grammar_pad a B p _).mpr rfl
  induction x with
  | leaf t =>
    rw [render,header,join_exact]
    exact ⟨padOK,Or.inl ⟨rfl,(grammar_leaf a B p _).mpr ((ok _).mpr t.property)⟩⟩
  | neg x ih =>
    rw [render,header,join_exact]
    exact ⟨padOK,Or.inr (Or.inl ⟨rfl,ih⟩)⟩
  | call b g s ih =>
    rw [render,header,join_exact]
    exact ⟨padOK,Or.inr (Or.inr ⟨b,rfl,grammar_game a B p g _ ih⟩)⟩

end Index
