module
public import Index.PrintedWords
public import Index.Validity
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 800000
variable {J K : Band} {Q X : Type}

def castGame (x : Ink J X) : Letter (up J) :=
  match x with
  | .inl b => b
  | .inr _ => pad J
def blankInk (J : Band) (X : Type) : Ink J X := .inl (pad J)

def Layouts (J : Band) (D : Page J X → Prop) (t : Page J X) :=
  ∃ x : Term J D, render (stamps J X) x = t

theorem rebuild_game (t : Page J X)
    (s : Tree (Page J X)) (mid : ∀ u, t (false::slot u) = blankInk J X)
    (heads : ∀ u, t (slot u) = Sum.inl (castGame (t (slot u))))
    (side : ∀ u, subtree t (true::slot u) = s u) :
    encode (termLayout (stamps J X)) (fun u => (castGame (t (slot u)),s u)) = t := by
  let x := encode (termLayout (stamps J X)) (fun u => (castGame (t (slot u)),s u))
  suffices ∀ w u, x (List.reverse w ++ slot u) = t (List.reverse w ++ slot u) by
    funext z
    simpa [slot] using this z.reverse []
  intro w
  induction w using List.twoStepInduction with
  | nil => exact fun u => (encode_head _ _ _).trans (heads u).symm
  | singleton d =>
    intro u
    cases d
    · exact (encode_mid _ _ u).trans (mid u).symm
    · exact congrFun ((encode_side (termLayout (stamps J X)) (fun u => (castGame (t (slot u)),s u)) u).trans
        (side u).symm) []
  | cons_cons d i w ih _ =>
    intro u
    cases d
    · simpa [slot] using ih (i::u)
    · have e := congrFun ((encode_side (termLayout (stamps J X)) (fun u => (castGame (t (slot u)),s u)) u).trans
        (side u).symm) (i::w).reverse
      simpa [subtree] using e

def grammar (a : Pair K true) (B : Test K (Ink J X) Q) (p : Q) :
    Test K (Ink J X) (GrammarState Q) where
  delta r x P := match r with
    | .inl false =>
      P (true,padQ,a.low) ∧
      ((x = (stamps J X).leaf ∧ P (false,.inr (.inr p),a.low)) ∨
       (x = (stamps J X).neg ∧ P (false,topQ,a.high)) ∨
       ∃ b, x = (stamps J X).game b ∧ P (false,gameQ,a.low))
    | .inl true => P (true,topQ,a.high) ∧ P (false,midQ,a.low) ∧ x = Sum.inl (castGame x)
    | .inr (.inl false) => x = blankInk J X ∧ ∀ i, P (i,gameQ,a.low)
    | .inr (.inl true) => x = blankInk J X ∧ ∀ i, P (i,padQ,a.low)
    | .inr (.inr q) => B.delta q x (fun z => P (z.1,.inr (.inr z.2.1),z.2.2))
  mono r x _ _ h := by
    rcases r with (_|_) | ((_|_)|q)
    · rintro ⟨k,⟨u,e⟩|⟨u,e⟩|⟨b,u,e⟩⟩
      · exact ⟨h _ k,Or.inl ⟨u,h _ e⟩⟩
      · exact ⟨h _ k,Or.inr (Or.inl ⟨u,h _ e⟩)⟩
      · exact ⟨h _ k,Or.inr (Or.inr ⟨b,u,h _ e⟩)⟩
    · exact fun e => ⟨h _ e.1,h _ e.2.1,e.2.2⟩
    · exact fun e => ⟨e.1,fun i => h _ (e.2 i)⟩
    · exact fun e => ⟨e.1,fun i => h _ (e.2 i)⟩
    · exact B.mono _ _ _ _ (fun _ => h _)

variable (a : Pair K true) (B : Test K (Ink J X) Q) (p : Q)

theorem grammar_leaf (t : Page J X) :
    Accept (grammar a B p) (.inr (.inr p)) t ↔ Accept B p t :=
  embed (run_bound B t) (fun x => (x.1,Sum.inr (Sum.inr x.2)))
    (by rintro ⟨u,v⟩ ⟨y,z⟩; simp) (fun _ _ => Iff.rfl) ([],p)

theorem grammar_pad (t : Page J X) :
    Accept (grammar a B p) padQ t ↔ t = fun _ => blankInk J X := by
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

theorem grammar_game (g : Board (up J)) (s : Tree (Page J X))
    (ok : ∀ u, Accept (grammar a B p) topQ (s u)) :
    Accept (grammar a B p) gameQ (encode (termLayout (stamps J X)) (fun u => (g u,s u))) := by
  rw [← collapse_exact]
  let T := collapse (grammar a B p) (termLayout (stamps J X))
  let t := fun u => (g u,s u)
  change Win (run T t) true ([],gameQ)
  refine ⟨⟨fun x => x.2 = gameQ,fun _ k z => k = color K a.low ∧ z.2 = gameQ,
    ?_,fun _ _ _ e => e.2,?_⟩,rfl⟩
  · rintro ⟨u,r⟩ m
    change r = gameQ at m
    subst r
    exact ⟨ok u,⟨rfl,fun _ => ⟨congrArg (color K) (max_self a.low),rfl⟩⟩,rfl⟩
  · intro u c path
    exact ⟨_,⟨⟨0,fun i _ => (path i).1.le⟩,fun i => ⟨i,le_rfl,(path i).1⟩⟩,a.sign⟩

theorem grammar_intro {D : Page J X → Prop} (ok : ∀ t, Accept B p t ↔ D t) (x : Term J D) :
    Accept (grammar a B p) topQ (render (stamps J X) x) := by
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

variable {a : Pair K true} {B : Test K (Ink J X) Q} {p : Q} {t : Page J X}

theorem grammar_route (R : Region (run (grammar a B p) t) true) {w : Addr}
    (start : R.dom (w,gameQ)) (u : Addr) :
    t (slot u ++ w) = Sum.inl (castGame (t (slot u ++ w))) ∧
    t (false::slot u ++ w) = blankInk J X ∧ R.dom (true::slot u ++ w,topQ) ∧
      Route R.edge (w,gameQ) (color K a.high) (true::slot u ++ w,topQ) := by
  have aux : ∀ v z : Addr, R.dom (z,gameQ) →
      t (slot v.reverse ++ z) = Sum.inl (castGame (t (slot v.reverse ++ z))) ∧
      t (false::slot v.reverse ++ z) = blankInk J X ∧ R.dom (true::slot v.reverse ++ z,topQ) ∧
        Route R.edge (z,gameQ) (color K a.high) (true::slot v.reverse ++ z,topQ) := by
    intro v
    induction v with
    | nil =>
      intro z m
      have h : (run (grammar a B p) t).step (z,gameQ) (R.edge (z,gameQ)) := R.play _ m
      have k : (run (grammar a B p) t).step (false::z,midQ) (R.edge (false::z,midQ)) :=
        R.play _ (R.stay _ _ _ h.2.1)
      exact ⟨h.2.2,k.1,R.stay _ _ _ h.1,one h.1⟩
    | cons i v ih =>
      intro z m
      have h : (run (grammar a B p) t).step (z,gameQ) (R.edge (z,gameQ)) := R.play _ m
      have k : (run (grammar a B p) t).step (false::z,midQ) (R.edge (false::z,midQ)) :=
        R.play _ (R.stay _ _ _ h.2.1)
      obtain ⟨x,l,d,r⟩ := ih (i::false::z) (R.stay _ _ _ (k.2 i))
      simp only [List.reverse_cons,slot_append,List.append_assoc,slot,List.cons_append,List.nil_append]
      exact ⟨x,l,d,prepend h.2.1 (prepend (k.2 i) r a.lt.le) a.lt.le⟩
  simpa only [List.reverse_reverse] using aux u.reverse w start

theorem grammar_elim {D : Page J X → Prop} (ok : ∀ x, Accept B p x ↔ D x)
    (odd : EvenP (color K a.high) = false) (h : Accept (grammar a B p) topQ t) :
    Layouts J D t := by
  classical
  obtain ⟨R,m⟩ := h
  by_contra no
  let Bad := fun u => R.dom (u,topQ) ∧ ¬ Layouts J D (subtree t u)
  let E := fun (x : Subtype Bad) k (y : Subtype Bad) =>
    k = color K a.high ∧ Route R.edge (x.val,topQ) k (y.val,topQ)
  have step : ∀ x, ∃ k y, E x k y := by
    rintro ⟨u,d,bad⟩
    have z : (run (grammar a B p) t).step (u,topQ) (R.edge (u,topQ)) := R.play _ d
    have right := (grammar_pad a B p _).mp ((subtree_exact _ t (true::u) _).mp
      ⟨R,R.stay _ _ _ z.1⟩)
    have frame : subtree t u = header (stamps J X) (t u) (subtree t (false::u)) := by
      have b := (join_rebuild (subtree t u)).symm
      rw [descend_twice,descend_twice] at b
      change subtree t u = joinAt (t u) (subtree t (false::u)) (subtree t (true::u)) at b
      rw [right] at b
      exact b
    rcases z.2 with ⟨tag,e⟩|⟨tag,e⟩|⟨b,tag,e⟩
    · have leaf := (ok _).mp ((grammar_leaf a B p _).mp ((subtree_exact _ t (false::u) _).mp
        ⟨R,R.stay _ _ _ e⟩))
      rw [tag] at frame
      exact False.elim (bad ⟨.leaf ⟨_,leaf⟩,frame.symm⟩)
    · have next : Bad (false::u) := by
        refine ⟨R.stay _ _ _ e,?_⟩
        rintro ⟨x,l⟩
        rw [tag,← l] at frame
        exact bad ⟨.neg x,frame.symm⟩
      exact ⟨_,⟨_,next⟩,rfl,one e⟩
    · let w := false::u
      have all := fun v => grammar_route R (w := w) (R.stay _ _ _ e) v
      by_cases l : ∀ v, Layouts J D (subtree t (true::slot v ++ w))
      · unfold Layouts at l
        choose f hf using l
        have recov := rebuild_game (subtree t w) (fun v => render (stamps J X) (f v))
          (fun v => (all v).2.1) (fun v => (all v).1) (fun v => by rw [descend_twice,hf])
        rw [tag] at frame
        exact False.elim (bad ⟨.call b (fun u => castGame (subtree t w (slot u))) f,
          by rw [render,recov]; exact frame.symm⟩)
      · obtain ⟨v,n⟩ := not_forall.mp l
        obtain ⟨_,_,dom,path⟩ := all v
        exact ⟨_,⟨_,dom,n⟩,rfl,prepend e path a.lt.le⟩
  have init : Bad [] := ⟨m,by rw [show subtree t [] = t by funext v; simp [subtree]]; exact no⟩
  obtain ⟨x,c,_,path⟩ := chain E ⟨[],init⟩ step
  have yes := route_parity R.parity (fun i => ((x i).val,topQ)) c (fun i => (path i).2)
  have lost : Good false c :=
    ⟨_,⟨⟨0,fun i _ => (path i).1.le⟩,fun i => ⟨i,le_rfl,(path i).1⟩⟩,odd⟩
  exact Bool.false_ne_true (good_unique lost yes)

theorem ink_forms_test (width : 3 ≤ K.width) {D : Page J X → Prop} (test : Recognizes K D) :
    Recognizes K (Layouts J D) := by
  obtain ⟨Q,fin,B,p,ok⟩ := test
  obtain ⟨a,adj⟩ := adjacent_pair width true
  refine ⟨_,inferInstance,grammar a B p,topQ,fun t =>
    ⟨grammar_elim ok (high_sign a adj),?_⟩⟩
  rintro ⟨x,rfl⟩
  exact grammar_intro a B p ok x


theorem ordered_layouts (width : 3 ≤ K.width) {D : Page J X → Prop}
    (h : OrderedLanguage below K D) : OrderedLanguage below K (Layouts J D) := by
  obtain ⟨S,f,T,r,m,e⟩ := h
  obtain ⟨a,adj⟩ := adjacent_pair width true
  refine ⟨_,inferInstance,grammar a T r,topQ,?_,fun t =>
    ⟨grammar_elim e (high_sign a adj),?_⟩⟩
  · rintro q (b|b) (c|c) l P
    · change b = c at l
      subst c
      exact id
    · exact False.elim l
    · exact False.elim l
    · rcases q with (_|_)|((_|_)|y)
      · simp [grammar,stamps]
      · exact fun z => False.elim (by cases z.2.2)
      · exact fun z => False.elim (by cases z.1)
      · exact fun z => False.elim (by cases z.1)
      · exact m y _ _ l _
  · rintro ⟨x,rfl⟩
    exact grammar_intro a T r e x

end Cost
end Index
