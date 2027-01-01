module
public import Index.Grammar
@[expose] public section
namespace Index
variable {J K : Band} {Q : Type} {a : Pair K true} {B : Test K (Letter J) Q}
  {p : Q} {t : Board J}

theorem slot_append (u v : Addr) : slot (u ++ v) = slot u ++ slot v := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [slot,ih]

theorem grammar_route (R : Region (run (grammar a B p) t) true) {w : Addr}
    (start : R.dom (w,gameQ)) (u : Addr) :
    t (false::slot u ++ w) = pad J ∧ R.dom (true::slot u ++ w,topQ) ∧
      Route R.edge (w,gameQ) (color K a.high) (true::slot u ++ w,topQ) := by
  have aux : ∀ v z : Addr, R.dom (z,gameQ) →
      t (false::slot v.reverse ++ z) = pad J ∧ R.dom (true::slot v.reverse ++ z,topQ) ∧
        Route R.edge (z,gameQ) (color K a.high) (true::slot v.reverse ++ z,topQ) := by
    intro v
    induction v with
    | nil =>
      intro z m
      have h : (run (grammar a B p) t).step (z,gameQ) (R.edge (z,gameQ)) := R.play _ m
      have k : (run (grammar a B p) t).step (false::z,midQ) (R.edge (false::z,midQ)) :=
        R.play _ (R.stay _ _ _ h.2)
      exact ⟨k.1,R.stay _ _ _ h.1,one h.1⟩
    | cons i v ih =>
      intro z m
      have h : (run (grammar a B p) t).step (z,gameQ) (R.edge (z,gameQ)) := R.play _ m
      have k : (run (grammar a B p) t).step (false::z,midQ) (R.edge (false::z,midQ)) :=
        R.play _ (R.stay _ _ _ h.2)
      obtain ⟨l,d,r⟩ := ih (i::false::z) (R.stay _ _ _ (k.2 i))
      simp only [List.reverse_cons,slot_append,List.append_assoc,slot,List.cons_append,List.nil_append]
      exact ⟨l,d,prepend h.2 (prepend (k.2 i) r a.lt.le) a.lt.le⟩
  simpa only [List.reverse_reverse] using aux u.reverse w start

theorem grammar_elim {D : Board J → Prop} (ok : ∀ x, Accept B p x ↔ D x)
    (odd : EvenP (color K a.high) = false) (h : Accept (grammar a B p) topQ t) :
    Forms J D t := by
  classical
  obtain ⟨R,m⟩ := h
  by_contra no
  let Bad := fun u => R.dom (u,topQ) ∧ ¬ Forms J D (subtree t u)
  let E := fun (x : Subtype Bad) k (y : Subtype Bad) =>
    k = color K a.high ∧ Route R.edge (x.val,topQ) k (y.val,topQ)
  have step : ∀ x, ∃ k y, E x k y := by
    rintro ⟨u,d,bad⟩
    have z : (run (grammar a B p) t).step (u,topQ) (R.edge (u,topQ)) := R.play _ d
    have right := (grammar_pad a B p _).mp ((subtree_exact _ t (true::u) _).mp
      ⟨R,R.stay _ _ _ z.1⟩)
    have frame : subtree t u = header (tags J) (t u) (subtree t (false::u)) := by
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
      by_cases l : ∀ v, Forms J D (subtree t (true::slot v ++ w))
      · unfold Forms at l
        choose f hf using l
        have recov := rebuild_game (subtree t w) (fun v => render (tags J) (f v))
          (fun v => (all v).1) (fun v => by rw [descend_twice,hf])
        rw [tag] at frame
        exact False.elim (bad ⟨.call b (skeleton (subtree t w)) f,
          by rw [render,recov]; exact frame.symm⟩)
      · obtain ⟨v,n⟩ := not_forall.mp l
        obtain ⟨_,dom,path⟩ := all v
        exact ⟨_,⟨_,dom,n⟩,rfl,prepend e path a.lt.le⟩
  have init : Bad [] := ⟨m,by rw [show subtree t [] = t by funext v; simp [subtree]]; exact no⟩
  obtain ⟨x,c,_,path⟩ := chain E ⟨[],init⟩ step
  have yes := route_parity R.parity (fun i => ((x i).val,topQ)) c (fun i => (path i).2)
  have lost : Good false c :=
    ⟨_,⟨⟨0,fun i _ => (path i).1.le⟩,fun i => ⟨i,le_rfl,(path i).1⟩⟩,odd⟩
  exact Bool.false_ne_true (good_unique lost yes)

theorem forms_test (width : 3 ≤ K.width) {D : Board J → Prop} (test : Recognizes K D) :
    Recognizes K (Forms J D) := by
  obtain ⟨Q,fin,B,p,ok⟩ := test
  obtain ⟨a,adj⟩ := adjacent_pair width true
  refine ⟨_,inferInstance,grammar a B p,topQ,fun t =>
    ⟨grammar_elim ok (high_sign a adj),?_⟩⟩
  rintro ⟨x,rfl⟩
  exact grammar_intro a B p ok x

end Index
