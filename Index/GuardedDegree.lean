module
public import Index.PromiseCheck
@[expose] public section
namespace Index
namespace Branching
open scoped Classical
variable {A B X : Type} {J K : Band}
set_option maxHeartbeats 400000

def markerGuard (J : Band) (k : ℕ) : Mu J Unit B Empty :=
  .bind (sink J true) (.conj (.dia () (liveTest k).neg.form)
    (.box () (.box () (.disj (liveTest k).neg.form (.var none)))))

def markBody (M : Frame Unit B X) (k : ℕ) : Preds X →o Preds X where
  toFun P x := (∃ y, M.edge () x y ∧ ¬ (liveTest k).holds M y) ∧
    ∀ y, M.edge () x y → ∀ z, M.edge () y z → ¬ (liveTest k).holds M z ∨ P z
  monotone' _ _ h _ a := ⟨a.1,fun y r z e => (a.2 y r z e).imp_right (h z)⟩

theorem mark_formula (M : Frame Unit B X) (k : ℕ) (J : Band) :
    interp M (markerGuard J k) Empty.elim = (markBody M k).gfp := by
  let n := (liveTest k (B := B)).neg.form (J := J) (V := Option Empty)
  let p := Mu.conj (.dia () n) (.box () (.box () (.disj n (.var none))))
  have e : bindMap (interp M p) Empty.elim = markBody M k := by
    apply OrderHom.ext
    funext P x
    let v := extendEnv (X := Preds X) (Empty.elim : Empty → Preds X) P
    change ((∃ y, M.edge () x y ∧ interp M n v y) ∧
      ∀ y, M.edge () x y → ∀ z, M.edge () y z → interp M n v z ∨ P z) = _
    simp only [n,local_form_exact,local_neg]
    rfl
  change muFix (EvenP (color J (sink J true))) (bindMap (interp M p) Empty.elim) = _
  rw [sink_color,e]
  rfl

def guarded (L : Alphabet A) (p : Mu J Bool (A × B) Empty) :=
  Mu.conj (markerGuard J L.tags.length) (unlabel L p)

theorem guarded_rank (L : Alphabet A) (p : Mu J Bool (A × B) Empty) (n : p.ranked Empty.elim) :
    (guarded L p).ranked Empty.elim :=
  ⟨⟨fun v => v.elim,local_ranked _ _,local_ranked _ _,trivial⟩,(unlabel_ranked _ _).mpr n⟩

theorem guarded_positive (L : Alphabet A) (p : Mu J Bool (A × B) Empty)
    (R : B → B → Prop) (h : p.positive (varyBit R)) : (guarded L p).positive R :=
  ⟨⟨local_positive _ _ (live_constant R _).2,local_positive _ _ (live_constant R _).2,trivial⟩,
    unlabel_positive _ _ _ h⟩

variable (L : Alphabet A) (M : Frame Unit B X)

def region (x : X) :=
  (markBody M L.tags.length).gfp x ∧ (liveTest L.tags.length).holds M x ∧
    (serialBody (decodeFrame L M)).gfp x

theorem guarded_exact (p : Mu J Bool (A × B) Empty) (x : X) :
    interp M (guarded L p) Empty.elim x ↔
    region L M x ∧ interp (decodeFrame L M) p Empty.elim x := by
  change (interp M (markerGuard J _) Empty.elim x ∧ interp M (unlabel L p) Empty.elim x) ↔ _
  rw [mark_formula,unlabel_exact]
  simp only [region,and_assoc]

theorem marked_system (T : BinarySystem A B X) (off : B) (x : X) :
    (markBody (encodeFrame L T off) L.tags.length).gfp (original L x) := by
  let P := fun y => ∃ z : X, y = original L z
  suffices P ≤ markBody (encodeFrame L T off) L.tags.length P from
    (markBody _ _).le_gfp this _ ⟨x,rfl⟩
  rintro _ ⟨z,rfl⟩
  refine ⟨⟨_,Or.inr rfl,height_excludes _ _ _ (markAt L T z).isLt _
      ((chain_height L T off _ _).mpr rfl)⟩,?_⟩
  rintro _ (rfl|rfl) y e
  · rcases e with rfl|rfl <;> exact Or.inr ⟨_,rfl⟩
  · obtain ⟨i,_,rfl⟩ := e
    exact Or.inl (height_excludes _ _ _ i.isLt _ ((chain_height L T off _ _).mpr rfl))

theorem guarded_trace (T : BinarySystem A B X) (off : B) (p : Mu J Bool (A × B) Empty) (x : X) :
    interp (encodeFrame L T off) (guarded L p) Empty.elim (original L x) ↔
      interp T.frame p Empty.elim x := by
  change (interp _ (markerGuard J _) _ _ ∧ interp _ (unlabel L p) _ _) ↔ _
  rw [mark_formula,binary_roundtrip,and_iff_right (marked_system L T off x)]

theorem next_region {x y : X} {d : Bool} (h : region L M x) (e : (decodeFrame L M).edge d x y) :
    region L M y := by
  refine ⟨?_,?_,(serial_step _ h.2.2).2 _ _ e⟩
  · obtain ⟨z,a,b,c⟩ := e
    exact (((markBody _ _).map_gfp.ge _ h.1).2 z a y b).resolve_left (not_not.mpr c.1)
  · obtain ⟨_,_,_,c⟩ := e
    exact c.1

theorem excludes_third (deg : degreeTwo M) {x y z w : X}
    (a : M.edge () x y) (b : M.edge () x z) (c : M.edge () x w)
    (p : y ≠ w) (q : z ≠ w) : y = z := by
  obtain ⟨_,_,f⟩ := deg x
  rcases f y a with l|l <;> rcases f z b with k|k <;> rcases f w c with d|d <;> grind

theorem unique_middle (deg : degreeTwo M) {x u v y z : X} (h : region L M x)
    (a : M.edge () x u) (b : M.edge () u y) (c : (liveTest L.tags.length).holds M y)
    (e : M.edge () x v) (f : M.edge () v z) (g : (liveTest L.tags.length).holds M z) : u = v := by
  obtain ⟨w,t,n⟩ := ((markBody _ _).map_gfp.ge _ h.1).1
  have more {i j : X} (l : M.edge () i j) (r : (liveTest L.tags.length).holds M j) :
      i ≠ w := by
    rintro rfl
    apply n
    have down (k : ℕ) (s : X) : (liveTest (k+1)).holds M s → (liveTest k).holds M s := by
      induction k generalizing s with
      | zero => exact fun _ => rfl
      | succ k ih => exact fun ⟨y,u,m⟩ => ⟨y,u,ih y m⟩
    exact down _ _ ⟨j,l,r⟩
  exact excludes_third M deg a e t (more b c) (more f g)

theorem child_unique (deg : degreeTwo M) {x y z : X} {d : Bool} (h : region L M x)
    (a : (decodeFrame L M).edge d x y) (b : (decodeFrame L M).edge d x z) : y = z := by
  obtain ⟨w,t⟩ := (serial_step _ h.2.2).1 (!d)
  have tag (e : Bool) (i : X) (g : (decodeFrame L M).edge e x i) :
      (readTag M i L.fallback 0 L.tags).1 = e := by
    obtain ⟨_,_,_,k⟩ := g
    rw [incoming,Local.holds,select_tag_exact,decide_eq_true_eq] at k
    exact k.2
  have ne (i : X) (g : (decodeFrame L M).edge d x i) : i ≠ w := by
    rintro rfl
    exact (Bool.not_eq_self _).mp ((tag _ _ t).symm.trans (tag _ _ g))
  have p := ne _ a
  have q := ne _ b
  obtain ⟨u,e,f,g⟩ := a
  obtain ⟨v,r,s,l⟩ := b
  obtain ⟨k,i,j,o⟩ := t
  obtain rfl := unique_middle L M deg h e f g.1 r s l.1
  obtain rfl := unique_middle L M deg h e f g.1 i j o.1
  exact excludes_third M deg f s j p q

end Branching
end Index
