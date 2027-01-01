module
public import Index.ChainTests
@[expose] public section
namespace Index

variable {A B X : Type} {J K : Band}

def serialBody (M : Frame Bool A X) : Preds X →o Preds X where
  toFun P x := ((∃ y, M.edge false x y) ∧ (∃ y, M.edge true x y)) ∧
    (∀ y, M.edge false x y → P y) ∧ (∀ y, M.edge true x y → P y)
  monotone' _ _ h _ a := ⟨a.1,fun y s => h y (a.2.1 y s),fun y s => h y (a.2.2 y s)⟩

def serialGuard (J : Band) : Mu J Bool A Empty :=
  .bind (sink J true) (.conj
    (.conj (.dia false (.atom (fun _ => true))) (.dia true (.atom (fun _ => true))))
    (.conj (.box false (.var none)) (.box true (.var none))))

theorem serial_formula (M : Frame Bool A X) (J : Band) :
    interp M (serialGuard J) Empty.elim = (serialBody M).gfp := by
  let g := fun d : Bool => Mu.dia (J := J) (V := Option Empty) d (Mu.atom (fun _ : A => true))
  let p := (g false).conj (g true)
  let q : Mu J Bool A (Option Empty) := .conj (.box false (.var none)) (.box true (.var none))
  have e : bindMap (interp M (.conj p q)) Empty.elim = serialBody M := by
    apply OrderHom.ext
    funext P x
    change (((∃ y, M.edge false x y ∧ true = true) ∧ (∃ y, M.edge true x y ∧ true = true)) ∧
      (∀ y, M.edge false x y → P y) ∧ (∀ y, M.edge true x y → P y)) = _
    simp only [and_true]
    rfl
  change muFix (EvenP (color J (sink J true))) (bindMap (interp M (.conj p q)) Empty.elim) = _
  rw [sink_color,e]
  rfl

theorem serial_step (M : Frame Bool A X) {x : X} (a : (serialBody M).gfp x) :
    (∀ d, ∃ y, M.edge d x y) ∧ ∀ d y, M.edge d x y → (serialBody M).gfp y := by
  have h := (serialBody M).map_gfp.ge _ a
  constructor
  · intro d; cases d; exact h.1.1; exact h.1.2
  · intro d; cases d; exact h.2.1; exact h.2.2

def restrictFrame (M : Frame Bool A X) (P : X → Prop) : Frame Bool A (Subtype P) :=
  ⟨fun x => M.label x.val,fun d x y => M.edge d x.val y.val⟩

theorem serial_restrict (M : Frame Bool A X) :
    serial (restrictFrame M (serialBody M).gfp) ∧
    Bisim (restrictFrame M (serialBody M).gfp) M (fun x y => x.val = y) := by
  constructor
  · intro x d
    obtain ⟨y,g⟩ := (serial_step M x.property).1 d
    exact ⟨⟨y,(serial_step M x.property).2 _ _ g⟩,g⟩
  · constructor
    · rintro _ _ rfl; rfl
    · rintro _ _ rfl d u e; exact ⟨u.val,e,rfl⟩
    · rintro x _ rfl d y e; exact ⟨⟨y,(serial_step M x.property).2 _ _ e⟩,e,rfl⟩

def unlabel (L : Alphabet A) (p : Mu J Bool (A × B) Empty) : Mu J Unit B Empty :=
  .conj (liveTest L.tags.length).form (.conj (translate L (serialGuard J)) (translate L p))

theorem unlabel_ranked (L : Alphabet A) (p : Mu J Bool (A × B) Empty) :
    (unlabel L p).ranked Empty.elim ↔ p.ranked Empty.elim := by
  have guard : (serialGuard J (A := A × B)).ranked Empty.elim := by
    exact ⟨fun v => v.elim,⟨trivial,trivial⟩,trivial,trivial⟩
  simp only [unlabel,Mu.ranked,local_ranked,translate_ranked,guard,true_and]

theorem unlabel_exact (L : Alphabet A) (M : Frame Unit B X) (x : X)
    (p : Mu J Bool (A × B) Empty) :
    interp M (unlabel L p) Empty.elim x ↔
      (liveTest L.tags.length).holds M x ∧ (serialBody (decodeFrame L M)).gfp x ∧
        interp (decodeFrame L M) p Empty.elim x := by
  refine and_congr (local_form_exact _ _ _ _) (and_congr ?_ ?_)
  · exact Iff.of_eq (congrFun ((translate_exact L M (serialGuard J) Empty.elim).trans
      (serial_formula _ J)) x)
  · exact Iff.of_eq (congrFun (translate_exact L M p Empty.elim) x)

-- Equality over serial models suffices for equality on every pointed
-- one-relation model, even at points outside the guarded region.
theorem unlabel_equiv (L : Alphabet A) (p : Mu J Bool (A × B) Empty)
    (q : Mu K Bool (A × B) Empty)
    (same : ∀ (Y : Type) (N : Frame Bool (A × B) Y), serial N → ∀ y,
      interp N p Empty.elim y ↔ interp N q Empty.elim y)
    (M : Frame Unit B X) (x : X) :
    interp M (unlabel L p) Empty.elim x ↔ interp M (unlabel L q) Empty.elim x := by
  rw [unlabel_exact,unlabel_exact]
  refine and_congr_right (fun _ => and_congr_right (fun ok => ?_))
  let N := decodeFrame L M
  obtain ⟨s,b⟩ := serial_restrict N
  let y : Subtype (serialBody N).gfp := ⟨x,ok⟩
  exact (bisim_closed b p (x := y) rfl).symm.trans
    ((same _ _ s y).trans (bisim_closed b q (x := y) rfl))

end Index
