module
public import Index.OneLetter
public import Index.PositiveGap
public import Index.Translation
@[expose] public section
namespace Index
variable {J : Band} {A V : Type}

def onFrame : {V : Type} → Modal J A V → Mu J Bool (A × Unit) V
  | _, .test f => .atom (fun a => f a.1)
  | _, .ref v => .var v
  | _, .fork true p => .disj (onFrame (p false)) (onFrame (p true))
  | _, .fork false p => .conj (onFrame (p false)) (onFrame (p true))
  | _, .next d p => .dia d (onFrame p)
  | _, .bind c p => .bind c (onFrame p)

theorem on_frame_free (p : Modal J A V) (v : V) : (onFrame p).free v ↔ uses p v := by
  induction p with
  | test | ref => rfl
  | next _ _ i => exact i _
  | bind _ _ i => exact i _
  | fork b f i => cases b <;> simp only [onFrame,Mu.free,uses,i,Bool.exists_bool]

theorem on_frame_rank (p : Modal J A V) (r : V → Color J) :
    (onFrame p).ranked r ↔ numbered r p := by
  induction p with
  | test | ref => rfl
  | next _ _ i => exact i _
  | bind _ _ i => simp only [onFrame,Mu.ranked,numbered,on_frame_free,i]
  | fork b f i => cases b <;> simp only [onFrame,Mu.ranked,numbered,i,Bool.forall_bool]

def orderedTree (t : Tree A) := treeSystem (fun u => (t u,()))

theorem on_frame_exact (t : Tree A) (p : Modal J A V) (e : Env V) :
    interp (orderedTree t).frame (onFrame p) e = meaning t p e := by
  induction p with
  | test | ref => rfl
  | next d p i =>
    funext u
    apply propext
    change (∃ v, v = d::u ∧ interp (orderedTree t).frame (onFrame p) e v) ↔ _
    rw [i,exists_eq_left]
    rfl
  | bind c p i =>
    change muFix (EvenP (color J c)) (bindMap (interp (orderedTree t).frame (onFrame p)) e) =
      muFix _ (bindBody (meaning t p) e)
    exact congrArg (muFix _) (OrderHom.ext _ _ (funext (fun z => i (extendEnv e z))))
  | fork b f i =>
    funext u
    apply propext
    cases b
    · change (interp _ (onFrame (f false)) e u ∧ interp _ (onFrame (f true)) e u) ↔
        ∀ j, meaning t (f j) e u
      rw [i,i,Bool.forall_bool]
    · change (interp _ (onFrame (f false)) e u ∨ interp _ (onFrame (f true)) e u) ↔
        ∃ j, meaning t (f j) e u
      rw [i,i,Bool.exists_bool]

def boolTags : Alphabet Bool :=
  ⟨[(false,false),(false,true),(true,false),(true,true)],(false,false),
    by rintro ⟨(_|_),(_|_)⟩ <;> simp⟩

noncomputable def unmarkedTree (t : Tree Bool) := encodeFrame boolTags (orderedTree t) ()

theorem no_letters {L : Tree Bool → Prop} (h : Recognizes J L) :
    ∃ p : Mu J Unit Unit Empty, p.ranked Empty.elim ∧ ∀ t,
      degreeTwo (unmarkedTree t) ∧
      (interp (unmarkedTree t) p Empty.elim (original boolTags []) ↔ L t) := by
  obtain ⟨f,n,e⟩ := to_modal h
  refine ⟨unlabel boolTags (onFrame f),
    (unlabel_ranked _ _).mpr ((on_frame_rank _ _).mpr n),fun t => ⟨encoded_degree _ _ _,?_⟩⟩
  exact (binary_roundtrip boolTags (orderedTree t) () (onFrame f) []).trans
    ((Iff.of_eq (congrFun (on_frame_exact t f Empty.elim) [])).trans (e t))

-- The two formulas agree on every canonical encoding. Agreement on
-- arbitrary structures would require the serial reduction.
theorem machine_on_encodings {Q G : Type} [Fintype Q] [Fintype G]
    (width : 3 ≤ J.width) (M : MachineRule Q G) :
    ∃ (p : Mu (larger J) Unit Unit Empty) (q : Mu (larger (up J)) Unit Unit Empty),
      p.ranked Empty.elim ∧ q.ranked Empty.elim ∧
      (∀ t, degreeTwo (unmarkedTree t) ∧
        (interp (unmarkedTree t) p Empty.elim (original boolTags []) ↔
         interp (unmarkedTree t) q Empty.elim (original boolTags []))) ∧
      let L := fun t => interp (unmarkedTree t) p Empty.elim (original boolTags [])
      (ClosedLanguage J L ↔ Halts M) ∧ ¬ ClosedLanguage (up J) L ∧
      (Minimum L J.width ↔ Halts M) ∧ (Minimum L (J.width+1) ↔ ¬ Halts M) := by
  obtain ⟨L,a,b,n,h,r,s⟩ := both_intervals width M
  obtain ⟨p,rp,e⟩ := no_letters a
  obtain ⟨q,rq,f⟩ := no_letters b
  refine ⟨p,q,rp,rq,fun t => ⟨(e t).1,(e t).2.trans (f t).2.symm⟩,?_⟩
  have eq : (fun t => interp (unmarkedTree t) p Empty.elim (original boolTags [])) = L :=
    funext (fun t => propext (e t).2)
  dsimp only
  rw [eq]
  exact ⟨(modal_iff _ _).trans h,fun u => n (from_modal u),r,s⟩

end Index
