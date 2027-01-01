module
public import Index.IncreasingFormula
@[expose] public section
namespace Index
variable {J : Band} {A V : Type}

def bitForm : {V : Type} → Modal J A V → Mu J Bool (Unit × A) V
  | _, .test f => .atom (fun a => f a.2)
  | _, .ref v => .var v
  | _, .fork true p => .disj (bitForm (p false)) (bitForm (p true))
  | _, .fork false p => .conj (bitForm (p false)) (bitForm (p true))
  | _, .next d p => .dia d (bitForm p)
  | _, .bind c p => .bind c (bitForm p)

theorem bit_form_free (p : Modal J A V) (v : V) : (bitForm p).free v ↔ uses p v := by
  induction p with
  | test | ref => rfl
  | next _ _ i => exact i _
  | bind _ _ i => exact i _
  | fork b f i => cases b <;> simp only [bitForm,Mu.free,uses,i,Bool.exists_bool]

theorem bit_form_rank (p : Modal J A V) (r : V → Color J) :
    (bitForm p).ranked r ↔ numbered r p := by
  induction p with
  | test | ref => rfl
  | next _ _ i => exact i _
  | bind _ _ i => simp only [bitForm,Mu.ranked,numbered,bit_form_free,i]
  | fork b f i => cases b <;> simp only [bitForm,Mu.ranked,numbered,i,Bool.forall_bool]

def bitSystem (t : Tree A) := treeSystem (fun u => ((),t u))

theorem bit_form_exact (t : Tree A) (p : Modal J A V) (e : Env V) :
    interp (bitSystem t).frame (bitForm p) e = meaning t p e := by
  induction p with
  | test | ref => rfl
  | next d p i =>
    funext u
    apply propext
    change (∃ v, v = d::u ∧ interp (bitSystem t).frame (bitForm p) e v) ↔ _
    rw [i,exists_eq_left]
    rfl
  | bind c p i =>
    change muFix (EvenP (color J c)) (bindMap (interp (bitSystem t).frame (bitForm p)) e) =
      muFix _ (bindBody (meaning t p) e)
    exact congrArg (muFix _) (OrderHom.ext _ _ (funext (fun z => i (extendEnv e z))))
  | fork b f i =>
    funext u
    apply propext
    cases b
    · change (interp _ (bitForm (f false)) e u ∧ interp _ (bitForm (f true)) e u) ↔
        ∀ j, meaning t (f j) e u
      rw [i,i,Bool.forall_bool]
    · change (interp _ (bitForm (f false)) e u ∨ interp _ (bitForm (f true)) e u) ↔
        ∃ j, meaning t (f j) e u
      rw [i,i,Bool.exists_bool]

def directionTags : Alphabet Unit :=
  ⟨[(false,()),(true,())],(false,()),by rintro ⟨(_|_),_⟩ <;> simp⟩

theorem bit_form_order (p : Modal J Bool V) (h : p.ordered (· ≤ ·)) :
    (bitForm p).positive (varyBit (· ≤ ·)) := by
  induction p with
  | test => exact fun _ _ r => h _ _ r.2
  | ref => trivial
  | fork b f i => cases b <;> exact ⟨i false (h _),i true (h _)⟩
  | next _ _ i | bind _ _ i => exact i h

noncomputable def bitView (p : Mu J Unit Bool Empty) (t : Tree Bool) :=
  frameTrace directionTags false p (fun u => ((),t u))

theorem bit_unlabel (p : Modal J Bool Empty) (t : Tree Bool) :
    bitView (unlabel directionTags (bitForm p)) t ↔ meaning t p Empty.elim [] :=
  (binary_roundtrip directionTags (bitSystem t) false (bitForm p) []).trans
    (Iff.of_eq (congrFun (bit_form_exact t p Empty.elim) []))

theorem bit_pull (p : Mu J Unit Bool Empty) (n : p.ranked Empty.elim) (h : p.positive (· ≤ ·)) :
    PositiveLetter J (bitView p) := by
  obtain ⟨Q,f,D,q,m,e⟩ := frame_pull_order directionTags false (· ≤ ·) p n h
  refine ⟨Q,f,pull D (fun a => ((),a)),q,?_,fun t => e (fun u => ((),t u))⟩
  exact fun r => m r ((),false) ((),true) ⟨rfl,by decide⟩

theorem bit_equivalence (H : Tree Bool → Prop) :
    (∃ p : Mu J Unit Bool Empty, p.ranked Empty.elim ∧ p.positive (· ≤ ·) ∧
      ∀ t, bitView p t ↔ H t) ↔ PositiveLetter J H := by
  constructor
  · rintro ⟨p,n,h,e⟩
    exact letter_order.mp (ordered_iff (letter_order.mpr (bit_pull p n h)) e)
  · intro h
    obtain ⟨p,n,m,e⟩ := positive_modal h
    exact ⟨unlabel directionTags (bitForm p),
      (unlabel_ranked _ _).mpr ((bit_form_rank _ _).mpr n),
      unlabel_positive _ _ _ (bit_form_order p m),fun t => (bit_unlabel p t).trans (e t)⟩

-- This equivalence is confined to encodings. No assumption of positivity
-- is made about the input p. Its trace is semantically monotone.
theorem positive_on_encodings {Q G : Type} [Fintype Q] [Fintype G] (width : 3 ≤ J.width)
    (M : MachineRule Q G) :
    ∃ p : Mu J Unit Bool Empty, p.ranked Empty.elim ∧ UpwardBits (bitView p) ∧
      Minimum (bitView p) J.width ∧
      ((∃ q : Mu J Unit Bool Empty, q.ranked Empty.elim ∧ q.positive (· ≤ ·) ∧
        ∀ t, bitView q t ↔ bitView p t) ↔ Halts M) ∧
      ∃ q : Mu (larger J) Unit Bool Empty, q.ranked Empty.elim ∧ q.positive (· ≤ ·) ∧
        ∀ t, bitView q t ↔ bitView p t := by
  obtain ⟨H,inc,h,lo,hi,e,_⟩ := positive_gap width M
  obtain ⟨u,n,r⟩ := to_modal h
  let p := unlabel directionTags (bitForm u)
  have v : bitView p = H := funext (fun t => propext ((bit_unlabel u t).trans (r t)))
  refine ⟨p,(unlabel_ranked _ _).mpr ((bit_form_rank _ _).mpr n),?_⟩
  rw [v]
  exact ⟨inc,lo,(bit_equivalence H).trans e,(bit_equivalence H).mpr hi⟩

-- A global positive equivalent gives, in particular, equality on every
-- binary encoding. This implication uses no finite-model theorem.
theorem positive_obstruction {Q G : Type} [Fintype Q] [Fintype G] (width : 3 ≤ J.width)
    (M : MachineRule Q G) (no : ¬ Halts M) :
    ∃ p : Mu J Unit Bool Empty, p.ranked Empty.elim ∧ UpwardBits (bitView p) ∧
      ∀ q : Mu J Unit Bool Empty, q.ranked Empty.elim → q.positive (· ≤ ·) →
        ∃ (X : Type) (N : Frame Unit Bool X) (x : X), degreeTwo N ∧
          ¬ (interp N q Empty.elim x ↔ interp N p Empty.elim x) := by
  obtain ⟨p,n,h,_,e,_⟩ := positive_on_encodings width M
  refine ⟨p,n,h,fun q k r => ?_⟩
  by_contra! eq
  apply no
  exact e.mp ⟨q,k,r,fun t => eq _ (encodeFrame directionTags (bitSystem t) false)
    (original directionTags []) (encoded_degree _ _ _)⟩

end Index
