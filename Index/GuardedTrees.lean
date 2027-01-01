module
public import Index.GuardedDegree
@[expose] public section
namespace Index
namespace Branching
open scoped Classical
variable {A B X : Type} {J K : Band}
set_option maxHeartbeats 400000

theorem unfold_region (L : Alphabet A) (M : Frame Unit B X) (deg : degreeTwo M)
    {x : X} (ok : region L M x) :
    ∃ f : Addr → X, f [] = x ∧
      ∀ i d y, (decodeFrame L M).edge d (f i) y ↔ y = f (d::i) := by
  let T := Subtype (region L M)
  have step (u : T) (d : Bool) : ∃ v : T, (decodeFrame L M).edge d u.val v.val := by
    obtain ⟨v,e⟩ := (serial_step _ u.property.2.2).1 d
    exact ⟨⟨v,next_region L M u.property e⟩,e⟩
  let go := fun d u => Classical.choose (step u d)
  let path := fun i : Addr => i.foldr go (⟨x,ok⟩ : T)
  refine ⟨fun i => (path i).val,rfl,fun i d y => ?_⟩
  have g := Classical.choose_spec (step (path i) d)
  exact ⟨fun h => child_unique L M deg (path i).property h g,fun a => a.symm ▸ g⟩

theorem tree_read (F : Frame Bool (A × B) X) (f : Addr → X)
    (e : ∀ i d y, F.edge d (f i) y ↔ y = f (d::i)) (p : Mu J Bool (A × B) Empty) :
    interp F p Empty.elim (f []) ↔
    interp (treeSystem (F.label ∘ f)).frame p Empty.elim [] := by
  have b : Bisim (treeSystem (F.label ∘ f)).frame F (fun i y => f i = y) := by
    constructor
    · rintro i _ rfl; rfl
    · rintro i _ rfl d _ rfl
      exact ⟨_,(e _ _ _).mpr rfl,rfl⟩
    · rintro i _ rfl d y g
      exact ⟨_,rfl,((e i d y).mp g).symm⟩
  exact (bisim_closed b p rfl).symm

theorem agree_on_degree (L : Alphabet A) (p : Mu J Bool (A × B) Empty)
    (q : Mu K Bool (A × B) Empty) (a : ∀ t,
      interp (treeSystem t).frame p Empty.elim [] ↔ interp (treeSystem t).frame q Empty.elim [])
    (fin : Bool) : FrameEquivalent true fin (guarded L p) (guarded L q) := by
  intro Y M c x
  rw [guarded_exact,guarded_exact]
  apply and_congr_right
  intro h
  obtain ⟨f,r,e⟩ := unfold_region L M (c.1 rfl) h
  rw [← r,tree_read _ _ e p,tree_read _ _ e q]
  exact a _

theorem canonical_agree (al : Listing B) (fin : Bool)
    {p : Mu J Unit B Empty} {q : Mu K Unit B Empty}
    (n : p.ranked Empty.elim) (m : q.ranked Empty.elim)
    (h : FrameEquivalent true fin p q) (M : Frame Unit B X) (d : degreeTwo M) (x : X) :
    interp M p Empty.elim x ↔ interp M q Empty.elim x :=
  ((decides_equivalence al n m true false).mp ((decides_equivalence al n m true fin).mpr h))
    X M ⟨fun _ => d,by simp⟩ x

def blank (p : Modal J Bool Empty) := guarded boolTags (onFrame p)
def marked (p : Modal J Bool Empty) := guarded directionTags (bitForm p)

theorem blank_rank {p : Modal J Bool Empty} (n : numbered Empty.elim p) :
    (blank p).ranked Empty.elim := guarded_rank _ _ ((on_frame_rank _ _).mpr n)

theorem marked_rank {p : Modal J Bool Empty} (n : numbered Empty.elim p) :
    (marked p).ranked Empty.elim := guarded_rank _ _ ((bit_form_rank _ _).mpr n)

theorem blank_agree {p : Modal J Bool Empty} {q : Modal K Bool Empty}
    (h : ∀ t, meaning t p Empty.elim [] ↔ meaning t q Empty.elim []) (fin : Bool) :
    FrameEquivalent true fin (blank p) (blank q) := by
  apply agree_on_degree
  intro t
  let u := fun i => (t i).1
  have e : t = fun i => (u i,()) := by funext i; rfl
  rw [e]
  change interp (orderedTree u).frame _ _ _ ↔ interp (orderedTree u).frame _ _ _
  rw [on_frame_exact,on_frame_exact]
  exact h u

theorem marked_agree {p : Modal J Bool Empty} {q : Modal K Bool Empty}
    (h : ∀ t, meaning t p Empty.elim [] ↔ meaning t q Empty.elim []) (fin : Bool) :
    FrameEquivalent true fin (marked p) (marked q) := by
  apply agree_on_degree
  intro t
  let u := fun i => (t i).2
  have e : t = fun i => ((),u i) := by funext i; rfl
  rw [e]
  change interp (bitSystem u).frame _ _ _ ↔ interp (bitSystem u).frame _ _ _
  rw [bit_form_exact,bit_form_exact]
  exact h u

theorem blank_index (fin : Bool) {p : Modal J Bool Empty} (n : numbered Empty.elim p)
    {H : Tree Bool → Prop} (a : ∀ t, meaning t p Empty.elim [] ↔ H t) :
    (∃ q : Mu K Unit Unit Empty, q.ranked Empty.elim ∧ FrameEquivalent true fin q (blank p)) ↔
      Recognizes K H := by
  constructor
  · rintro ⟨q,m,e⟩
    apply (canonical_iff _).mp
    refine ⟨q,m,fun t => (canonical_agree listUnit fin m (blank_rank n) e (unmarkedTree t)
      (encoded_degree _ _ _) (original boolTags [])).trans ?_⟩
    exact (guarded_trace boolTags (orderedTree t) () (onFrame p) []).trans
      ((Iff.of_eq (congrFun (on_frame_exact t p Empty.elim) [])).trans (a t))
  · intro h
    obtain ⟨q,m,e⟩ := to_modal h
    exact ⟨blank q,blank_rank m,blank_agree (fun t => (e t).trans (a t).symm) fin⟩

theorem marked_index (fin : Bool) {p : Modal J Bool Empty} (n : numbered Empty.elim p)
    {H : Tree Bool → Prop} (a : ∀ t, meaning t p Empty.elim [] ↔ H t) :
    (∃ q : Mu K Unit Bool Empty, q.ranked Empty.elim ∧ q.positive (· ≤ ·) ∧
      FrameEquivalent true fin q (marked p)) ↔ PositiveLetter K H := by
  constructor
  · rintro ⟨q,m,g,e⟩
    apply (bit_equivalence _).mp
    refine ⟨q,m,g,fun t => (canonical_agree listBool fin m (marked_rank n) e
      (encodeFrame directionTags (bitSystem t) false) (encoded_degree _ _ _)
      (original directionTags [])).trans ?_⟩
    exact (guarded_trace directionTags (bitSystem t) false (bitForm p) []).trans
      ((Iff.of_eq (congrFun (bit_form_exact t p Empty.elim) [])).trans (a t))
  · intro h
    obtain ⟨q,m,g,e⟩ := positive_modal h
    exact ⟨marked q,marked_rank m,guarded_positive _ _ _ (bit_form_order _ g),
      marked_agree (fun t => (e t).trans (a t).symm) fin⟩

end Branching
end Index
