module
public import Index.FrameGame
@[expose] public section
namespace Index
variable {J : Band} {A V Q S X : Type} {r : V → Color J} {L T : V → Prop}

def combineTruth (b : Bool) (P R : Prop) := if b then P ∨ R else P ∧ R

def forkFrame (b : Bool) (D : Instructions A Q r L) (q : Q) (F : Instructions A S r T) (s : S) :
    Instructions A (Option (Q ⊕ S)) r (fun v => L v ∨ T v) where
  height z := match z with
    | none => base J
    | some (.inl x) => D.height x
    | some (.inr y) => F.height y
  act M x z a P := match z with
    | none => combineTruth b (P (color J (base J)) (x,some (.inl q)))
        (P (color J (base J)) (x,some (.inr s)))
    | some (.inl i) => D.act M x i a (fun k v => P k (v.1,some (.inl v.2)))
    | some (.inr i) => F.act M x i a (fun k v => P k (v.1,some (.inr v.2)))
  mono M x z a e P R m h := by
    rcases z with _|(_|_)
    · have left := h (color J (base J)) (x,some (.inl q)) (base_le _)
        (Nat.add_le_add_left (base_le (D.height q)) _)
      have right := h (color J (base J)) (x,some (.inr s)) (base_le _)
        (Nat.add_le_add_left (base_le (F.height s)) _)
      cases b
      · exact And.imp left right
      · exact Or.imp left right
    · exact D.mono _ _ _ _ _ _ _ (fun v l => m v (.inl l))
        (fun k z => h k (z.1,some (.inl z.2)))
    · exact F.mono _ _ _ _ _ _ _ (fun v l => m v (.inr l))
        (fun k z => h k (z.1,some (.inr z.2)))
  keep M x z a P := by
    rcases z with _| (i|i)
    · exact ⟨x,fun _ _ _ => Iff.rfl⟩
    · exact D.keep M x i a (fun k v => P k (v.1,some (.inl v.2)))
    · exact F.keep M x i a (fun k v => P k (v.1,some (.inr v.2)))

theorem fork_frame (b : Bool) (D : Instructions A Q r L) (q : Q)
    (F : Instructions A S r T) (s : S) (M : Frame Unit A X) (e : Valuation V X) (x : X) :
    frameWins (forkFrame b D q F s) M e none x ↔
      combineTruth b (frameWins D M e q x) (frameWins F M e s x) := by
  let H := playFrame (forkFrame b D q F s) M e
  have left := embed (play_bound D M e) (H := H) (fun z => (z.1,some (.inl z.2)))
    (by rintro ⟨a,c⟩ ⟨t,j⟩; simp) (fun _ _ => Iff.rfl) (x,q)
  have right := embed (play_bound F M e) (H := H) (fun z => (z.1,some (.inr z.2)))
    (by rintro ⟨a,c⟩ ⟨t,j⟩; simp) (fun _ _ => Iff.rfl) (x,s)
  unfold frameWins
  rw [one_step (play_bound _ _ _)]
  change combineTruth b (Win H true (x,some (.inl q))) (Win H true (x,some (.inr s))) ↔ _
  rw [left,right]

def see (b : Bool) (M : Frame Unit A X) (x : X) (P : X → Prop) :=
  if b then ∃ y, M.edge () x y ∧ P y else ∀ y, M.edge () x y → P y

theorem see_keep (b : Bool) (M : Frame Unit A X) (x : X) (P : X → Prop) :
    ∃ y, ∀ N, Pruning M N → (M.edge () x y → N.edge () x y) → (see b M x P ↔ see b N x P) := by
  cases b
  · by_cases h : ∀ y, M.edge () x y → P y
    · exact ⟨x,fun _ r _ => iff_of_true h (fun y t => h y (r.2 x y t))⟩
    · push Not at h
      obtain ⟨y,e,n⟩ := h
      exact ⟨y,fun _ _ k => iff_of_false (fun z => n (z y e)) (fun z => n (z y (k e)))⟩
  · by_cases h : ∃ y, M.edge () x y ∧ P y
    · obtain ⟨y,r,v⟩ := h
      exact ⟨y,fun _ _ k => iff_of_true ⟨y,r,v⟩ ⟨y,k r,v⟩⟩
    · exact ⟨x,fun _ r _ => iff_of_false h (fun ⟨y,t,v⟩ => h ⟨y,r.2 x y t,v⟩)⟩

def moveFrame (b : Bool) (D : Instructions A Q r L) (q : Q) :
    Instructions A (Option Q) r L where
  height z := match z with
    | none => base J
    | some i => D.height i
  act M x z a P := match z with
    | none => see b M x (fun y => P (color J (base J)) (y,some q))
    | some i => D.act M x i a (fun k v => P k (v.1,some v.2))
  mono M x z a e P R m h := by
    cases z with
    | none =>
      have inc := fun y => h (color J (base J)) (y,some q) (base_le _)
        (Nat.add_le_add_left (base_le (D.height q)) _)
      cases b
      · exact fun w y t => inc y (w y t)
      · exact fun ⟨y,u,t⟩ => ⟨y,u,inc y t⟩
    | some i => exact D.mono _ _ _ _ _ _ _ m (fun k z => h k (z.1,some z.2))
  keep M x z a P := by
    cases z with
    | none => exact see_keep b M x (fun y => P (color J (base J)) (y,some q))
    | some i => exact D.keep M x i a (fun k v => P k (v.1,some v.2))

theorem move_frame (b : Bool) (D : Instructions A Q r L) (q : Q)
    (M : Frame Unit A X) (e : Valuation V X) (x : X) :
    frameWins (moveFrame b D q) M e none x ↔ see b M x (frameWins D M e q) := by
  let H := playFrame (moveFrame b D q) M e
  unfold frameWins
  rw [one_step (play_bound _ _ _)]
  change see b M x (fun y => Win H true (y,some q)) ↔ _
  apply iff_of_eq
  apply congrArg (see b M x)
  funext y
  exact propext (embed (play_bound D M e) (H := H) (fun z => (z.1,some z.2))
    (by rintro ⟨a,c⟩ ⟨t,j⟩; simp) (fun _ _ => Iff.rfl) (y,q))

def atomicFrame (r : V → Color J) (p : A → Bool) : Instructions A Unit r (fun _ => False) where
  height _ := base J
  act M x _ _ _ := p (M.label x)
  mono _ _ _ _ _ _ _ _ _ := id
  keep M x _ _ _ := ⟨x,fun _ a _ => by rw [a.1]⟩

def referenceFrame (A : Type) (r : V → Color J) (v : V) :
    Instructions A Unit r (fun w => v = w) where
  height _ := base J
  act _ _ _ a _ := a v
  mono _ _ _ _ _ _ _ m _ := m v rfl (base_le _)
  keep _ x _ _ _ := ⟨x,fun _ _ _ => Iff.rfl⟩

structure FrameCode (p : Mu J Unit A V) (r : V → Color J) where
  State : Type
  all : Listing State
  game : Instructions A State r p.free
  start : State
  sound : ∀ {X : Type} (M : Frame Unit A X) (e : Valuation V X),
    frameWins game M e start = interp M p e

def frameCode {V : Type} (p : Mu J Unit A V) (r : V → Color J) (n : p.ranked r) :
    FrameCode p r :=
  match p with
  | .atom f => by
    refine ⟨_,listUnit,atomicFrame r f,(),?_⟩
    intro X M e
    funext x
    exact propext (one_step (play_bound _ _ _) (x,()))
  | .var i => by
    refine ⟨_,listUnit,referenceFrame A r i,(),?_⟩
    intro X M e
    funext x
    exact propext (one_step (play_bound _ _ _) (x,()))
  | .conj p q => by
    let a := frameCode p r n.1
    let b := frameCode q r n.2
    refine ⟨_,listOption (listSum a.all b.all),forkFrame false a.game a.start b.game b.start,none,?_⟩
    intro X M e
    funext x
    apply propext
    erw [fork_frame,a.sound,b.sound]
    rfl
  | .disj p q => by
    let a := frameCode p r n.1
    let b := frameCode q r n.2
    refine ⟨_,listOption (listSum a.all b.all),forkFrame true a.game a.start b.game b.start,none,?_⟩
    intro X M e
    funext x
    apply propext
    erw [fork_frame,a.sound,b.sound]
    rfl
  | .dia d p => by
    let a := frameCode p r n
    refine ⟨_,listOption a.all,moveFrame true a.game a.start,none,?_⟩
    intro X M e
    funext x
    apply propext
    erw [move_frame,a.sound]
    rfl
  | .box d p => by
    let a := frameCode p r n
    refine ⟨_,listOption a.all,moveFrame false a.game a.start,none,?_⟩
    intro X M e
    funext x
    apply propext
    erw [move_frame,a.sound]
    rfl
  | .bind c p => by
    let a := frameCode p (extendEnv r c) n.2
    refine ⟨_,a.all,loopBack a.game a.start n.1,a.start,?_⟩
    intro X M e
    exact loop_correct a.game a.start n.1 M e (bindMap (interp M p) e)
      (fun W => (a.sound M (extendEnv e W)).symm)

end Index
