module
public import Index.Kripke
public import Index.Presentation
@[expose] public section
namespace Index

variable {J : Band} {A Q V X : Type} {r : V → Color J} {L : V → Prop}

def Pruning (M N : Frame Unit A X) :=
  N.label = M.label ∧ ∀ x y, N.edge () x y → M.edge () x y

-- A game instruction may stay at the current point, jump to a binder
-- entry, or inspect one modal choice. For a fixed set of winning exits,
-- at most one retained edge is needed to keep its truth value.
structure Instructions (A Q : Type) (r : V → Color J) (L : V → Prop) where
  height : Q → Color J
  act : {X : Type} → Frame Unit A X → X → Q → (V → Prop) → Val (X × Q) → Prop
  mono : ∀ {X : Type} (M : Frame Unit A X) x q (a b : V → Prop) P T,
    (∀ v, L v → height q ≤ r v → a v → b v) →
    (∀ k (z : X × Q), height q ≤ height z.2 → k ≤ color J (height z.2) → P k z → T k z) →
    act M x q a P → act M x q b T
  keep : ∀ {X : Type} (M : Frame Unit A X) x q a P, ∃ y, ∀ N, Pruning M N →
    (M.edge () x y → N.edge () x y) → (act M x q a P ↔ act N x q a P)

variable (D : Instructions A Q r L) (M : Frame Unit A X) (e : Valuation V X)

def playFrame : Arena (X × Q) where
  step z P := D.act M z.1 z.2 (fun v => e v z.1) P
  mono _ _ _ h := D.mono _ _ _ _ _ _ _ (fun _ _ _ => id) (fun k z _ _ => h k z)

theorem play_bound : Bounded (playFrame D M e) (J.lo+J.width) := by
  intro x P T h
  apply D.mono _ _ _ _ _ _ _ (fun _ _ _ => id)
  exact fun k z _ l => h k (lt_of_le_of_lt l (Nat.add_lt_add_left (D.height z.2).isLt _)) z

def frameWins (q : Q) : Preds X := fun x => Win (playFrame D M e) true (x,q)

theorem frame_outcome (q : Q) (b : Bool) (x : X) :
    Outcome b (frameWins D M e q) x ↔ Win (playFrame D M e) b (x,q) := by
  cases b
  · exact ⟨fun h => (determined (play_bound D M e) _).resolve_left h,fun h v => excludes v h⟩
  · rfl

variable {D M e}
variable {c : Color J} {U : Option V → Prop}

def loopBack (F : Instructions A Q (extendEnv r c) U) (s : Q)
    (bound : ∀ v, U (some v) → c ≤ r v) :
    Instructions A Q r (fun v => U (some v)) where
  height q := max c (F.height q)
  act M x q a P := F.act M x q (extendEnv a (P (color J c) (x,s))) P
  mono M x q a b P T h g := by
    apply F.mono
    · rintro (_|v) use lt
      · exact g _ (x,s) (max_le (le_max_left _ _) (lt.trans (le_max_left _ _)))
          (Nat.add_le_add_left (le_max_left c (F.height s)) _)
      · exact h v use (max_le (bound v use) lt)
    · exact fun k z i j => g k z (max_le_max le_rfl i)
        (j.trans (Nat.add_le_add_left (le_max_right c (F.height z.2)) _))
  keep M x q a P := F.keep M x q _ P

variable {F : Instructions A Q (extendEnv r c) U} {s : Q}
    {bound : ∀ v, U (some v) → c ≤ r v} {b : Bool}

theorem loop_escape {z : X × Q} (w : Win (playFrame (loopBack F s bound) M e) b z) :
    Win (playFrame F M (extendEnv e (frameWins (loopBack F s bound) M e s))) b z := by
  obtain ⟨R,h⟩ := w
  refine ⟨⟨R.dom,R.edge,?_,R.stay,R.parity⟩,h⟩
  rintro ⟨x,q⟩ m
  have v := R.play (x,q) m
  have dest : R.edge (x,q) (color J c) (x,s) →
      Outcome b (frameWins (loopBack F s bound) M e s) x :=
    fun a => (frame_outcome _ _ _ _ _ _).mpr ⟨R,R.stay _ _ _ a⟩
  cases b
  · intro bad
    apply v
    apply F.mono _ _ _ _ _ _ _ _ (fun _ _ _ _ => id) bad
    rintro (_|i) _ _
    · exact fun a l => dest l a
    · exact id
  · apply F.mono _ _ _ _ _ _ _ _ (fun _ _ _ _ => id) v
    rintro (_|i) _ _
    · exact dest
    · exact id

def loopEdge (F : Instructions A Q (extendEnv r c) U) (s : Q)
    (E : X × Q → Val (X × Q)) (x : X × Q) (k : ℕ) (y : X × Q) :=
  (E x k y ∧ F.height x.2 ≤ F.height y.2 ∧ k ≤ color J (F.height y.2)) ∨
  (F.height x.2 ≤ c ∧ k = color J c ∧ y = (x.1,s))

theorem loop_parity {E : X × Q → Val (X × Q)} {H : X × Q → Val (X × Q)}
    (sub : ∀ x k y, H x k y → loopEdge F s E x k y)
    (fav : EvenP (color J c) = b)
    (par : ∀ (p : ℕ → X × Q) k, (∀ i, E (p i) (k i) (p (i+1))) → Good b k)
    (p : ℕ → X × Q) (k : ℕ → ℕ) (path : ∀ i, H (p i) (k i) (p (i+1))) : Good b k := by
  have walk := fun i => sub _ _ _ (path i)
  by_cases over : ∃ i, c < F.height (p i).2
  · obtain ⟨n,l⟩ := over
    have high : ∀ i, c < F.height (p (n+i)).2 := by
      intro i
      induction i with
      | zero => exact l
      | succ i ih =>
        have z := (walk (n+i)).resolve_right (fun y => (not_le.mpr ih) y.1)
        exact lt_of_lt_of_le ih z.2.1
    apply (good_tail n).mp
    apply par (fun i => p (n+i))
    intro i
    exact ((walk (n+i)).resolve_right (fun y => (not_le.mpr (high i)) y.1)).1
  have hit : ∀ i, E (p i) (k i) (p (i+1)) ∧ k i ≤ color J c ∨ k i = color J c := by
    intro i
    rcases walk i with ⟨a,_,z⟩|⟨_,z,_⟩
    · have l : F.height (p (i+1)).2 ≤ c := le_of_not_gt (fun t => over ⟨_,t⟩)
      exact Or.inl ⟨a,z.trans (Nat.add_le_add_left l _)⟩
    · exact Or.inr z
  by_cases often : Often (fun i => k i = color J c)
  · exact ⟨_,⟨⟨0,fun i _ => (hit i).elim And.right Eq.le⟩,often⟩,fav⟩
  obtain ⟨n,m⟩ := no_often often
  exact (good_tail n).mp (par (fun i => p (n+i)) _ (fun i =>
    ((hit (n+i)).resolve_right (m _ (Nat.le_add_right _ _))).1))

theorem loop_resume {P : Preds X} (fav : EvenP (color J c) = b)
    (all : ∀ x, Outcome b P x → Win (playFrame F M (extendEnv e P)) b (x,s))
    {x : X} (a : Outcome b P x) : Win (playFrame (loopBack F s bound) M e) b (x,s) := by
  obtain ⟨R,h⟩ := uniform (playFrame F M (extendEnv e P)) b
  let E := fun y k z => loopEdge F s R.edge y k z ∧ R.dom z
  refine ⟨⟨R.dom,E,?_,fun _ _ _ g => g.2,
    loop_parity (fun _ _ _ t => t.1) fav R.parity⟩,h _ (all _ a)⟩
  rintro ⟨u,q⟩ d
  have old := R.play (u,q) d
  have jump : F.height q ≤ c → Outcome b P u → E (u,q) (color J c) (u,s) :=
    fun l g => ⟨Or.inr ⟨l,rfl,rfl⟩,h _ (all _ g)⟩
  have normal : ∀ k (z : X × Q), F.height q ≤ F.height z.2 → k ≤ color J (F.height z.2) →
      R.edge (u,q) k z → E (u,q) k z := fun _ _ i j g => ⟨Or.inl ⟨g,i,j⟩,R.stay _ _ _ g⟩
  cases b
  · intro bad
    apply old
    apply F.mono _ _ _ _ _ _ _ _ (fun k z i j n g => n (normal k z i j g)) bad
    rintro (_|v) _ l
    · exact fun n => Classical.byContradiction (fun t => n (jump l t))
    · exact id
  · apply F.mono _ _ _ _ _ _ _ _ normal old
    rintro (_|v) _ l
    · exact jump l
    · exact id

theorem loop_correct (F : Instructions A Q (extendEnv r c) U) (s : Q)
    (bound : ∀ v, U (some v) → c ≤ r v) (M : Frame Unit A X) (e : Valuation V X)
    (f : Preds X →o Preds X) (spec : ∀ W, f W = frameWins F M (extendEnv e W) s) :
    frameWins (loopBack F s bound) M e s = muFix (EvenP (color J c)) f := by
  let D := loopBack F s bound
  let w := frameWins D M e s
  have eq : f w = w := by
    rw [spec]
    funext x
    apply propext
    exact ⟨fun a => (determined (play_bound D M e) _).resolve_right
      (fun n => excludes a (loop_escape n)),loop_escape⟩
  cases sign : EvenP (color J c)
  · change w = f.lfp
    apply le_antisymm
    · refine f.le_lfp ?_
      intro P pre u h
      by_contra no
      apply excludes h
      refine loop_resume (P := P) sign ?_ no
      intro v n
      apply (determined (play_bound _ _ _) (v,s)).resolve_left
      exact fun a => n (pre v (by rw [spec]; exact a))
    · exact f.lfp_le eq.le
  · change w = f.gfp
    apply le_antisymm
    · exact f.le_gfp eq.ge
    · refine f.gfp_le ?_
      intro P post u h
      apply loop_resume (P := P) (bound := bound) sign _ h
      intro v m
      have a := post v m
      rw [spec] at a
      exact a

end Index
